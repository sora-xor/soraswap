"""Bind the request boundary of both local servers to its Lean model.

Lean covers the decision itself. This check keeps the decision ahead of
every handler, on both servers, with a refusal that reads no profile.
"""
import ast
from textwrap import dedent

from check_privacy import ROOT, function, only, writes

CONSOLE = ROOT / "scripts/serve_contract_console.py"
TRADER = ROOT / "scripts/serve_trader_ui.py"
MODEL = ROOT / "formal/SoraSwap/BrowserBoundary.lean"
GUARDED = {"parse_request", "handle", "handle_one_request", "handle_expect_100",
           "local_request_allowed", "send_browser_error"}
SHARED = {"parse_request", "local_request_allowed", "send_browser_error"}
DECISION = '''
    def local_request_allowed(handler: BaseHTTPRequestHandler) -> bool:
        address, port = handler.connection.getsockname()[:2]
        loopback = address.startswith("127.")
        suffix = "" if port == 80 else f":{port}"
        authorities = [address + suffix, "localhost" + suffix] if loopback else [address + suffix]
        hosts = handler.headers.get_all("Host", [])
        if len(hosts) != 1 or hosts[0] not in authorities:
            return False
        origins = handler.headers.get_all("Origin", [])
        if origins and origins != ["http://" + hosts[0]]:
            return False
        return loopback or urllib.parse.urlparse(handler.path).path != "/api/call"
'''
GATE = '''
    def parse_request(self) -> bool:
        if not super().parse_request():
            return False
        if not @local_request_allowed(self):
            @send_browser_error(self, HTTPStatus.FORBIDDEN)
            return False
        return True
'''


def match(node, expected, part):
    # Compare statements without the docstring.
    copy = ast.parse(ast.unparse(node)).body[0]
    if ast.get_docstring(copy) is not None:
        copy.body = copy.body[1:]
    if ast.dump(copy) != ast.dump(ast.parse(dedent(expected)).body[0]):
        raise ValueError(f"review the request boundary in {part}")


def gate(module, name, prefix):
    handler = only((c for c in module.body if isinstance(c, ast.ClassDef) and c.name == name), name)
    if handler.decorator_list or handler.keywords or [ast.unparse(b) for b in handler.bases] != ["BaseHTTPRequestHandler"]:
        raise ValueError(f"review the base class of {name}")
    methods = [n for n in handler.body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))]
    match(only((n for n in methods if n.name == "parse_request"), "request gate"),
          GATE.replace("@", prefix), name)
    if any(n.name in GUARDED - {"parse_request"} for n in methods):
        raise ValueError(f"review request dispatch in {name}")
    # The signed route compares the same parsed path as the boundary.
    post = only((n for n in methods if n.name == "do_POST"), "POST handler")
    if ast.unparse(post.body[0]) != "parsed = urllib.parse.urlparse(self.path)" or len(writes(post, "parsed")) != 1:
        raise ValueError(f"review the route selected by {name}")
    for node in ast.walk(module):
        if isinstance(node, ast.Attribute) and isinstance(node.ctx, (ast.Store, ast.Del)) and node.attr in GUARDED:
            raise ValueError("unreviewed request boundary binding")
    if any(writes(module, item) for item in SHARED):
        raise ValueError("unreviewed request boundary binding")


def check(console, trader):
    match(function(console, "local_request_allowed"), DECISION, "the shared decision")
    match(function(console, "send_browser_error"), '''
        def send_browser_error(handler: BaseHTTPRequestHandler, code: int) -> None:
            handler.close_connection = True
            handler.send_response(code)
            handler.send_header("Connection", "close")
            handler.send_header("Content-Length", "0")
            handler.send_header("Cache-Control", "no-store")
            send_browser_security_headers(handler)
            handler.end_headers()
    ''', "the refusal")
    gate(console, "ContractConsoleHandler", "")
    gate(trader, "TraderUiHandler", "contract_console.")
    if "def accepts (l : Listener) (r : Request) : Bool :=" not in MODEL.read_text():
        raise ValueError("missing request boundary model")


if __name__ == "__main__":
    check(ast.parse(CONSOLE.read_text()), ast.parse(TRADER.read_text()))
    print("Checked the request boundary of both local servers")
