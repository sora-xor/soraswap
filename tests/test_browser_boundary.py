"""Real socket requests against the request boundary and its Lean model."""
import ast
from http.client import HTTPConnection
from http.server import ThreadingHTTPServer
import json
from pathlib import Path
import subprocess
import sys
import threading
from types import SimpleNamespace
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_browser_boundary as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules

APPS = [console.ContractConsoleHandler, trader.TraderUiHandler]
PORT = 4274
OWN = [f"127.0.0.1:{PORT}", f"localhost:{PORT}"]
FOREIGN = [f"attacker.example:{PORT}", "127.0.0.1", "localhost", f"127.0.0.1:{PORT + 1}", f"192.168.1.5:{PORT}",
           f"LOCALHOST:{PORT}", f"localhost.:{PORT}", f"127.0.0.1:{PORT}.attacker.example", f"0.0.0.0:{PORT}", ""]
LISTENERS = [("127.0.0.1", PORT), ("192.168.1.5", PORT), ("127.0.0.1", 80), ("10.127.0.1", PORT)]
PATHS = ["/api/call", "/api/view", "/"]


def requests():
    names = OWN + FOREIGN
    for path in PATHS:
        for host in names:
            for origin in [[], ["null"], [f"http://{host}"], [f"https://{host}"], ["http://attacker.example"],
                           [f"http://{OWN[0]}"], [f"http://{host}", "http://attacker.example"]]:
                yield path, [host], origin
        yield path, [], []
        yield path, [OWN[0], OWN[0]], []
        yield path, [OWN[0], FOREIGN[0]], [f"http://{OWN[0]}"]


def decide(listener, request):
    path, hosts, origins = request
    fields = {"Host": hosts, "Origin": origins}
    handler = SimpleNamespace(
        connection=SimpleNamespace(getsockname=lambda: listener), path=path,
        headers=SimpleNamespace(get_all=lambda name, default: fields[name] or default))
    return console.local_request_allowed(handler)


class Running:
    def __init__(self, handler):
        self.server = ThreadingHTTPServer(("127.0.0.1", 0), handler)
        # Any access to a profile would fail loudly before dispatch.
        self.server.state = SimpleNamespace(signers={}, contract_console_state=SimpleNamespace(signers={}))
        self.port = self.server.server_address[1]

    def __enter__(self):
        threading.Thread(target=self.server.serve_forever, daemon=True).start()
        return self

    def __exit__(self, *_):
        self.server.shutdown()
        self.server.server_close()

    def send(self, method, path, headers, body=None):
        client = HTTPConnection("127.0.0.1", self.port, timeout=5)
        try:
            client.putrequest(method, path, skip_host=True, skip_accept_encoding=True)
            for name, value in headers:
                client.putheader(name, value)
            if body is not None:
                client.putheader("Content-Length", str(len(body)))
            client.endheaders(body)
            reply = client.getresponse()
            return reply.status, reply.read(), reply.headers
        finally:
            client.close()


class BrowserBoundaryTests(unittest.TestCase):
    def test_decisions_agree_with_lean(self):
        build_lean_modules("SoraSwap.BrowserBoundary")
        cases = [(listener, request) for listener in LISTENERS for request in requests()]

        def text(value):
            return json.dumps(value)

        rows = ",\n".join(f"(⟨{text(a)}, {p}⟩, ⟨{text(path)}, {text(hosts)}, {text(origins)}⟩)"
                          for (a, p), (path, hosts, origins) in cases)
        source = ("import SoraSwap.BrowserBoundary\nopen SoraSwap.BrowserBoundary Projection\n"
                  f"def cases : List (Listener × Request) := [{rows}]\n"
                  "#eval cases.map fun (l, r) => if accepts l r then 1 else 0\n")
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "-DmaxRecDepth=100000", "--stdin"],
                                cwd=ROOT / "formal", input=source, capture_output=True, text=True)
        self.assertEqual(result.returncode, 0, (result.stderr + result.stdout)[:2000])
        expected = [bool(x) for x in json.loads(result.stdout)]
        self.assertEqual([decide(*case) for case in cases], expected)
        self.assertGreater(sum(expected), 10)
        self.assertGreater(expected.count(False), 100)

    def test_foreign_requests_stop_before_any_handler(self):
        for handler in APPS:
            routes = [("GET", "/"), ("GET", "/api/catalog"), ("POST", "/api/view"), ("POST", "/api/call"), ("PUT", "/x")]
            stops = {name: mock.Mock(side_effect=AssertionError("dispatched")) for name in ("do_GET", "do_POST")}
            with self.subTest(handler=handler.__name__), mock.patch.multiple(handler, **stops), Running(handler) as app:
                own = f"127.0.0.1:{app.port}"
                evil = f"attacker.example:{app.port}"
                for method, path in routes:
                    body = b"{}" if method == "POST" else None
                    for headers in [[("Host", evil)], [("Host", evil), ("Origin", f"http://{evil}")], [],
                                    [("Host", own), ("Origin", f"http://{evil}")], [("Host", own), ("Origin", "null")],
                                    [("Host", own), ("Origin", f"https://{own}")], [("Host", own), ("Host", evil)]]:
                        status, content, reply = app.send(
                            method, path, headers + [("Content-Type", "application/json")], body)
                        self.assertEqual((status, content), (403, b""))
                        self.assertEqual(reply["Cache-Control"], "no-store")
                        self.assertEqual(reply["Connection"], "close")

    def test_own_page_and_command_line_are_dispatched(self):
        for handler in APPS:
            seen = []

            def respond(self):
                seen.append((self.command, self.path))
                console.send_browser_error(self, 204)

            with self.subTest(handler=handler.__name__), \
                    mock.patch.multiple(handler, do_GET=respond, do_POST=respond), Running(handler) as app:
                for name in ("127.0.0.1", "localhost"):
                    host = f"{name}:{app.port}"
                    for headers in [[("Host", host)], [("Host", host), ("Origin", f"http://{host}")]]:
                        self.assertEqual(app.send("POST", "/api/call", headers, b"{}")[0], 204)
                        self.assertEqual(app.send("GET", "/api/catalog", headers)[0], 204)
                self.assertEqual(len(seen), 8)

    def test_signed_calls_need_a_loopback_listener(self):
        host = f"192.168.1.5:{PORT}"
        for path in ("/api/call", "/api/call?x=1", "/api/call#x", "/api/call;x"):
            routed = trader.urllib.parse.urlparse(path).path == "/api/call"
            self.assertEqual(decide(("192.168.1.5", PORT), (path, [host], [])), not routed, path)
        self.assertTrue(decide(("192.168.1.5", PORT), ("/api/view", [host], [f"http://{host}"])))

    def test_changed_sources_are_rejected(self):
        shared, ui = proof.CONSOLE.read_text(), proof.TRADER.read_text()
        proof.check(ast.parse(shared), ast.parse(ui))
        gate = "        if not local_request_allowed(self):\n"
        for old, new in [
            ('hosts[0] not in authorities', 'False'), ('len(hosts) != 1 or', ''), ('if origins and origins !=', 'if False and origins !='),
            ('address.startswith("127.")', 'True'), ('["http://" + hosts[0]]', '["http://" + hosts[0], "null"]'),
            ('.path != "/api/call"', '.path != "/api/calls"'), (gate, "        if False:\n"),
            ("class ContractConsoleHandler(BaseHTTPRequestHandler):", "class ContractConsoleHandler(Other):"),
            ("def reject_explicit_sensitive_key(", "def handle_one_request("),
            ("\nif __name__ ==", "\nlocal_request_allowed = bool\nif __name__ =="),
            ("\nif __name__ ==", "\nContractConsoleHandler.parse_request = bool\nif __name__ =="),
        ]:
            with self.subTest(old=old, new=new):
                self.assertEqual(shared.count(old), 1)
                with self.assertRaises(ValueError):
                    proof.check(ast.parse(shared.replace(old, new)), ast.parse(ui))
        for old, new in [("if not contract_console.local_request_allowed(self):", "if False:"),
                         ("if not super().parse_request():", "if False:"),
                         ("class TraderUiHandler(BaseHTTPRequestHandler):", "class TraderUiHandler(Other):")]:
            with self.subTest(old=old):
                self.assertEqual(ui.count(old), 1)
                with self.assertRaises(ValueError):
                    proof.check(ast.parse(shared), ast.parse(ui.replace(old, new)))


if __name__ == "__main__":
    unittest.main()
