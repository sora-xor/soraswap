"""Run both allocation reads on in-memory responses and compare with Lean."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys
from types import SimpleNamespace
import unittest
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import check_allocation_read as proof
import serve_contract_console as console
import serve_trader_ui as trader
from lean_test_support import build_lean_modules

MARKER = "synthetic-unpublished-detail"
BODY = dict(environment="test", authority="account", contract_address="factory", allocation="ticket")
VALUES = {
    "AllocationSale": "sale", "AllocationBuyer": "account", "AllocationPaymentAmount": "7.25",
    "AllocationSaleAmount": "5", "AllocationClaimed": "0", "AllocationRefunded": "0",
    "SaleAsset": "quote", "PaymentAsset": "base", "Closed": "1", "Successful": "1", "Seeded": "0",
    "SeedDeadlineSlot": "300", "ClaimInventory": "12", "ClaimStartSlot": "50", "ClaimEndSlot": "100",
}


def paths(allocation, sale):
    return [f"{field}/json-" + json.dumps(allocation if field.startswith("Allocation") else sale, ensure_ascii=False)
            for field in VALUES]


def envelope(ps, labels, fault=""):
    entries = [{"path": p, "found": True, "value_json": labels[p.split("/", 1)[0]]} for p in ps]
    data = dict(contract_address="factory", paths=ps, entries=entries, offset=0, limit=len(ps))
    result = dict(ok=True, response_json=data, unselected=MARKER)
    if fault == "incomplete":
        result["incomplete"] = True
    elif fault == "status":
        result["ok"] = 1
    elif fault == "address":
        data["contract_address"] = "other"
    elif fault == "paths":
        data["paths"] = ps[::-1]
    elif fault == "entries":
        entries.reverse()
    elif fault == "truncated":
        entries.pop()
    elif fault == "offset":
        data["offset"] = -1
    elif fault == "limit":
        data["limit"] = -1
    elif fault == "bool":
        data["offset"] = False
    elif fault == "float":
        data["limit"] = float(len(ps))
    elif fault == "extra":
        data["raw"] = MARKER
    elif fault == "extra_entry":
        entries[0]["value"] = MARKER
    elif fault == "numeric":
        entries[0]["value_json"] = 0
    elif fault == "found":
        entries[0]["found"] = 1
    elif fault == "trim":
        entries[0]["value_json"] = " padded "
    elif fault == "absent":
        entries[0] = {"path": ps[0], "found": False}
    elif fault == "foreign":
        entries[1]["value_json"] = MARKER
    elif fault == "sale":
        entries[0]["value_json"] = "other"
    elif fault == "badName":
        entries[0]["value_json"] = "a b"
    elif fault in ("deadline", "absentDeadline", "unsuccessful", "badMissing"):
        if fault in ("unsuccessful", "absentDeadline"):
            entries[9]["value_json"] = "0"
        if fault != "unsuccessful":
            entries[11] = {"path": ps[11], "found": False if fault != "badMissing" else 0}
    elif fault:
        raise AssertionError(f"unknown fixture {fault}")
    return result


PROGRAM = """
import SoraSwap.AllocationRead
open SoraSwap SoraSwap.AllocationRead SoraSwap.AllocationRead.Projection

def fixture (ps : List Selector) (fault : String) : Response :=
  let lookup : Values := VALUES
  let rows := ps.map fun p =>
    let absent := (p.1 == "AllocationSale" && fault == "absent") ||
      (p.1 == "SeedDeadlineSlot" && ["deadline","absentDeadline"].contains fault)
    let valid := !(p.1 == "AllocationSale" && ["extra_entry","numeric","found","trim"].contains fault ||
      p.1 == "SeedDeadlineSlot" && fault == "badMissing")
    let content :=
      if absent then none
      else if p.1 == "AllocationBuyer" && fault == "foreign" then some "other"
      else if p.1 == "AllocationSale" && fault == "sale" then some "other"
      else if p.1 == "AllocationSale" && fault == "badName" then some "a b"
      else if p.1 == "Successful" && ["absentDeadline","unsuccessful"].contains fault then some "0"
      else lookup.lookup p.1
    (⟨p, valid, content⟩ : Entry)
  ⟨!(["incomplete","status","extra","bool","float"].contains fault),
   if fault == "address" then "other" else "factory",
   if fault == "paths" then ps.reverse else ps,
   if fault == "entries" then rows.reverse else if fault == "truncated" then rows.dropLast else rows,
   if fault == "offset" then -1 else 0,
   if fault == "limit" then -1 else ps.length⟩

def runCase (request first last : String) : List String :=
  let s : Privacy.Scope := ⟨.browser none, request != "disabled", true, true, "account", "network",
    if request == "emptyEnv" then "" else "test", if request == "boundEnv" then "other" else "test"⟩
  let r : Request := ⟨s, if request == "authority" then "other" else "account",
    if request == "address" then "other" else "factory",
    if request == "duplicate" then ["factory","factory"] else if request == "missing" then [] else ["factory"],
    if request == "badName" then "a b" else "ticket", request != "keys"⟩
  let valid := fun (x : String) => x != "a b"
  let d := fixture ((allocationPaths r).take 2) first
  let f := fixture (fullPaths r "sale") last
  let reads := if !(authorize valid r) then "0" else if (discover valid r d).isNone then "1" else "2"
  reads :: ((release valid r d f).getD []).flatMap fun p => [p.1, p.2]
""".replace("VALUES", "[" + ",".join(f'("{key}","{value}")' for key, value in VALUES.items()) + "]")


def examples():
    yield "", "", ""
    for guard in ("disabled", "emptyEnv", "boundEnv", "authority", "address", "duplicate", "missing", "badName", "keys"):
        yield guard, "", ""
    for fault in ("incomplete", "status", "address", "paths", "entries", "truncated", "offset", "limit",
                  "bool", "float", "extra", "extra_entry", "numeric", "found", "trim", "absent", "foreign"):
        yield "", fault, ""
        yield "", "", fault
    yield "", "badName", ""
    for fault in ("sale", "deadline", "absentDeadline", "unsuccessful", "badMissing"):
        yield "", "", fault


class AllocationRead(unittest.TestCase):
    def invoke(self, guard="", first="", last="", *, allocation="ticket", sale="sale", failure=None):
        handler = object.__new__(trader.TraderUiHandler)
        signer = SimpleNamespace(can_call=guard != "disabled", authority="account", basic_auth=None,
                                 environment="other" if guard == "boundEnv" else "test")
        body = BODY | {"allocation": allocation}
        body.update({"keys": {"paths": MARKER}, "badName": {"allocation": "a b"},
                     "authority": {"authority": "other"}, "address": {"contract_address": "other"},
                     "emptyEnv": {"environment": ""}}.get(guard, {}))
        contracts = [dict(contract_address="factory", contract_key="launchpad.sale_factory")]
        record = dict(contracts=contracts * {"duplicate": 2, "missing": 0}.get(guard, 1),
                      torii_url="https://fixture.invalid")
        state = SimpleNamespace(resolve_environment=mock.Mock(return_value=(record, signer)))
        handler.server = SimpleNamespace(state=state)
        ps = paths(allocation, sale)
        values = VALUES | {"AllocationSale": sale}
        reads = mock.Mock(side_effect=[envelope(ps[:2], values, first),
                                       failure or envelope(ps, values, last)])
        handler.execute_upstream_request = reads
        with mock.patch.object(console, "json_response") as respond:
            handler.handle_launchpad_allocation(body)
        respond.assert_called_once()
        _, status, payload = respond.call_args.args
        self.assertNotIn(MARKER, json.dumps(payload))
        for call, expected in zip(reads.call_args_list, (ps[:2], ps)):
            self.assertEqual(call, mock.call(
                environment="test", signer=signer, torii_url="https://fixture.invalid",
                mode="read", path="/v1/contracts/state", timeout=10,
                query={"contract_address": "factory", "paths": ",".join(expected),
                       "include_value": "false", "decode": "json"}))
        if status == 200:
            if last == "absentDeadline":
                values["Successful"] = "0"
                del values["SeedDeadlineSlot"]
            self.assertEqual(payload, {"ok": True, "environment": "test", "contract_address": "factory",
                                       "allocation": allocation, "state": values})
        else:
            self.assertEqual(set(payload), {"ok", "error"})
            self.assertIs(payload["ok"], False)
        return reads.call_count, status, payload

    def test_scope_and_ordered_release_against_lean(self):
        build_lean_modules("SoraSwap.AllocationRead")
        cases = list(examples())
        program = PROGRAM + "#eval [" + ",\n".join(
            "runCase " + " ".join(map(json.dumps, case)) for case in cases) + "]\n"
        result = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                                cwd=ROOT / "formal", input=program, text=True, capture_output=True)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        for case, expected in zip(cases, json.loads(result.stdout), strict=True):
            with self.subTest(case=case):
                count, status, payload = self.invoke(*case)
                self.assertEqual(status, 200 if case in (("", "", ""), ("", "", "absentDeadline")) else 400)
                fields = [v for pair in payload.get("state", {}).items() for v in pair]
                self.assertEqual([str(count), *fields], expected)

    def test_quoted_names_and_contained_failures(self):
        self.assertEqual(self.invoke(allocation='東京/割当,"一"', sale='東京/銘柄,"二"')[:2], (2, 200))
        for failure, status, message in (
            (ValueError(MARKER), 400, "Invalid Launchpad request."),
            (KeyError(MARKER), 404, "Unknown environment."),
            (ConnectionError(MARKER), 502, "Launchpad state unavailable."),
        ):
            with self.subTest(failure=type(failure)):
                self.assertEqual(self.invoke(failure=failure), (2, status, {"ok": False, "error": message}))

    def test_proxy_error_details_discarded(self):
        for cls in (console.ContractConsoleHandler, trader.TraderUiHandler):
            for error in (OSError, ValueError, console.HTTPException):
                with self.subTest(handler=cls, error=error), mock.patch.object(
                    console, "proxy_torii_request", side_effect=error(MARKER)
                ) as proxy, self.assertRaises(ConnectionError) as failure:
                    cls.execute_upstream_request(object(), environment="test", mode="read",
                        signer=SimpleNamespace(basic_auth=None), torii_url="https://fixture.invalid",
                        path="/v1/contracts/state")
                proxy.assert_called_once()
                self.assertEqual(str(failure.exception), "Torii request failed.")
                self.assertTrue(failure.exception.__suppress_context__)
                self.assertIsNone(failure.exception.__cause__)

    def test_ast_mutations(self):
        trader_src, console_src = proof.TRADER.read_text(), proof.CONSOLE.read_text()
        model = proof.MODEL.read_text()
        proof.check(trader_src, model, console_src)
        changes = {
            "": [
                ('LAUNCHPAD_CONTRACT_KEY = "launchpad.sale_factory"', 'LAUNCHPAD_CONTRACT_KEY = "other"'),
                ('"AllocationSale", "AllocationBuyer"', '"AllocationBuyer", "AllocationSale"'),
                ('"SeedDeadlineSlot",', '"Hidden",'),
                ("class LaunchpadReadError(ValueError)", "class LaunchpadReadError(Exception)"),
            ],
            "launchpad_name": [('> 255', '> 256'), ('"NFC"', '"NFD"'), ("return value", "return value.strip()")],
            "decode_launchpad_record": [
                ('result.get("ok") is not True', 'not result.get("ok")'),
                ('result.get("incomplete")', 'False'),
                ('set(data) !=', 'set(data) <'),
                ('data["contract_address"] != address', 'False'),
                ('data["paths"] != paths', 'False'),
                ('type(data["offset"]) is not int', 'False'),
                ('data["offset"] != 0', 'data["offset"] > 0'),
                ('type(data["limit"]) is not int', 'False'),
                ('data["limit"] != len(paths)', 'False'),
                ('len(data["entries"]) != len(paths)', 'False'),
                ('strict=True', 'strict=False'),
                ('entry.get("path") != path', 'False'),
                ('entry["found"] is False', 'not entry["found"]'),
                ('field == "SeedDeadlineSlot"', 'field == "AllocationBuyer"'),
                ('set(entry) !=', 'set(entry) <'),
                ('entry["found"] is not True', 'not entry["found"]'),
                ('value != value.strip()', 'False'),
                ('values[field] = value', 'values[field] = entry'),
                ('field {field}', 'field {value}'),
            ],
            "resolve_environment": [('signers.get(environment)', 'signers.get("other")')],
            "resolve_proxy_environment": [('self.state.resolve_environment(environment)', 'self.state.resolve_environment("other")')],
            "handle_launchpad_allocation": [
                ('set(body) !=', 'set(body) <'),
                ('authority=authority', 'authority=signer.authority'),
                ('environment=environment', 'environment=signer.environment'),
                ('factories != [address]', 'address not in factories'),
                ('ensure_ascii=False', 'ensure_ascii=True'),
                ('signer=signer', 'signer=None'),
                ('path="/v1/contracts/state"', 'path="/v1/other"'),
                ('"include_value": "false"', '"include_value": "true"'),
                ('values["AllocationBuyer"] != authority', 'False'),
                ('paths[:2]', 'paths[:1]'),
                ('json.dumps(sale,', 'json.dumps(allocation,'),
                ('values["AllocationSale"] != sale', 'False'),
                ('values["Successful"] == "1"', 'values["Seeded"] == "1"'),
                ('except LaunchpadReadError as exc:', 'except ValueError as exc:'),
                ('"Invalid Launchpad request."', 'str(signer)'),
                ('"Launchpad state unavailable."', 'str(torii_url)'),
                ('"state": values', '"state": record'),
            ],
            "do_POST": [("self.handle_launchpad_allocation(body)", "self.handle_launchpad_allocation({})")],
        }

        def mutate(source, fn, old, new):
            if fn:
                start, marker, tail = source.partition("def " + fn + "(")
                self.assertTrue(marker)
            else:
                start, marker, tail = "", "", source
            self.assertIn(old, tail)
            return start + marker + tail.replace(old, new, 1)

        for name, edits in changes.items():
            for old, new in edits:
                with self.subTest(function=name, fragment=old), self.assertRaises(ValueError):
                    proof.check(mutate(trader_src, name, old, new), model, console_src)
        for old in ("not signer.can_call", "authority != signer.authority", "environment != signer.environment"):
            altered = mutate(console_src, "require_bound_request_signer", old, "False")
            with self.subTest(guard=old), self.assertRaises(ValueError):
                proof.check(trader_src, model, altered)
        for index in (0, 1):
            for old, new in (("canonical_signer=signer", "canonical_signer=None"),
                             ("(OSError, ValueError, HTTPException)", "(OSError, ValueError)"),
                             ('"Torii request failed."', 'torii_url'),
                             ("from None", "")):
                sources = [trader_src, console_src]
                sources[index] = mutate(sources[index], "execute_upstream_request", old, new)
                with self.subTest(handler=index, fragment=old), self.assertRaises(ValueError):
                    proof.check(sources[0], model, sources[1])

    def test_lean_mutations(self):
        source, model = proof.TRADER.read_text(), proof.MODEL.read_text()
        self.assertIn('vs.lookup "Other" == some r.authority', proof.project(
            source.replace('values["AllocationBuyer"]', 'values["Other"]')))
        for old, new in (
            ("offset : Int", "offset : Nat"),
            ('"SaleAsset", "PaymentAsset"', '"PaymentAsset", "SaleAsset"'),
            ("r.scope.check r.authority", "true"),
            ("r.factories = [r.address]", "true"),
            ("r.exactBody", "true"),
            ("e.wellFormed ∧ e.path = p", "e.wellFormed"),
            ('p.1 = "SeedDeadlineSlot"', 'p.1 = "AllocationBuyer"'),
            ("d.complete ∧", ""),
            ("d.address = r.address", "true"),
            ("d.paths = ps", "true"),
            ("d.offset = 0", "d.offset ≤ 0"),
            ("d.limit = ps.length", "true"),
            ("d.entries.length = ps.length", "true"),
            ('vs.lookup "AllocationBuyer"', 'vs.lookup "AllocationSale"'),
            ("if authorize name r", "if true"),
            ("take 2", "take 1"),
            ("some sale &&", "some sale ||"),
            ('vs.lookup "Successful"', 'vs.lookup "Seeded"'),
            ('"Torii request failed."', "_exception"),
        ):
            with self.subTest(model=old):
                self.assertIn(old, model)
                with self.assertRaises(ValueError):
                    proof.check(source, model.replace(old, new, 1))


if __name__ == "__main__":
    unittest.main()
