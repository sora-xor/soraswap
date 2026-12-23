# SPDX-License-Identifier: Apache-2.0
"""Compare cumulative Lean observations with the real scanner and short-write loop."""
import argparse
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_test_support import build_lean_modules
import secure_client_config as client


PROGRAM = """import SoraSwap.CurlTranscript
import SoraSwap.CurlJoinedExamples
open SoraSwap SoraSwap.CurlJoined SoraSwap.CurlJoinedExamples
open SoraSwap.CurlDelivery (Delivery Target deliver)
def trial (d : Delivery) (keep : Target → Bool) (out err : Privacy.Bytes)
    (bodies : List Privacy.Bytes) (headers : Privacy.Bytes) (curlOK fanoutOK : Bool) : List Nat :=
  let capture : CurlRelease.Capture := ⟨(true,out),(true,err),(true,headers),bodies.map (true, ·)⟩
  let pipe := CurlBinding.Projection.read creds.login
    (some (CurlBinding.Projection.descriptor creds.login))
  let run : CurlTranscript.Attempt := ⟨codec,creds,pipe,capture,curlOK,fanoutOK⟩
  let answer := run.answer d
  answer.1 :: (joined keep answer.2).map UInt8.toNat
"""


class CurlJoined(unittest.TestCase):
    def test_observers(self):
        build_lean_modules("SoraSwap.CurlTranscript", "SoraSwap.CurlJoinedExamples")
        data = {"account": {}, "basic_auth": {"web_login": "u", "password": "ab"}}
        directive = (client.curl_auth_directive(data) + "\n").encode("ascii")

        def stamp(ino):
            return os.stat_result((0o100600, ino, 7, 1, 9, 0, 0, 0, 0, 0))

        commands, observed = [], []

        def trial(name, listener, out, err, responses, expected, *, headers=b"", curl=0):
            # A repeated destination uses the same file ID. Observe the bytes
            # as written rather than inspecting the contents after truncation.
            fds = {"receipt": 10, "other": 11}
            watched = {"streams": {1, 2}, "receipt": {10}, "(fun _ => true)": {1, 2, 10, 11}}
            files = [out, err, headers, *(raw for _, raw in responses)]
            args = argparse.Namespace(staged=list(range(len(files))), status=curl,
                                      targets=[target for target, _ in responses])
            chunks, counts = [], {}

            def write(fd, view):
                if name == "terminal" and fd == 2 and counts.get(fd) == 1:
                    return 0
                counts[fd] = counts.get(fd, 0) + 1
                if fd in watched[listener]:
                    chunks.append(view[0])
                return 1

            with (patch.object(client.os, "fdopen", return_value=io.BytesIO(directive)),
                  patch.object(client, "read_curl_file", side_effect=lambda i, *_: files[i]),
                  patch.object(client.os, "geteuid", return_value=9),
                  patch.object(client.os, "open", side_effect=lambda path, *_: fds[path]),
                  patch.object(client.os, "fstat", side_effect=lambda fd: stamp(fd - 8)),
                  patch.object(client.os, "ftruncate"),
                  patch.object(client.os, "write", side_effect=write),
                  patch.object(client.os, "close")):
                status = client.release_curl_output(args, data, stamp(1))
            self.assertEqual((status, bytes(chunks)), expected)
            observed.append([status, *chunks])
            fanout = client.complete_fanout(headers)
            commands.append(f"trial {name} {listener} {list(out)} {list(err)} {list(map(list, files[3:]))} "
                            f"{list(headers)} {str(curl == 0).lower()} {str(fanout).lower()}")

        trial("complete", "streams", b"a", b"b", [], (1, b""))
        trial("terminal", "streams", b"ok", b"!?", [], (4, b"ok!"))
        trial("complete", "streams", bytes([34, 92]), b'n"', [], (0, bytes([34, 92, 110, 34])))
        trial("adjacent", "receipt", b"", b"",
              [("receipt", b"o"), ("receipt", b"k"), ("other", b"!")], (0, b"ok"))
        trial("adjacent", "receipt", b"", b"",
              [("receipt", b"a"), ("receipt", b"b"), ("other", b"!")], (1, b""))
        # Both controls pass the initial capture scan and fail the delivery scan.
        trial("separated", "receipt", b"", b"",
              [("receipt", b"a"), ("other", b"-"), ("receipt", b"b")], (1, b""))
        trial("mixed", "(fun _ => true)", b"b", b"", [("receipt", b"a")], (1, b""))
        trial("separated", "receipt", b"", b"",
              [("receipt", b"o"), ("other", b"-"), ("receipt", b"k")], (0, b"ok"))
        trial("mixed", "(fun _ => true)", b"!", b"", [("receipt", b"o")], (0, b"o!"))
        trial("separated", "receipt", b"", b"",
              [("receipt", br"\u00"), ("other", b"-"), ("receipt", b"61b")], (1, b""))

        failed = b"HTTP/2 200\r\nx-iroha-fanout-routes-failed: 1\r\n"
        trial("complete", "streams", b"ok", b"", [], (3, b""), headers=failed)
        trial("complete", "streams", b"ok", b"", [], (0, b"ok"), headers=failed, curl=7)
        # A capture refusal precedes the fanout decision. The delivery scan follows it.
        trial("complete", "streams", b"a", b"b", [], (1, b""), headers=failed)
        trial("mixed", "(fun _ => true)", b"b", b"", [("receipt", b"a")], (3, b""), headers=failed)

        source = PROGRAM + "#eval [" + ",\n".join(commands) + "]\n"
        run = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"],
                             input=source, cwd=ROOT / "formal", text=True, capture_output=True)
        self.assertEqual(run.returncode, 0, run.stdout + run.stderr)
        self.assertEqual(json.loads(run.stdout), observed)


if __name__ == "__main__":
    unittest.main()
