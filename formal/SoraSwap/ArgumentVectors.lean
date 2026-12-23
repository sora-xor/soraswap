/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ArgumentObject
import SoraSwap.ArgumentHash

/-! Unkeyed BLAKE3 test pattern at block and tree boundaries,
plus the compact argument strings compared with Norito in the local
verification probe. Values are public synthetic inputs. -/
namespace SoraSwap.ArgumentVectors

open ArgumentObject (render bytes)
open ArgumentHash (text)
open AssetPayload (Fields)
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def pattern (n : Nat) := (List.range n).map fun i => (i % 251).toUInt8

theorem v0 : text (pattern 0) =
    "af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262" := by decide +kernel

theorem v1 : text (pattern 1) =
    "2d3adedff11b61f14c886e35afa036736dcd87a74d27b5c1510225d0f592e213" := by decide +kernel

theorem v63 : text (pattern 63) =
    "e9bc37a594daad83be9470df7f7b3798297c3d834ce80ba85d6e207627b7db7b" := by decide +kernel

theorem v64 : text (pattern 64) =
    "4eed7141ea4a5cd4b788606bd23f46e212af9cacebacdc7d1f4c6dc7f2511b98" := by decide +kernel

theorem v65 : text (pattern 65) =
    "de1e5fa0be70df6d2be8fffd0e99ceaa8eb6e8c93a63f2d8d1c30ecb6b263dee" := by decide +kernel

theorem v1023 : text (pattern 1023) =
    "10108970eeda3eb932baac1428c7a2163b0e924c9a9e25b35bba72b28f70bd11" := by decide +kernel

theorem v1024 : text (pattern 1024) =
    "42214739f095a406f3fc83deb889744ac00df831c10daa55189b5d121c855af7" := by decide +kernel

theorem v1025 : text (pattern 1025) =
    "d00278ae47eb27b34faecf67b4fe263f82d5412916c1ffd97c8cb7fb814b8444" := by decide +kernel

theorem v2048 : text (pattern 2048) =
    "e776b6028c7cd22a4d0ba182a8bf62205d2ef576467e838ed6f2529b85fba24a" := by decide +kernel

theorem v2049 : text (pattern 2049) =
    "5f4d72f40d7a5f82b15ca2b2e44b1de3c2ef86c426c95c1af0b6879522563030" := by decide +kernel

theorem v4097 : text (pattern 4097) =
    "9b4052b38f1c5fc8b1f9ff7ac7b27cd242487b3d890d15c96a1c25b8aa0fb995" := by decide +kernel

def reserve : Fields := [("amount","1")]
def mixed : Fields := [("z","3"),("a","Ω"),("m","😺")]
def escaped : Fields := [("s","\x1f\\\"\n"),("a","é")]
def base : Fields := [("asset","xor#universal"),("amount","10000000000000000000000000000")]

theorem sample1 : render reserve = "{\"amount\":\"1\"}" ∧
    text (bytes reserve) =
      "f4c579858f567c505b44e7c3faae08b00eef6af8a7cef5940b4152c6deb032a5" := by decide +kernel

theorem sample2 : render mixed = "{\"a\":\"Ω\",\"m\":\"😺\",\"z\":\"3\"}" ∧
    text (bytes mixed) =
      "f4bb83e1821791ec8aef23de645f2c9817f1a275f77da2caf747fcedb85742c3" := by decide +kernel

theorem sample3 : render escaped = "{\"a\":\"é\",\"s\":\"\\u001f\\\\\\\"\\n\"}" ∧
    text (bytes escaped) =
      "b5d4b357dfd4c7b904145c6250c77ffec04cb1fe8df49c93f58ab21e022c5681" := by decide +kernel

theorem sample4 : render base = "{\"amount\":\"10000000000000000000000000000\",\"asset\":\"xor#universal\"}" ∧
    text (bytes base) =
      "7fa13a86349daccfdf9b223c67c85d8946ec433c63991b731a7b377181dd3ac4" := by decide +kernel

end SoraSwap.ArgumentVectors
