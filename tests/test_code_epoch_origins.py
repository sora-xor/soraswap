# SPDX-License-Identifier: Apache-2.0
"""Browser provenance and private output checks for posted auction orders."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeEpochOrigins
import SoraSwap.AuctionPostedExamples
import SoraSwap.SharedCheckExamples
open SoraSwap
open CodeEpochOrigins (issued Source)
open PermitFunding (people)
open MultiSigner (events journal)
open AuctionPostedExamples (manager start policy pay paid unit history)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
"""


class EpochOriginsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEpochOrigins", "SoraSwap.AuctionPostedExamples",
                           "SoraSwap.SharedCheckExamples")

    def test_transaction_time_and_lifetime(self):
        check_bundle(MODEL + """
example : issued BrowserFunding.accepted.val.body = some 100 :=
  CodeEpochOrigins.timing (p := people) (j := 0) (req := BrowserFunding.accepted) rfl rfl
    BrowserExample.bound
def times (time ttl : String) := BodyCodec.encode fun name =>
  if name = "creation_time_ms" then some time else
    if name = "transaction_ttl_ms" then some ttl else none
#guard issued (times "100" "900000") == some 100
#guard [("0","900000"),("0100","900000"),("-1","900000"),("100","900001"),
    ("100","0900000")].all fun (time,ttl) => (issued (times time ttl)).isNone
#guard (issued AuctionPostedExamples.bid.approval.ticket.request.body).isNone
""", ROOT / "formal")

    def test_settlement_without_browser_release_is_rejected(self):
        check_bundle(MODEL + """
def rows := journal start.ledger (history people)
def selected : MultiSigner.Row 3 := ⟨pay.tag,pay.inv.entry,⟨20,.transfer 1 0 unit⟩⟩
#guard rows.length == 2
theorem split : rows = rows.take 1 ++ selected :: rows.drop 2 := rfl
example : SharedSafety.accept policy.users start.ledger (history people)
    (WriterAudit.permits policy) = false := by
  apply Bool.eq_false_iff.mpr
  intro accepted
  have directory : SharedSafety.Coherent (events (history people)) := fun _ _ _ _ _ => rfl
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,s,v,r,actor,id,i,j,delivery,receipt,_⟩ :=
    CodeEpochOrigins.atRow directory accepted (fun _ => rfl) AuctionPostedExamples.ready
      (AuctionPostedExamples.replay people).1 split
  obtain ⟨d,_,seen,_⟩ := receipt.browser
  have member : SignerTimeline.Event.send (p := people) a.ticket.key (.browser d) ∈
      events (history people) := by
    rw [receipt.history]
    simpa [events] using Or.inl
      (b := SignerTimeline.Event.send a.ticket.key (.browser d) ∈ events tail) seen
  have noRelease : events (history people) = [] := rfl
  rw [noRelease] at member
  contradiction
""", ROOT / "formal")

    def test_arbitrary_row_has_the_same_signer_and_protected_key(self):
        check_bundle(MODEL + """
example {n : Nat} {p : SignerTimeline.Population} {d : PostedHistory.Policy n}
    {c : AuctionPosted.Manager n} {s v : AuctionPosted.State n} {xs : List (MultiSigner.Step p n)}
    {before after : List (MultiSigner.Row n)} {row : MultiSigner.Row n}
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users s.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ j, p.fields j = BodyCodec.decode) (initial : AuctionPosted.Ready c s)
    (scanned : PostedHistory.scan (AuctionPosted.step d c) s (PostedHistory.posted s.ledger xs) = some v)
    (split : journal s.ledger xs = before ++ row :: after) :
    ∃ k req j delivery, row.tag = some (k,req) ∧ SharedSafety.Protected xs k ∧
      p.verification k = p.verification j ∧
      issued req.val.body = some (BrowserSubmission.Delivery.prep
        (c := p.context j) delivery).created ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        CodeEpochOrigins.Protected xs k j delivery codecs creds texts idle files := by
  obtain ⟨l,x,tail,left,right,u,w,t,a,req,first,last,r,actor,id,i,j,delivery,receipt,secure,
    app,prior,post,later,paid,read,decoded,restored,early,source,available,position,protectedFiles⟩ :=
    CodeEpochOrigins.atRow directory accepted codec initial scanned split
  exact ⟨a.ticket.key,req,j,delivery,receipt.identified,secure.privateKey,
    source.evidence.publicKey,source.created,protectedFiles⟩
""", ROOT / "formal")

    def test_credential_alias_and_split_chunk_scan(self):
        check_bundle(MODEL + """
def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def creds : ClientEcho.Credentials :=
  ⟨some (SigningKeys.encode .secret false SignedExample.sk),none,["private-order"]⟩
def scan (xs : List (MultiSigner.Step people 2)) (k : ClientEcho.Credentials) (left right : String) :=
  PrivateCoverage.scan codec k (events xs) [1] ["private-order"]
    [(true,ClientEcho.utf8 left),(true,ClientEcho.utf8 right)]
def logged := PermitFunding.history SharedCheckExamples.entry
#guard scan logged creds "settle_" "order"
#guard !(scan logged creds "private-" "order")
#guard !(scan logged {creds with privateKey := none} "settle_" "order")
#guard !(scan logged {creds with files := []} "settle_" "order")
#guard !(scan (logged ++ [.observe (.exposePassword 2)]) creds "settle_" "order")
#guard !(scan (logged ++ [.observe (.exposeKey 1)]) creds "settle_" "order")
#guard !(scan logged creds (SigningKeys.encode .secret true SignedExample.sk) "")
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
