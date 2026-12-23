# SPDX-License-Identifier: Apache-2.0
"""Connect a synthetic browser stake to the committed row and the checked output."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeFarmOrigins
import SoraSwap.FarmAuditExamples
open SoraSwap
open PermitFunding (people)
open FarmTicketExamples (accepted policy delivery purchase approval)
open FarmAllowanceExamples (denied refused repeated)
open FarmPostedExamples (start opening unit manager)
open CodeFarmOrigins (issued Source)
open MultiSigner (events journal)
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
"""

POSTED = """
def row : MultiSigner.Row 3 := ⟨purchase.tag,purchase.inv.entry,⟨10,.transfer 0 1 (2*unit)⟩⟩
theorem single : journal start.ledger refused = [] ++ row :: [] := rfl
theorem directory : SharedSafety.Coherent (events refused) := fun _ _ _ _ _ => rfl
theorem checked :
    SharedSafety.accept policy.users start.ledger refused (WriterAudit.permits policy) = true := by
  refine Bool.and_eq_true_iff.mpr ⟨?_,FarmAuditExamples.paidOnce⟩
  change SharedCheck.check people.verification people.sha
    [.release 0 accepted.val true,.invoke purchase,.invoke denied] [PostedHistory.batch purchase] = true
  refine SharedCheck.check_iff.mpr ⟨?_,by simp,by simp⟩
  intro b mem
  obtain rfl := List.mem_singleton.mp mem
  refine ⟨0,accepted.val,rfl,by simp,?_⟩
  intro j req browser seen _ _
  simp at seen
  exact ⟨seen.2.2,seen.2.1⟩
theorem replay :
    SharedSafety.accept policy.users opening repeated (WriterAudit.permits policy) = false := by
  simp [SharedSafety.accept,FarmAuditExamples.replayDenied]
"""


class FarmOriginsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeFarmOrigins", "SoraSwap.FarmAuditExamples")

    def test_browser_creation_and_deadline(self):
        check_bundle(MODEL + """
example : issued accepted.val.body = some 100 := by
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
  exact CodeFarmOrigins.timing (p := people) (j := 0) (req := accepted) rfl rfl bound
def times (time ttl : String) := BodyCodec.encode fun name =>
  if name = "creation_time_ms" then some time else
    if name = "transaction_ttl_ms" then some ttl else none
#guard issued (times "100" "900000") == some 100
#guard [("0","900000"),("0100","900000"),("-1","900000"),("100","900001"),
    ("100","0900000")].all fun (time,ttl) => (issued (times time ttl)).isNone
""", ROOT / "formal")

    def test_synthetic_stake_and_denied_retry(self):
        check_bundle(MODEL + POSTED + """
example :
    ∃ a actor r i j msg, Source (p := people) policy (manager 7) a accepted actor r i j msg ∧
      a.ticket.key = 0 ∧ msg.prep.created = 100 ∧
      actor = 0 ∧ r = .stake ∧ i = .stake "alpha" (2*unit) ∧
      SharedSafety.Protected refused 0 ∧
      (∀ cut, SharedObserver.Before (events refused) cut
        (.signature 0 (CanonicalRequest.signed (people.sha 0) accepted.val)) ↔ 0 < cut) := by
  obtain ⟨l,x,tail,u,w,t,a,req,s,v,r,actor,i,q,j,msg,receipt,secure,app,paid,named,
    decoded,early,source,all,_⟩ := CodeFarmOrigins.atRow directory checked (fun _ => rfl)
      (FarmPosted.initial (manager 7) 3) FarmAllowanceExamples.replayed.2 single
  have tag : some (0,accepted) = some (a.ticket.key,req) := receipt.identified
  obtain ⟨key,rfl⟩ := Prod.mk.inj (Option.some.inj tag)
  have exact : CodeFarmSigned.decode policy.users (manager 7) policy.resolve 0 accepted.val.body =
      some (0,.stake,.stake "alpha" (2*unit)) := by
    obtain ⟨other,tag,_,_,read⟩ := WriterBody.recovered
      (x := purchase) (PostedHistory.lookup_iff.mp FarmTicketExamples.picked)
    have id : some (0,accepted) = some (0,other) := tag
    cases id
    rw [show approval.ticket.key = 0 from rfl] at read
    rw [CodeFarmSigned.decode,read]
    rfl
  rw [← key,exact] at decoded
  cases decoded
  have time : issued accepted.val.body = some 100 :=
    CodeFarmOrigins.timing (p := people) (j := 0) (req := accepted) rfl rfl
      (BrowserSubmission.submitted delivery).choose_spec
  refine ⟨a,0,.stake,.stake "alpha" (2*unit),j,msg,source,key.symm,
    Option.some.inj (source.created.symm.trans time),rfl,rfl,rfl,by rw [key]; exact secure.privateKey,?_⟩
  intro cut
  rw [key,all]
  constructor
  · rintro ⟨k,b,hit,_⟩
    cases cut
    · simp at hit
    · omega
  · intro pos
    have sent : SignerTimeline.Event.send j (.browser msg) ∈ events refused := by
      obtain ⟨_,_,split,_⟩ := early.2
      have seen : SignerTimeline.Event.send j (.browser msg) ∈ events l := by rw [split]; simp
      rw [receipt.history]
      simpa [events] using Or.inl (b := SignerTimeline.Event.send j (.browser msg) ∈ events tail) seen
    have len : (events refused).length = 1 := rfl
    exact ⟨j,msg,by rwa [List.take_of_length_le (by omega)],source⟩
""", ROOT / "formal")

    def test_scan_covers_secret_and_adjacent_private_text(self):
        check_bundle(MODEL + """
def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def creds : ClientEcho.Credentials :=
  ⟨some (SigningKeys.encode .secret false SignedExample.sk),none,["profile-token"]⟩
def scan (xs : List (MultiSigner.Step people 3)) (k : ClientEcho.Credentials) (left right : String) :=
  PrivateCoverage.scan codec k (events xs) [] ["profile-token"]
    [(true,ClientEcho.utf8 left),(true,ClientEcho.utf8 right)]
#guard scan refused creds "stake" "2"
#guard !(scan refused creds "profile-" "token")
#guard !(scan refused {creds with privateKey := none} "stake" "2")
#guard !(scan (refused ++ [.observe (.exposePassword 2)]) creds "stake" "2")
#guard !(scan (refused ++ [.observe (.exposeKey 7)]) creds "stake" "2")
#guard !(scan refused creds (SigningKeys.encode .secret true SignedExample.sk) "")
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
