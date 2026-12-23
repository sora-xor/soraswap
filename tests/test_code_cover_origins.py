# SPDX-License-Identifier: Apache-2.0
"""Exercise the browser funding fixture, signing deadlines and private output checks."""
from pathlib import Path
import sys
import unittest

from lean_test_support import build_lean_modules

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
from check_asset_access import check_bundle

MODEL = """
import SoraSwap.CodeCoverOrigins
import SoraSwap.SharedBudgetExamples
open SoraSwap
open PermitFunding (people payment users request history)
open BrowserFunding (accepted)
open BrowserExample (delivery)
open SharedCheckExamples (entry)
open SignedFunding (start output config backed unit)
open CoverExecution.Projection (initial)
open CodeCoverOrigins (issued Source)
open MultiSigner (events journal)
set_option Elab.async false
set_option exponentiation.threshold 512
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000
"""

POSTED = """
def approval : AssetPermit.Approval 2 :=
  ⟨⟨0,accepted.val,"fixture-cover","cover.policy_manager","fund_reserve",
    CoverPosted.Route.fund.signature,[("amount","1")]⟩,
   [.transfer (.fixed 7) .authority (.fixed 1) (.param "amount")]⟩
def resolve : AssetInstruction.Resolution 2 :=
  ⟨fun who => if who = "alice" then some 0 else none,fun _ => none,
   ⟨fun _ _ => none,fun _ _ => none,fun _ _ => none,fun _ => none,
    fun _ _ _ => none,fun _ _ _ _ => none,fun _ => 28,fun _ _ _ _ _ => none⟩⟩
def policy : PostedHistory.Policy 2 := ⟨accepted.val.network,users,resolve,[approval]⟩
def manager : CoverPosted.Manager 2 :=
  ⟨"fixture-cover",config,⟨1,3,false,false,0,4,true,1000,5,20,2,2,unit,50⟩,fun _ => 3⟩
def row : MultiSigner.Row 2 := ⟨some (0,accepted),entry,payment⟩
theorem single : journal start (history entry) = [] ++ row :: [] := rfl
theorem directory : SharedSafety.Coherent (events (history entry)) := fun _ _ _ _ _ => rfl

theorem picked : PostedHistory.lookup policy (PostedHistory.batch (request entry)) =
    some approval := by
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
  have route := bound.evidence.route
  have aliasFree := BrowserSubmission.unchanged delivery "contract_alias" (by decide)
  have parsed : AssetPayload.read approval.ticket.signature (approval.ticket.fields "payload") =
      some approval.ticket.args := by
    change AssetPayload.read CoverPosted.Route.fund.signature
      (BrowserExample.context.fields delivery.sent.req.body "payload") = some [("amount","1")]
    rw [BrowserExample.quoted_call.1]
    decide +kernel
  refine PostedHistory.lookup_iff.mpr ⟨0,accepted.val,rfl,rfl,?_,
    ⟨rfl,route.1,route.2.1,route.2.2,bound.authority,bound.address,aliasFree,bound.entry,
      rfl,rfl,?_,parsed⟩,⟨[("amount",.quantity unit)],rfl,rfl⟩⟩
  · change [approval].filter (AssetPermit.matchesRequest approval.ticket.key
      approval.ticket.request) = [approval]
    simp [AssetPermit.matchesRequest]
  · change CoverPosted.Route.fund.signature ∈ AssetSignatures.all
    decide +kernel

theorem checked :
    SharedSafety.accept policy.users start (history entry) (WriterAudit.permits policy) = true := by
  obtain ⟨shared,valid⟩ := Bool.and_eq_true_iff.mp SharedBudgetExamples.good
  refine Bool.and_eq_true_iff.mpr ⟨shared,?_⟩
  obtain ⟨key,req,tag,_,issued⟩ := PostedHistory.lookup_iff.mp picked
  change some (0,accepted.val) = some (key,req) at tag
  cases tag
  have permit : WriterAudit.permits policy 0 accepted.val = some (request entry).inv.ops :=
    AssetPermit.permits_iff.mpr ⟨approval,issued⟩
  have one : EffectAudit.batches start (SignerAudit.inputs (history entry)) = [request entry] := rfl
  have tagged : (request entry).tag = some (0,accepted) := rfl
  simp only [EffectAudit.accept,EffectAudit.replay,one,List.all_cons,List.all_nil,Bool.and_true,
    EffectAudit.permitted,tagged,Bool.and_eq_true] at valid ⊢
  exact ⟨valid.1,valid.2.1,decide_eq_true permit⟩

theorem posted : PostedHistory.scan (CoverPosted.step policy manager) (initial start)
    (PostedHistory.posted start (history entry)) = some {initial start with ledger := output} := by
  have one : PostedHistory.posted start (history entry) =
      [PostedHistory.batch (request entry)] := rfl
  rw [one,PostedHistory.scan,CoverPosted.step,picked]
  rfl
"""


class CoverOriginsTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeCoverOrigins", "SoraSwap.SharedBudgetExamples")

    def test_creation_time_and_lifetime(self):
        check_bundle(MODEL + """
example : issued accepted.val.body = some 100 := by
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted delivery
  exact CodeCoverOrigins.timing (p := people) (j := 0) (req := accepted) rfl rfl bound
def times (time ttl : String) := BodyCodec.encode fun name =>
  if name = "creation_time_ms" then some time else
    if name = "transaction_ttl_ms" then some ttl else none
#guard issued (times "100" "900000") == some 100
#guard [("0","900000"),("0100","900000"),("-1","900000"),("100","900001"),
    ("100","0900000")].all fun (time,ttl) => (issued (times time ttl)).isNone
""", ROOT / "formal")

    def test_committed_funding_and_first_visible_signature(self):
        check_bundle(MODEL + POSTED + """
example : ∃ a j msg, Source (p := people) policy manager a accepted 0 .fund (.fund unit) j msg ∧
    msg.prep.created = 100 ∧ manager.now a.ticket = 3 ∧
    row.op = ⟨7,.transfer 0 1 unit⟩ ∧ SharedSafety.Protected (history entry) 0 ∧
    (∀ cut, SharedObserver.Before (events (history entry)) cut
      (.signature 0 (CanonicalRequest.signed (people.sha 0) accepted.val)) ↔ 0 < cut) := by
  obtain ⟨l,x,tail,t,a,req,s,v,r,actor,i,j,msg,receipt,secure,app,prior,post,later,paid,
    read,decoded,restored,early,source,all,_⟩ := CodeCoverOrigins.atRow directory checked
      (fun _ => rfl) (CoverExecution.initialized config backed) posted single
  have tag : some (0,accepted) = some (a.ticket.key,req) := receipt.identified
  obtain ⟨key,rfl⟩ := Prod.mk.inj (Option.some.inj tag)
  have route : r = .fund := by
    have root := congrArg AssetAccess.Entry.name receipt.entry
    have eq : r.name = "cover.policy_manager.fund_reserve" := app.entry.symm.trans root.symm
    cases r <;> first | rfl | contradiction
  subst r
  have kind := app.fields
  cases i <;> try contradiction
  rename_i q
  have movement : (⟨7,.transfer (0 : Fin 2) 1 unit⟩ : Ledger.Op 2) =
      ⟨7,.transfer actor 1 q⟩ := paid.2.2.1
  cases movement
  have time : issued accepted.val.body = some 100 :=
    CodeCoverOrigins.timing (p := people) (j := 0) (req := accepted) rfl rfl
      (BrowserSubmission.submitted delivery).choose_spec
  refine ⟨a,j,msg,source,Option.some.inj (source.created.symm.trans time),rfl,paid.2.2.1,
    by rw [key]; exact secure.privateKey,?_⟩
  intro cut
  rw [key,all]
  constructor
  · rintro ⟨k,b,hit,_⟩
    cases cut
    · simp at hit
    · omega
  · intro pos
    have sent : SignerTimeline.Event.send (p := people) j (.browser msg) ∈ events l := by
      obtain ⟨_,_,split,_⟩ := early.2
      rw [split]; simp
    have full : SignerTimeline.Event.send (p := people) j (.browser msg) ∈ events (history entry) := by
      rw [receipt.history]
      simpa [events] using Or.inl (b := SignerTimeline.Event.send j (.browser msg) ∈ events tail) sent
    have len : (events (history entry)).length = 1 := rfl
    exact ⟨j,msg,by rwa [List.take_of_length_le (by omega)],source⟩
""", ROOT / "formal")

    def test_profile_data_and_key_scan(self):
        check_bundle(MODEL + """
def codec : ResponseTokens.Codecs := ⟨id,id,id⟩
def creds : ClientEcho.Credentials :=
  ⟨some (SigningKeys.encode .secret false SignedExample.sk),none,["private-policy"]⟩
def scan (xs : List (MultiSigner.Step people 2)) (k : ClientEcho.Credentials) (left right : String) :=
  PrivateCoverage.scan codec k (events xs) [1] ["private-policy"]
    [(true,ClientEcho.utf8 left),(true,ClientEcho.utf8 right)]
def xs := history entry
#guard scan xs creds "fund_reserve" "1"
#guard !(scan xs creds "private-" "policy")
#guard !(scan xs {creds with privateKey := none} "fund_reserve" "1")
#guard !(scan xs {creds with files := []} "fund_reserve" "1")
#guard !(scan (xs ++ [.observe (.exposePassword 2)]) creds "fund_reserve" "1")
#guard !(scan (xs ++ [.observe (.exposeKey 1)]) creds "fund_reserve" "1")
#guard !(scan xs creds (SigningKeys.encode .secret true SignedExample.sk) "")
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
