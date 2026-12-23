# SPDX-License-Identifier: Apache-2.0
"""Adaptive escrow reads and writes, payer isolation and whole-output protection."""
from pathlib import Path
import unittest

from lean_test_support import build_lean_modules
from test_code_escrow_commit import _image
from test_code_escrow_release import COMMON, IMPORTS
from check_asset_access import check_bundle

ROOT = Path(__file__).resolve().parents[1]
SESSION = """
open CodeEscrowSession (Scope Same within)
open CodeEscrowAdaptive (Plan Reply Response Policy collect bit)
open CodeEscrowFunds (Balances allowed charge)
open CodeEscrowIsolation (Rule publicRule precise capacity uses)
set_option exponentiation.threshold 512

deriving instance DecidableEq for CodeEscrowReceipt.Receipt
deriving instance DecidableEq for Response

-- Scopes can overlap, as for ID 4. ID 5 is read-only, 6 can be closed,
-- 8 can only be opened, and ID 9 is entirely out of scope.
def scope : Scope :=
  ⟨fun i => i = 4 ∨ i = 8,fun i => i = 4 ∨ i = 6,fun i => i = 4 ∨ i = 5⟩
def payer (i : Fin 4) := i = 0 ∨ i = 1
def cash (deposit reserve extra : Nat) : Ledger.State 4 :=
  ⟨fun _ => if extra = 0 then .unlimited else .closed,
   fun coin => if coin = 10 then deposit + reserve + extra else 0,
   fun coin i => if coin ≠ 10 then 0 else if i = 0 then deposit else
     if i = 1 then reserve else if i = 2 then extra else 0⟩
def book (variant : Bool) (i : Nat) : Option (Escrow.Row 4) :=
  if i = 5 then
    if variant then some ⟨⟨3,10,20,15,.escrow 0 42⟩,8,none⟩
    else some ⟨⟨0,10,20,15,.escrow 2 42⟩,12,none⟩
  else if i = 6 then
    some ⟨⟨0,10,10,15,.escrow 2 42⟩,11,
      if variant then some ⟨3,14,.accepted 42 true⟩ else some ⟨0,12,.cancelled⟩⟩
  else if i = 8 then
    if variant then some ⟨⟨3,10,10,18,.escrow 0 112⟩,6,none⟩
    else some ⟨⟨0,10,20,0,.escrow 3 77⟩,7,none⟩
  else if i = 9 ∧ variant then some ⟨⟨0,10,10,12,.escrow 3 777⟩,5,none⟩
  else none
def first : Escrow.State 4 := ⟨cash 50 40 0,book false⟩
def second : Escrow.State 4 := ⟨cash 50 40 30,book true⟩
theorem booksAgree : Same scope first second := by
  constructor <;> intro i h <;> simp only [scope] at h <;> rcases h with rfl | rfl <;> rfl
theorem payers : Balances payer first.ledger second.ledger := by
  constructor
  · intro coin; simp [first,second,cash]
  · intro coin who paid
    rcases paid with rfl | rfl <;> simp [first,second,cash]
def grant : Rule 4 := fun _ _ _ _ => true
def strict := precise (fun _ => 27) grant
def startPlan (q : Nat) : Plan 4 scope :=
  .read maker 5 (.inr rfl) fun state =>
    if state == some [1,20,15,42,1,0] then
      .ask maker 4 (.openEscrow 2 10 q 15 42) [] (.inl rfl) fun opened =>
        if opened.2 then
          .read taker 4 (.inl rfl) fun active =>
            if active == some [1,q,15,42,1,0] then
              .ask (delivered 4 42) 4 .trigger rawEvent (.inl rfl) fun settled =>
                if settled.2 then
                  .read maker 4 (.inl rfl) fun _ =>
                    .ask maker 8 offer [] (.inr rfl) fun _ =>
                      .ask taker 6 (.accept 42) [] (.inr rfl) fun _ => .done
                else .ask maker 4 .cancel [] (.inl rfl) fun _ => .done
            else .done
        else .read maker 4 (.inl rfl) fun _ => .done
    else .done
def transcript (policy : Policy 4) (s : Escrow.State 4) (q : Nat := 20) :=
  collect image cfg policy s (startPlan q)
def bits (rows : List (Response 4)) := rows.filterMap bit
def views (rows : List (Response 4)) :=
  rows.filterMap fun row => match row with | .view v => v | _ => none
def replies (rows : List (Response 4)) :=
  rows.filterMap fun row => match row with | .writer r => some r | _ => none
"""


class EscrowAdaptiveTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        build_lean_modules("SoraSwap.CodeEscrowIsolation", "SoraSwap.CodeEscrowEvent",
                           "SoraSwap.PermitFunding")
        cls.subject = "import SoraSwap.CodeEscrowIsolation\n" + IMPORTS + _image() + COMMON + SESSION

    def test_interactive_views_and_receipts_hide_unrelated_changes(self):
        check_bundle(self.subject + """
example : within scope (delivered 6 42) 9 .trigger := Or.inr rfl
example : ¬ within scope (delivered 9 42) 6 .trigger := by
  change ¬ ((9 : Nat) = 4 ∨ 9 = 6)
  decide
#guard first.ledger.balance 10 2 != second.ledger.balance 10 2 &&
  first.ledger.supply 10 != second.ledger.supply 10
#guard [5,6,8,9].all fun i => first.book i != second.book i
#guard CodeEscrowRead.query image cfg taker first 6 != CodeEscrowRead.query image cfg taker second 6
def rows := transcript (publicRule grant) first
#guard rows == transcript (publicRule grant) second
#guard bits rows == [true,true,false,false]
#guard views rows == [[1,20,15,42,1,0],[1,20,15,42,1,0],[1,20,15,42,2,15]]
#guard ((replies rows)[1]?.bind fun r => r.1.bind (·.proposal)) ==
  some ([⟨10,.transfer 1 2 20⟩],some 20)
#guard ((replies rows)[1]?.bind (·.1)).map (·.publications) ==
  some [.table 31,.json rawEvent,.table 32,.json rawEvent,.table 33,
    .account 1,.account 2,.account 1,.account 2,.asset 10,.quantity 20,.scope 0]
""", ROOT / "formal")

    def test_isolation_for_public_and_scale_checked_rules(self):
        check_bundle(self.subject + """
theorem guarded (q : Nat) : uses payer (startPlan q) := by
  simp only [startPlan,uses]
  repeat' first | intro data | split | simp only [uses] | apply And.intro | trivial | exact Or.inl rfl
theorem bound (extra : Nat) (small : extra = 0 ∨ extra = 30) :
    capacity (fun _ => 27) (cash 50 40 extra).supply := by
  intro coin
  rcases small with rfl | rfl <;> by_cases h : coin = 10 <;>
    simp [cash,h,LedgerScale.limit,LedgerScale.tick] <;> decide +kernel
example {x} (ok : CodeEscrowImage.Checked x) (rule : Rule 4) (q : Nat) :
    collect x.file cfg (publicRule rule) first (startPlan q) =
      collect x.file cfg (publicRule rule) second (startPlan q) :=
  CodeEscrowIsolation.independent ok booksAgree (Or.inr rfl) payers rule _ (guarded q)
example {x} (ok : CodeEscrowImage.Checked x) (rule : Rule 4) (q : Nat) :
    collect x.file cfg (precise (fun _ => 27) rule) first (startPlan q) =
      collect x.file cfg (precise (fun _ => 27) rule) second (startPlan q) :=
  CodeEscrowIsolation.checked ok booksAgree (Or.inr rfl) payers
    (bound 0 (.inl rfl)) (bound 30 (.inr rfl)) rule _ (guarded q)
example {x} (ok : CodeEscrowImage.Checked x) (a b : Policy 4) (q : Nat) :
    collect x.file cfg a first (startPlan q) = collect x.file cfg b second (startPlan q) ↔
    bits (collect x.file cfg a first (startPlan q)) = bits (collect x.file cfg b second (startPlan q)) :=
  CodeEscrowAdaptive.disclosure ok a b booksAgree _
""", ROOT / "formal")

    def test_depositor_and_vault_balances_can_change_admission(self):
        check_bundle(self.subject + """
def lowMaker := {second with ledger := cash 19 40 61}
def full := transcript (publicRule grant) second
def reduced := transcript (publicRule grant) lowMaker
example : ¬ Balances payer first.ledger lowMaker.ledger := by
  intro same
  have h := same.funds 10 0 (.inl rfl)
  change 50 = 19 at h
  contradiction
#guard bits reduced == [false] && views reduced == [[1,20,15,42,1,0],[0,0,0,0,0,0]]
#guard first.ledger.supply 10 != lowMaker.ledger.supply 10 &&
  second.ledger.supply 10 == lowMaker.ledger.supply 10
#guard ((replies full).head?.map Prod.fst) == ((replies reduced).head?.map Prod.fst)
#guard charge image cfg maker second 4 offer == charge image cfg maker lowMaker 4 offer
-- Both imported books contain the same open row but only one wallet
-- has enough custody to release it. A failed exit leaves the row open.
def lowVault := {held with ledger := cash 37 12 1}
def releasePlan : Plan 4 scope :=
  .ask (delivered 4 42) 4 .trigger rawEvent (.inl rfl) fun _ =>
    .read maker 4 (.inl rfl) fun _ => .done
def released (s : Escrow.State 4) := collect image cfg (publicRule grant) s releasePlan
#guard charge image cfg (delivered 4 42) lowVault 4 .trigger ==
  some (some ⟨10,.transfer 1 2 13⟩)
#guard bits (released held) == [true] && views (released held) == [[1,13,15,42,2,15]]
#guard bits (released lowVault) == [false] && views (released lowVault) == [[1,13,15,42,1,0]]
#guard (replies (released held)).map Prod.fst == (replies (released lowVault)).map Prod.fst
""", ROOT / "formal")

    def test_policy_scale_and_capacity_decisions(self):
        check_bundle(self.subject + """
def noTrigger : Rule 4 := fun _ _ op _ => match op with | .trigger => false | _ => true
def cancelPath := transcript (publicRule noTrigger) first
#guard cancelPath == transcript (publicRule noTrigger) second
#guard bits cancelPath == [true,false,true]
#guard ((replies cancelPath)[1]?.bind fun r => r.1.bind (·.proposal)) ==
  some ([⟨10,.transfer 1 2 20⟩],some 20)
#guard ((replies cancelPath)[2]?.bind fun r => r.1.bind (·.proposal)) ==
  some ([⟨10,.transfer 1 0 20⟩],some 20)
#guard transcript strict first == transcript strict second &&
  transcript strict first == transcript (publicRule grant) first
#guard transcript strict first 13 == transcript strict second 13
#guard bits (transcript strict first 13) == [false] &&
  bits (transcript (publicRule grant) first 13) == [true,true,false,false]
-- Equal payer balances no longer suffice if the supply exceeds capacity,
-- or if admission independently consults an unrelated wallet.
def huge := {first with ledger := cash 50 40 (LedgerScale.limit (fun _ => 27) 10)}
#guard transcript (publicRule grant) first == transcript (publicRule grant) huge
#guard bits (transcript strict huge) == [false]
def dependent : Policy 4 := fun s _ _ _ _ _ => s.ledger.balance 10 2 == 0
#guard bits (transcript dependent first) == [true,true,false,false]
#guard bits (transcript dependent second) == [false]
""", ROOT / "formal")

    def test_private_output_coverage_spans_view_and_writer_boundaries(self):
        check_bundle(self.subject + r"""
def encode : Response 4 → Chunks
  | .view (some data) => frame ["view",toString (data[1]?.getD 0)]
  | .view none => frame ["missing"]
  | .writer (_,ok) => frame ["write",if ok then "ok" else "denied"]
def render (rows : List (Response 4)) := rows.flatMap encode
def output (c : Credentials) (texts : List String) (printer : List (Response 4) → Chunks := render) :=
  CodeEscrowAdaptive.release image cfg strict first (startPlan 20) printer
    (frame ["head"]) (frame ["end"]) codecs c sentEvents [] texts
#guard output (creds []) [] == some (frame ["head","view","20","write","ok","view","20",
    "write","ok","view","20","write","denied","write","denied","end"])
#guard ["headview","20write","okview","deniedwrite","deniedend"].all fun t =>
  (output (creds [t]) [t]).isNone
#guard (output ⟨none,none,[]⟩ []).isNone && (output (creds []) ["missing-coverage"]).isNone
def escaped : Response 4 → Chunks
  | .view .. => frame ["watch","\\u00"]
  | .writer .. => frame ["41","done"]
#guard (output (creds ["watchAdone"]) ["watchAdone"] (fun rows => rows.flatMap escaped)).isNone
def halves (raw : SigningFiles.Bytes) (r : Response 4) : Chunks :=
  match r with
  | .view .. => [(true,raw.take 19)]
  | .writer .. => [(true,raw.drop 19)]
#guard [utf8 key,SigningBoundary.der (people.secret 0)].all fun raw =>
  (output (creds []) [] (fun rows => rows.flatMap (halves raw))).isNone
example {c : Credentials} {texts : List String} {chunks : Chunks}
    (sent : output c texts = some chunks) :
    PrivateCoverage.Complete codecs c sentEvents [] texts ∧
    ∀ i, CredentialBinding.Uses sentEvents i ∨ i ∈ ([] : List Nat) →
      CodeRoutePublication.Safe people i codecs texts (chunks.map Prod.snd).flatten :=
  (CodeEscrowAdaptive.safe sent).2
""", ROOT / "formal")


if __name__ == "__main__":
    unittest.main()
