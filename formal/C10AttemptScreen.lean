/- SPDX-License-Identifier: Apache-2.0 -/
import C10AttemptSecurity

/-! Run the disclosure argument directly from the offline checks.
Each row uses its own population until an execution link identifies it. -/
namespace AttemptScreen
open SoraSwap
open MultiSigner (Step events)
open SignerTimeline (Population Event)
open WireList (Capture)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open WireTrace (browser)
open WirePrivacy (joined fields)
open AttemptGate (release)
open WalletScreen (Safe)
open WriterCredentials (outputs)
set_option Elab.async false

variable {n : Nat} {p : Population} {s : Ledger.State n} {xs : List (Step p n)}
  {es : List (Event p)} {vs us : List Capture} {cap : Capture} {enc : Encoding}
  {protect : Users} {ps : List Packet} {rows : List Row} {raw b part : Bytes}
  {forms : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}
  {order : List (Option Channel)} {env : ClientIdentity.Present}
  {client : ClientIdentity.Request} {user pwd : String}

def Separate (es : List (Event p)) (forms : Codecs) (secrets : Credentials)
    (idle : List Nat) (texts : List String) (rows : List Row) (b : Bytes) :=
  Safe p es forms secrets idle texts [] b ∧
  ∀ a ∈ rows, Safe a.run.p (events a.run.xs) a.policy.forms a.policy.credentials
    a.policy.idle a.policy.texts [] b

theorem single (main : CodeC10Intervals.check forms secrets es idle texts b = true)
    (seed : SeedIntervals.check forms secrets b = true) : Safe p es forms secrets idle texts [] b := by
  have ready := PrivateCoverage.ready_iff.mp (Bool.and_eq_true_iff.mp main).1
  have keys : ∀ i, WalletRegistry.InScope es idle [] i →
      WriterCredentials.Protected p i b ∧ SeedIntervals.Safe (p.secret i) b := by
    intro i use
    simp only [WalletRegistry.InScope,List.not_mem_nil,false_and,exists_false,or_false] at use
    exact ⟨fun _ hit => (CodeC10Intervals.safe main hit).1 i use,SeedIntervals.safe ready seed use⟩
  exact ⟨⟨ready.1,by simp [WriterCredentials.Texts],ready,fun i h => (keys i h).1,
    fun _ hit => CodeC10Intervals.safe main hit,
    fun _ hit _ _ seen cut _ form => CodeC10Intervals.covered main hit seen cut form⟩,keys⟩

theorem separate (main : CodeC10Intervals.check forms secrets es idle texts b = true)
    (localPass : WriterCredentials.Screened rows b)
    (seed : SeedIntervals.check forms secrets b = true)
    (checks : ∀ a ∈ rows, SeedIntervals.check a.policy.forms a.policy.credentials b = true) :
    Separate es forms secrets idle texts rows b :=
  ⟨single main seed,fun a hit => single (localPass a hit) (checks a hit)⟩

theorem narrow (safe : Separate es forms secrets idle texts rows b) (hit : List.IsInfix part b) :
    Separate es forms secrets idle texts rows part :=
  ⟨WirePrivacy.narrow safe.1 hit,fun a mem => WirePrivacy.narrow (safe.2 a mem) hit⟩

theorem checked (pass : WirePrivacy.audit es forms secrets idle texts rows us raw ps order = true) :
    Separate es forms secrets idle texts rows (joined us raw ps order) := by
  simp only [WirePrivacy.audit,WriterCredentials.permitted,WalletScreen.test,
    Bool.and_eq_true,List.all_eq_true] at pass
  exact separate pass.1.1 pass.1.2 pass.2.1 pass.2.2

theorem guarded (ok : release env client enc protect s xs forms secrets idle texts ps rows order vs = some raw) :
    Separate (events xs) forms secrets idle texts rows (joined (browser (events xs)) raw ps order) ∧
    Separate (events xs) forms secrets idle texts rows (joined vs raw ps order) ∧
    ∀ out ∈ outputs raw ps order, Separate (events xs) forms secrets idle texts rows out := by
  obtain ⟨old,_,_,_,sent,paid⟩ := WireTaira.accepted.mp (AttemptGate.accepted.mp ok).1
  obtain ⟨base,_,screens⟩ := WalletScreen.accepted.mp old
  refine ⟨checked sent,checked paid,?_⟩
  intro out mem
  obtain ⟨main,localPass⟩ := (WriterCredentials.accepted.mp base).2.2 out mem
  exact separate main localPass (screens out mem).1 (screens out mem).2

theorem password (mem : cap ∈ browser (events xs)) (field : utf8 pwd ∈ fields cap)
    (login : secrets.login = some (user,pwd)) (nonempty : pwd ≠ "") :
    release env client enc protect s xs forms secrets idle texts ps rows order vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro out pass
  have safe := (guarded pass).1.1
  have self : List.IsInfix (utf8 pwd) (utf8 pwd) := ⟨[],[],by simp⟩
  exact safe.privacy.forms _ (WirePrivacy.inside mem field) _ _ .literal self pwd
    ⟨nonempty,pwd,.password login,.inl rfl⟩ self

open Lean in
run_elab do
  for name in #[`AttemptScreen.single,
      `AttemptScreen.separate,
      `AttemptScreen.narrow,
      `AttemptScreen.checked,
      `AttemptScreen.guarded,
      `AttemptScreen.password] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end AttemptScreen
