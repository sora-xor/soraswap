/- SPDX-License-Identifier: Apache-2.0 -/
import C10WalletBalance

namespace WalletAdmission
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativePosting (Tagged Reconciled full selected extras auxiliary)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey burnedBy)
open NativeWallet (paid received volume)
open Native (debit credit)
open NativeC10Conservation (Closing)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}

variable {s : Ledger.State n} {id : Nat}
  {u : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged}
open NativeLegs (Cut localState incoming outgoing)
open NativeC10HistoryApproval (Authorized Signer)
open WriterCredentials (Confidential outputs Protected)
open NativeOwnerRules (owner)

open WalletRegistry (ids InScope)
open WalletScreen (release)


open WalletRegistry (ids)
open WalletBalance (policy)
open WalletScreen (test)
variable {base : Users}

theorem short {b : Bytes} (small : b.length < 43) :
    SeedIntervals.check forms secrets b = true := by
  apply SeedIntervals.intervals.mpr
  intro part cut
  exact SeedScreen.checked.mpr fun _ _ key _ =>
    SeedScreen.short (Nat.lt_of_le_of_lt cut.length_le small) key

theorem checked (old : WriterCredentials.release enc s steps forms secrets idle texts ps rows order =
      some raw)
    (small : ∀ out ∈ outputs raw ps order, out.length < 43) :
    release enc (policy enc base steps idle rows) s steps forms secrets idle texts ps rows order = some raw ↔
    SignerRoster.bound EdPublic.derive p (ids (events steps) idle rows) = true ∧
    WalletRegistry.coherent enc p (ids (events steps) idle rows) = true := by
  rw [WalletScreen.accepted,policy,WalletRegistry.canonical,Bool.and_eq_true]
  exact ⟨fun h => h.2.1,fun h => ⟨old,h,fun b mem =>
    ⟨short (small b mem),fun _ _ => short (small b mem)⟩⟩⟩

/-- The recorded signers already have the required key bindings. Only
the extra idle profiles need an additional binding hypothesis. -/
theorem sufficient
    (linked : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      layout (policy enc base steps idle rows) strict network p s w endStore steps ts bs ps rows)
    (old : WriterCredentials.release enc s steps forms secrets idle texts ps rows order = some raw)
    (small : ∀ out ∈ outputs raw ps order, out.length < 43)
    (extra : ∀ i, i ∈ idle ∨ (∃ row ∈ rows, i ∈ row.policy.idle) →
      p.verification i = EdPublic.derive (p.secret i))
    (agree : WalletRegistry.coherent enc p (ids (events steps) idle rows) = true) :
    release enc (policy enc base steps idle rows) s steps forms secrets idle texts ps rows order = some raw := by
  refine (checked old small).mpr ⟨SignerRoster.bound_iff.mpr ?_,agree⟩
  intro i hit
  rcases WalletRegistry.member.mp hit with active|more
  · have span := (NativeC10WriterHistory.paired linked).1
    have report := (NativeC10History.checked span (WriterCredentials.accepted.mp old).2.1).2.1
    exact EdBinding.key.mp (report.keys i active)
  · exact extra i more

theorem secured
    (linked : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
      layout (policy enc base steps idle rows) strict network p s w endStore steps ts bs ps rows)
    (old : WriterCredentials.release enc s steps forms secrets idle texts ps rows order = some raw)
    (small : ∀ out ∈ outputs raw ps order, out.length < 43)
    (extra : ∀ i, i ∈ idle ∨ (∃ row ∈ rows, i ∈ row.policy.idle) →
      p.verification i = EdPublic.derive (p.secret i))
    (agree : WalletRegistry.coherent enc p (ids (events steps) idle rows) = true)
    (active : bs ≠ []) :
    WalletBalance.Secured enc chain layout (policy enc base steps idle rows) strict network p s w endStore
      steps ts bs ps forms secrets idle texts rows raw order := by
  exact WalletBalance.automatic linked (sufficient linked old small extra agree) active

/-- Four copies of a ten-byte synthetic writer response fit below
the minimum length for any complete encoded seed. -/
theorem repeated :
    test forms secrets [WriterChecks.row]
      (CoverPayment.shown ++ CoverPayment.shown ++ CoverPayment.shown ++ CoverPayment.shown) = true := by
  rw [test,Bool.and_eq_true,List.all_eq_true]
  have len : (CoverPayment.shown ++ CoverPayment.shown ++ CoverPayment.shown ++
      CoverPayment.shown).length < 43 := by decide +kernel
  exact ⟨short len,fun _ _ => short len⟩

/-- Only synthetic secrets enter the fixture. The verification key is
the public derivation by construction, shared by both idle profiles. -/
def directory : Population :=
  { CoverPayment.users with verification := fun _ => EdPublic.derive SignedExample.sk }

def inactive : List (Step directory 2) := []

theorem enrollment (enc : Encoding) (base : Users) :
    WalletRegistry.valid enc (policy enc base inactive [1,2] []) directory [1,2] = true := by
  change WalletRegistry.valid enc (WalletRegistry.users enc base directory [1,2]) directory [1,2] = true
  rw [WalletRegistry.canonical,Bool.and_eq_true,SignerRoster.bound_iff,WalletRegistry.coherent_iff]
  exact ⟨fun _ _ => rfl,fun _ _ _ _ _ => rfl⟩

theorem empty
    (pass : PrivateCoverage.ready forms secrets ([] : List (SignerTimeline.Event p)) idle texts = true)
    (clean : CodeC10Prefixes.read forms secrets CodeC10Scan.start [(true,[])] = true)
    (keys : WalletRegistry.valid enc protect p idle = true) :
    release enc protect s ([] : List (Step p n)) forms secrets idle texts [] [] [] = some [] := by
  refine WalletScreen.accepted.mpr ⟨WriterCredentials.accepted.mpr ⟨rfl,?_,?_⟩,?_,?_⟩
  · rw [NativeC10History.verify,Bool.and_eq_true]
    refine ⟨rfl,?_⟩
    rw [NativeC10Output.check,CodeC10Prefixes.approve,Bool.and_eq_true,List.all_eq_true]
    exact ⟨pass,fun ch _ => clean⟩
  · intro out mem
    change out ∈ [[],[],[],[],[]] at mem
    simp at mem
    subst out
    refine ⟨Bool.and_eq_true_iff.mpr ⟨pass,?_⟩,by simp [WriterCredentials.Screened]⟩
    rw [CodeC10Intervals.starts,List.all_eq_true]
    intro i _
    simpa only [List.drop_nil] using clean
  · simpa only [ids,SignerRoster.ids,MultiSigner.events,List.filterMap_nil,
      SignerRoster.active,List.flatMap_nil,List.append_nil,List.nil_append] using keys
  · intro out mem
    change out ∈ [[],[],[],[],[]] at mem
    simp at mem
    subst out
    exact ⟨short (by decide),by simp⟩

open CoverPayment (modelCodecs localCredentials shown)

theorem accepted (enc : Encoding) (base : Users) :
    release enc (policy enc base inactive [1,2] []) CoverPayment.opening inactive
      modelCodecs localCredentials [1,2] [] [] [] [] = some [] := by
  have tested := Bool.and_eq_true_iff.mp CoverPayment.checkedBytes
  refine empty ?_ ?_ (enrollment enc base)
  · have secret : PrivateCoverage.includes modelCodecs localCredentials SignedExample.sk = true :=
      (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp tested.1).1).1)
        _ List.mem_cons_self
    unfold PrivateCoverage.ready
    simp only [List.all_nil,List.all_cons,Bool.true_and,Bool.and_true]
    exact Bool.and_eq_true_iff.mpr ⟨secret,secret⟩
  · have last := List.all_eq_true.mp tested.2 shown.length (List.mem_range.mpr (by omega))
    rw [List.drop_length] at last
    exact last

open Lean in
run_elab do
  for name in #[`WalletAdmission.short,
      `WalletAdmission.checked,
      `WalletAdmission.sufficient,
      `WalletAdmission.secured,
      `WalletAdmission.repeated,
      `WalletAdmission.enrollment,
      `WalletAdmission.empty,
      `WalletAdmission.accepted] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end WalletAdmission
