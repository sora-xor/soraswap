/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEffectCheck

/-!
Separate the writes around each handler's selected event. Iroha groups
moves with relocations and account changes with definition registration
in its Effects type. Here the programs themselves give a sharper bound.
-/
namespace SoraSwap.NativeAuxiliary

open Iroha Iroha.Isi.Asset Iroha.Isi.Asset.Numeric
open NativeHandlerSegments (Posting Segmented)
open NativeEffects (Segment)
open NativePosting (extras mark)

def Allowed : LedgerEvent → Prop
  | .move .. | .burn .. | .account _ true => True
  | _ => False

section Programs
variable {σ τ α β : Type}

/-- Inspect all continuations, including both outcomes of each admission
    policy decision. Family and authorization writes are outside the ledger. -/
private def Confined : Prog σ α → Prop
  | .ret _ | .fail _ => True
  | .view k => ∀ w, Confined (k w)
  | .setFam _ k | .setAuthz _ k => Confined k
  | .ledger e k => Allowed e ∧ Confined k

private theorem chain {p : Prog σ α} {f : α → Prog σ β}
    (first : Confined p) (rest : ∀ a, Confined (f a)) : Confined (p >>= f) := by
  change Confined (p.bind f)
  induction p with
  | ret a => exact rest a
  | fail => trivial
  | view k ih => exact fun w => ih w (first w)
  | setFam _ _ ih | setAuthz _ _ ih => exact ih first
  | ledger _ _ ih => exact ⟨first.1, ih first.2⟩

private theorem lifted {p : Prog σ α} (lens : Lens τ σ) (ok : Confined p) :
    Confined (p.lift lens) := by
  induction p with
  | ret | fail => trivial
  | view k ih => exact fun w => ih _ (ok _)
  | setFam _ _ ih => exact fun _ => ih ok
  | setAuthz _ _ ih => exact ih ok
  | ledger _ _ ih => exact ⟨ok.1, ih ok.2⟩

private theorem writes {p : Prog σ α} (ok : Confined p) (w : World σ) :
    ∀ e ∈ p.trace w, Allowed e := by
  induction p generalizing w with
  | ret | fail => simp [Prog.trace]
  | view k ih => exact ih _ (ok w) w
  | setFam _ _ ih | setAuthz _ _ ih => exact ih ok _
  | ledger e k ih =>
    intro x mem
    simp only [Prog.trace] at mem
    cases h : e.apply w.ledger with
    | error _ =>
      rw [h] at mem
      exact List.mem_singleton.mp mem ▸ ok.1
    | ok l =>
      rw [h] at mem
      rcases List.mem_cons.mp mem with rfl | tail
      · exact ok.1
      · exact ih ok.2 _ _ tail

private theorem pureP (a : α) : Confined (pure a : Prog σ α) := trivial
private theorem viewP : Confined (view : Prog σ (World σ)) := fun _ => trivial
private theorem requireP (b e) : Confined (require b e : Prog σ Unit) := by
  unfold require
  split <;> trivial
private theorem expectP (o : Option α) (e) : Confined (expect o e : Prog σ α) := by
  cases o <;> trivial
private theorem readP (r : Except Err α) : Confined (readResult r : Prog σ α) := by
  cases r <;> trivial
private theorem inspectP (f : W → Except Err α) : Confined (Numeric.read f) :=
  fun w => readP (f w)
private theorem changeP (f : σ → σ) : Confined (modifyFam f) := fun _ => trivial
private theorem setP (s : σ) : Confined (setFam s) := trivial
private theorem mutateP (f : W → Except Err State) : Confined (mutate f) :=
  chain (inspectP _) setP
private theorem moveP (s t q) : Confined (move s t q : Prog σ Unit) := ⟨trivial,trivial⟩

private theorem collectP (k p r b) : Confined (Maintenance.collect k p r b) := by
  unfold Maintenance.collect
  exact chain viewP fun _ => chain (requireP _ _) fun _ => chain (readP _) fun _ =>
    chain (requireP _ _) fun _ => chain (requireP _ _) fun _ =>
    chain (moveP _ _ _) fun _ => changeP _

private theorem receiptsP (k ps b rs) : Confined (Maintenance.applyReceipts k ps b rs) := by
  induction rs generalizing b with
  | nil => exact pureP _
  | cons r rs ih =>
    unfold Maintenance.applyReceipts
    refine chain (expectP _ _) fun p => ?_
    split
    · exact chain (collectP _ _ _ _) fun _ =>
        chain viewP fun _ => chain (readP _) fun _ => chain (setP _) fun _ => ih _
    · exact chain (pureP _) fun _ =>
        chain viewP fun _ => chain (readP _) fun _ => chain (setP _) fun _ => ih _

private theorem settlement (k) : Confined (settle k) := by
  apply lifted
  unfold Maintenance.settle
  refine chain viewP fun _ => chain (readP _) fun item => ?_
  cases item with
  | none => exact pureP _
  | some p =>
    refine chain (receiptsP _ _ _ _) fun _ => ?_
    split
    · exact chain viewP fun _ => chain (setP _) fun _ => chain viewP fun _ => chain (readP _) setP
    · exact chain (pureP _) fun _ => chain viewP fun _ => chain (readP _) setP

private theorem updateP (k r) : Confined (updateControl k r) :=
  chain (settlement _) fun _ => mutateP _

private theorem prepareP (a s t q b receive act purpose) (ok : Confined receive) :
    Confined (prepare a s t q b receive act purpose) := by
  unfold prepare
  exact chain (inspectP _) fun _ => chain ok fun _ => chain (inspectP _) fun _ =>
    chain (settlement _) fun _ => chain (settlement _) fun _ => inspectP _

private theorem persistP (p : Plan) : Confined (persistPlan p) := by
  unfold persistPlan
  cases p.controlAfter <;> cases p.retail <;>
    first | exact chain (pureP _) fun _ => pureP _
          | exact chain (pureP _) fun _ => mutateP _
          | exact chain (updateP _ _) fun _ => pureP _
          | exact chain (updateP _ _) fun _ => mutateP _

private theorem payP (p : Plan) : Confined (principal p) := by
  unfold principal
  refine chain viewP fun _ => chain (readP _) fun _ => chain (requireP _ _) fun _ =>
    chain (moveP _ _ _) fun _ => chain (changeP _) fun _ => chain (mutateP _) fun _ => ?_
  split
  · exact mutateP _
  · exact pureP _

private theorem recordP (p) : Confined (NativeHandlerSegments.record p) := by
  unfold NativeHandlerSegments.record
  split
  · exact mutateP _
  · exact pureP _

private theorem planP (p) : Confined (applyPlan p false) := by
  simp only [applyPlan, Bool.not_false, ↓reduceIte]
  refine chain (inspectP _) fun _ => ?_
  refine chain (pureP _) fun _ => ?_
  split
  · exact chain (mutateP _) fun _ => chain (settlement _) fun _ => chain (settlement _) fun _ =>
      chain (payP _) fun _ => persistP _
  · exact chain (pureP _) fun _ => chain (settlement _) fun _ => chain (settlement _) fun _ =>
      chain (payP _) fun _ => persistP _

private theorem wrappedP (a hash p) : Confined (wrap a hash p) := by
  unfold wrap Transcript.wrap
  refine chain ?_ fun _ => chain ?_ fun _ => chain (planP p) fun _ =>
    chain (changeP _) fun _ => pureP _
  · unfold Transcript.flush
    exact chain viewP fun _ => chain (readP _) fun _ => setP _
  · unfold Transcript.prepareState
    exact chain viewP fun _ => chain (readP _) fun _ => chain (setP _) fun _ => pureP _

private theorem debitP (s q) : Confined (debit s q) := by
  have burnP (k n) : Confined (burn k n : Prog State Unit) := ⟨trivial,trivial⟩
  unfold debit
  exact chain (inspectP _) fun _ => chain (settlement _) fun _ => chain (inspectP _) fun _ =>
    chain viewP fun _ => chain (burnP _ _) fun _ => chain (changeP _) fun _ => mutateP _

private theorem feeP (a d f) : Confined (charge a d f) := by
  unfold charge
  refine chain (inspectP _) fun keys => ?_
  cases keys.2 with
  | none =>
    unfold feeBurn
    refine chain (inspectP _) fun _ => chain (settlement _) fun _ => chain (inspectP _) fun ctrl =>
      chain (debitP _ _) fun _ => ?_
    cases ctrl
    · exact pureP _
    · exact updateP _ _
  | some dst =>
    unfold feeTransfer
    exact chain (inspectP _) fun _ => chain (inspectP _) fun _ =>
      chain (prepareP _ _ _ _ _ _ _ _ (inspectP _)) fun _ => chain viewP fun _ => wrappedP _ _ _

private theorem admissionP (a d hint) : Confined (admit a d hint) := by
  have write : Confined (ledger (.account d true) : Prog State Unit) := ⟨trivial,trivial⟩
  have grant (t) : Confined (setAuthz t : Prog State Unit) := trivial
  intro w
  dsimp only
  split
  · exact pureP _
  · refine chain (readP _) fun p => chain ?_ fun _ => ?_
    · cases p.fee
      · exact pureP _
      · exact feeP _ _ _
    · unfold Admission.create
      refine chain viewP fun _ => chain (readP _) fun _ => chain write fun _ => ?_
      cases p.role
      · exact chain (pureP _) fun _ => changeP _
      · exact chain (grant _) fun _ => changeP _

private theorem prepareSendP (a s t q) :
    Confined (NativeHandlerSegments.prepareSend a s t q) :=
  prepareP _ _ _ _ _ _ _ _ (admissionP _ _ _)

end Programs

private theorem around {σ : Type} {p : Prog σ Unit} {w u : World σ} {r : Segment}
    (h : Posting p w u r) : ∀ e ∈ r.prior ++ r.later, Allowed e := by
  cases h with
  | register | registerSpace => simp
  | burn =>
    simp only [List.append_nil]
    exact writes (settlement _) _
  | mint =>
    simp only [NativeHandlerSegments.mintRow, List.append_nil]
    intro e mem
    exact (List.mem_append.mp mem).elim (writes (admissionP _ _ _) _ e) (writes (settlement _) _ e)
  | send =>
    simp only [NativeHandlerSegments.transferRow, NativeHandlerSegments.applyRow]
    intro e mem
    rcases List.mem_append.mp mem with prior | after
    · rcases List.mem_append.mp prior with prep | plan
      · exact writes (prepareSendP _ _ _ _) _ _ prep
      rcases List.mem_append.mp plan with fees | dst
      · exact (List.mem_append.mp fees).elim (writes (recordP _) _ e) (writes (settlement _) _ e)
      · exact writes (settlement _) _ _ dst
    · exact writes (persistP _) _ _ after

variable {l v : Iroha.Ledger} {rows : List Segment}

private theorem extras_cons (r : Segment) (rest : List Segment) :
    extras (mark (r :: rest)) = (r.prior ++ r.later) ++ extras (mark rest) := by
  have keep (es : List LedgerEvent) : es.filter (fun _ => true) = es := by
    induction es <;> simp_all
  simp [extras, mark, List.filter_map, Function.comp_def, keep]

/-- Neither implicit admission nor settlement can introduce a definition,
    remove an account, relocate a balance, retire a definition or mint. -/
theorem fenced (h : Segmented l rows v) :
    ∀ e ∈ extras (mark rows), Allowed e := by
  induction h with
  | empty => simp [extras, mark]
  | cons first _ ih =>
    rw [extras_cons]
    cases first with
    | issued _ _ post _ =>
      exact fun e mem => (List.mem_append.mp mem).elim (around post e) (ih e)

theorem no_mint (h : Segmented l rows v) (d : AssetDefId) :
    mintedBy d (extras (mark rows)) = 0 := by
  suffices ∀ es : List LedgerEvent, (∀ e ∈ es, Allowed e) → mintedBy d es = 0 from
    this _ (fenced h)
  intro es bound
  induction es with
  | nil => rfl
  | cons e rest ih =>
    have head : e.minted d = 0 := by
      have first := bound e (.head _)
      cases e <;> first | rfl | contradiction
    change e.minted d + mintedBy d rest = 0
    rw [head, ih (fun x mem => bound x (.tail _ mem))]

theorem minted (h : Segmented l rows v) (d : AssetDefId) :
    mintedBy d (NativeEffects.trace rows) = mintedBy d (NativeEffects.principal rows) := by
  have eq : mintedBy d (NativePosting.full (mark rows)) =
      mintedBy d (NativePosting.selected (mark rows)) + mintedBy d (extras (mark rows)) :=
    NativePosting.split_volume (·.minted d) (mark rows)
  simpa only [NativePosting.full_mark, NativePosting.selected_mark, no_mint h, Nat.add_zero] using eq

theorem burned (rows : List Segment) (d : AssetDefId) :
    burnedBy d (NativeEffects.trace rows) =
      burnedBy d (NativeEffects.principal rows) + burnedBy d (extras (mark rows)) := by
  rw [← NativePosting.full_mark, ← NativePosting.selected_mark]
  exact NativePosting.split_volume (·.burned d) (mark rows)

/-- Additional burns are the entire difference in supply between principal
    accounting and all ledger writes of a successful handler batch. -/
theorem supply (h : Segmented l rows v) (d : AssetDefId) :
    v.supply d + burnedBy d (NativeEffects.principal rows) + burnedBy d (extras (mark rows)) =
      l.supply d + mintedBy d (NativeEffects.principal rows) := by
  rw [Nat.add_assoc, ← burned, ← minted h]
  exact replay_supply h.replayed d (h.toBatch.replayed.2 d)

end SoraSwap.NativeAuxiliary

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeAuxiliary.fenced, `SoraSwap.NativeAuxiliary.no_mint,
      `SoraSwap.NativeAuxiliary.minted, `SoraSwap.NativeAuxiliary.burned,
      `SoraSwap.NativeAuxiliary.supply] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked auxiliary writes, exact principal minting and additional burns"
