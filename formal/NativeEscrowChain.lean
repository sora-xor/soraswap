/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEscrowGuards
import NativeRestart

/-! An ordinary numeric handler cannot use an account reserved by
the transaction's SCCP route list. Carry the exact list through cache
resets, registrations, admissions and arbitrary successful prefixes. -/
namespace SoraSwap.NativeEscrowChain
open Iroha (AccountId LedgerEvent)
open NativeProgram (Store Call Step perform numericResult)
open NativeDirect (Row segments)
open NativeRestart (Chain reset schedule)
open NativeEffects (principal)
open NativeEscrowGuards (transfer mint burn)

def routes (w : Store) := w.numeric.fam.custody.sccpRoutes

def allowed (xs : List AccountId) : Call → Bool
  | .transfer _ s t _ => !xs.contains s.account && !xs.contains t
  | .mint _ k _ | .burn _ k _ => !xs.contains k.account
  | .register .. => true

def Clear (xs : List AccountId) : LedgerEvent → Prop
  | .move s t _ => s.account ∉ xs ∧ t.account ∉ xs
  | .mint k _ | .burn k _ => k.account ∉ xs
  | .define .. => True
  | _ => False

variable {w u v : Store} {c : Call} {cs : List Call} {rs : List Row} {r : Row}

private theorem numeric {x} (ok : numericResult w x = .ok u) :
    ∃ y, x = .ok ((),y) ∧ u = {w with numeric := y} := by
  cases x with
  | error => contradiction
  | ok pair =>
    obtain ⟨⟨⟩,y⟩ := pair
    cases ok
    exact ⟨y,rfl,rfl⟩

theorem performed (ok : perform w c = .ok u) :
    routes u = routes w ∧ allowed (routes w) c = true := by
  cases c with
  | transfer a s t q =>
    obtain ⟨_,run,rfl⟩ := numeric ok
    refine ⟨congrArg (fun x => x.2.2.2) (NativeMintFrame.transfer_frame run),?_⟩
    simpa [allowed,routes] using transfer run
  | mint a k q =>
    obtain ⟨_,run,rfl⟩ := numeric ok
    exact ⟨NativeMintFrame.mint_routes run,by simpa [allowed,routes] using mint run⟩
  | burn a k q =>
    obtain ⟨_,run,rfl⟩ := numeric ok
    refine ⟨congrArg (fun x => x.2.2.2) (NativeMintFrame.burn_frame run),?_⟩
    simpa [allowed,routes] using burn run
  | register a i space =>
    simp only [perform] at ok
    split at ok <;> try contradiction
    split at ok <;> try contradiction
    cases ok
    exact ⟨rfl,rfl⟩

theorem event (step : Step w c r u) : Clear (routes w) r.segment.operation := by
  have guard := (performed step.ok).2
  have bind := step.binds
  cases c <;> cases event : r.segment.operation <;> rw [event] at bind <;>
    simp only [NativeProgram.Binds] at bind <;> try contradiction
  · simp [allowed] at guard
    exact ⟨bind.2.2.2.1.2.1 ▸ guard.1,bind.2.1.symm ▸ guard.2⟩
  · simp [allowed] at guard
    rw [Clear,(Iroha.Isi.Asset.Routing.resolve_preserves_identity bind.2.1).1]
    exact guard
  · simp [allowed] at guard
    rw [Clear,(Iroha.Isi.Asset.Routing.resolve_preserves_identity bind.2.1).1]
    exact guard
  · trivial

theorem chain (exec : Chain w cs rs v) :
    routes v = routes w ∧ cs.all (allowed (routes w)) = true ∧
      ∀ e ∈ principal (segments rs), Clear (routes w) e := by
  induction exec with
  | empty => exact ⟨rfl,rfl,by simp [principal,segments]⟩
  | boundary _ ih => exact ih
  | cons first _ ih =>
    obtain ⟨same,ok⟩ := performed first.ok
    rw [same] at ih
    refine ⟨ih.1,by rw [List.all_cons,ok,ih.2.1]; rfl,?_⟩
    intro e mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact event first
    · exact ih.2.2 _ later

theorem batch (exec : NativeProgram.run w cs = .ok u) :
    routes u = routes w ∧ cs.all (allowed (routes w)) = true := by
  induction cs generalizing w with
  | nil => cases exec; exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    rw [NativeProgram.run] at exec
    cases first : perform w c with
    | error => rw [first] at exec; contradiction
    | ok mid =>
      rw [first] at exec
      obtain ⟨same,ok⟩ := performed first
      have later := ih exec
      rw [same] at later
      exact ⟨later.1,by rw [List.all_cons,ok,later.2]; rfl⟩

theorem refused (bad : cs.all (allowed (routes w)) = false) :
    ∃ err, NativeProgram.run w cs = .error err := by
  cases run : NativeProgram.run w cs with
  | error err => exact ⟨err,rfl⟩
  | ok x => rw [(batch run).2] at bad; contradiction

theorem rollback (bad : cs.all (allowed (routes w)) = false) (tail : List (List Call)) :
    ∃ err, schedule w (cs :: tail) =
      (⟨some err,[]⟩ :: (schedule w tail).1,(schedule w tail).2) := by
  obtain ⟨err,fail⟩ := refused (w := reset w) bad
  exact ⟨err,by rw [schedule,fail]⟩

theorem append (w : Store) (prior later : List (List Call)) :
    schedule w (prior ++ later) =
      ((schedule w prior).1 ++ (schedule (schedule w prior).2 later).1,
        (schedule (schedule w prior).2 later).2) := by
  induction prior generalizing w with
  | nil => simp [schedule]
  | cons head prior ih =>
    simp only [List.cons_append,schedule]
    cases NativeProgram.run (reset w) head <;> simp [ih]

/-- Inserting an offending batch changes only the receipts, even when
earlier attempts failed or registered new definitions. -/
theorem inserted (bad : cs.all (allowed (routes w)) = false) (prior later : List (List Call)) :
    ∃ err, schedule w (prior ++ cs :: later) =
      ((schedule w prior).1 ++ ⟨some err,[]⟩ :: (schedule (schedule w prior).2 later).1,
        (schedule w (prior ++ later)).2) := by
  obtain ⟨_,_,exec⟩ := NativeRestart.project (w := w) (txs := prior)
    (out := (schedule w prior).1) (v := (schedule w prior).2) rfl
  have guard : cs.all (allowed (routes (schedule w prior).2)) = false := by
    rw [(chain exec).1]; exact bad
  obtain ⟨err,rolled⟩ := rollback guard later
  exact ⟨err,by rw [append,rolled,append]⟩

end SoraSwap.NativeEscrowChain

