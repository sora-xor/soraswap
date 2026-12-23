/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowBatch
import SoraSwap.LedgerScale

/-!
Exact scale and capacity for conditional escrow. Admission is an optional
ledger check on the decoded transfer. It changes neither the host answers
nor the tentative writes. The same per-asset scale applies across attempts.
-/
namespace SoraSwap.CodeEscrowScale
open CodePolicy (Loaded)
open CodeEscrowCommit (execute proposal post effect posted)
open CodeEscrowHistory (Attempt Local accepted packets payment localStep)
open CodeEscrowBatch (run atKey)
open LedgerScale (Safe AtScale checked amount)
open Ledger (Admit Op Asset)
open Escrow (Config State)
open EscrowExecution (Context Call Result)
open EscrowJournal (record)

variable {n : Nat} {sc : Asset → Nat} {l u : Ledger.State n} {auth : Admit n}
  {o : Option (Op n)} {x : Loaded} {file : CodeImage.File} {c : Config n}
  {s : State n} {ctx : Context n} {i : Nat} {op : Call n} {out : Result n}

def Precise (sc : Asset → Nat) (o : Option (Op n)) :=
  ∀ a ∈ o.toList, AtScale (sc a.asset) (amount a.action)

def strict (sc : Asset → Nat) (ctx : Context n) :=
  {ctx with auth := checked sc ctx.auth}

def enforce (sc : Asset → Nat) (a : Attempt n) :=
  {a with ctx := strict sc a.ctx}

def packet (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) :=
  (proposal file c ctx s i op).bind (·.op)

theorem effect_iff (safe : Safe sc l) :
    effect (checked sc auth) l o = some u ↔
      effect auth l o = some u ∧ Precise sc o ∧ Safe sc u := by
  cases o with
  | none => simp [effect,Precise]; intro h; exact h ▸ safe
  | some a => simpa [effect,Precise] using
      (LedgerScale.checked_step (auth := auth) (o := a) (t := u) safe)

theorem sameProposal (file : CodeImage.File) (c : Config n) (ctx : Context n) (s : State n)
    (i : Nat) (op : Call n) (sc : Asset → Nat) :
    proposal file c (strict sc ctx) s i op = proposal file c ctx s i op := by
  cases op <;> rfl

/-- This compares the exact decoded packet, even when a proposed change
has no transfer. It does not assume that the image is certified. -/
theorem execute_iff (safe : Safe sc s.ledger) :
    execute file c (strict sc ctx) s i op = some out ↔
      execute file c ctx s i op = some out ∧ Precise sc (packet file c ctx s i op) ∧
      Safe sc out.state.ledger := by
  rw [execute,sameProposal,execute,packet]
  cases proposal file c ctx s i op with
  | none => simp
  | some p =>
    simp only [Option.bind_some,post,Option.map_eq_some_iff,strict,effect_iff safe]
    constructor
    · rintro ⟨u,⟨paid,scale,last⟩,rfl⟩
      exact ⟨⟨u,paid,rfl⟩,scale,last⟩
    · rintro ⟨⟨u,paid,rfl⟩,scale,last⟩
      exact ⟨u,⟨paid,scale,last⟩,rfl⟩

theorem rejected (safe : Safe sc s.ledger) (fail : execute file c ctx s i op = none) :
    execute file c (strict sc ctx) s i op = none := by
  cases hit : execute file c (strict sc ctx) s i op with
  | none => rfl
  | some r =>
    have ordinary := ((execute_iff safe).mp hit).1
    rw [fail] at ordinary
    contradiction

theorem recorded (ok : CodeEscrowImage.Checked x) (localBook : Local s)
    (paid : execute x.file c ctx s i op = some out) :
    (packet x.file c ctx s i op).toList = record c out.state i := by
  obtain ⟨_,_,_,_,_,proposed,_,saved,_,_⟩ :=
    CodeEscrowJournal.recorded ok (atKey localBook i) paid
  rw [packet,proposed,Option.bind_some,saved]

/-- An admitted escrow payment is a transfer. The initial supply capacity
thus suffices, and exact amount representation is the only additional
condition needed for the stricter check. -/
theorem settle (ok : CodeEscrowImage.Checked x) (localBook : Local s)
    (safe : Safe sc s.ledger) :
    execute x.file c (strict sc ctx) s i op = some out ↔
      execute x.file c ctx s i op = some out ∧ Precise sc (packet x.file c ctx s i op) := by
  rw [execute_iff safe]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,?_⟩
  rintro ⟨paid,scale⟩
  refine ⟨paid,scale,?_⟩
  obtain ⟨_,_,p,_,_,_,proposed,moved,_,_⟩ := CodeEscrowCommit.applied paid
  have good := EscrowJournal.positive c out.state i
  rw [← recorded ok localBook paid] at good
  simp only [packet,proposed,Option.bind_some] at good scale
  cases h : p.op with
  | none =>
    simp [effect,h] at moved
    exact moved ▸ safe
  | some a =>
    obtain ⟨_,_,_,transfer,_⟩ := good a (by simp [h])
    have precise := scale a (by simp [h])
    apply LedgerScale.preserve (o := a) (auth := ctx.auth) safe ((LedgerScale.atScale_iff (safe.digits _)).mp precise).1
    · simpa [transfer,Ledger.issued] using safe.capacity a.asset
    · simpa [effect,h] using moved

def Fits (sc : Asset → Nat) (ops : List (Op n)) :=
  ∀ a ∈ ops, AtScale (sc a.asset) (amount a.action)

private theorem saved (ok : CodeEscrowImage.Checked x) (localBook : Local s)
    (paid : execute x.file c ctx s i op = some out) (ys : List (Attempt n)) :
    Local out.state ∧
      payment c (run x.file c out.state ys).1 i ctx.actor op =
        (packet x.file c ctx s i op).toList := by
  have step := paid
  rw [posted ok (atKey localBook i)] at step
  have valid := localStep localBook step
  refine ⟨valid,?_⟩
  rw [recorded ok localBook paid,CodeEscrowBatch.history ok valid]
  exact CodeEscrowHistory.recover step (CodeEscrowHistory.history c out.state ys)

/-- Recover the precise transfer amounts from ordinary attempt arguments,
the returned acceptance bits and the final book. Each attempt starts from
its predecessor's committed ledger, including after a failed attempt. -/
theorem batch (ok : CodeEscrowImage.Checked x) (localBook : Local s) (safe : Safe sc s.ledger)
    (xs : List (Attempt n)) :
    let result := run x.file c s (xs.map (enforce sc))
    Safe sc result.1.ledger ∧ Fits sc (packets c result.1 (accepted xs result.2)) := by
  induction xs generalizing s with
  | nil => exact ⟨safe,by simp [Fits,packets,accepted]⟩
  | cons a xs ih =>
    simp only [List.map_cons,enforce,run]
    cases hit : execute x.file c (strict sc a.ctx) s a.id a.call with
    | none => exact ih localBook safe
    | some result =>
      obtain ⟨paid,exactAmount,last⟩ := (execute_iff safe).mp hit
      obtain ⟨valid,terms⟩ := saved ok localBook paid (xs.map (enforce sc))
      obtain ⟨finalSafe,tail⟩ := ih valid last
      refine ⟨finalSafe,?_⟩
      simp only [Option.map_some,Option.getD_some,Option.isSome_some,accepted,packets,
        List.flatMap_cons,terms]
      intro b mem
      exact (List.mem_append.mp mem).elim (exactAmount b) (tail b)

/-- No successful ordinary payment loses admission precisely when all
accepted amounts fit. Equality includes each individual decision bit. -/
theorem unchanged (ok : CodeEscrowImage.Checked x) (localBook : Local s)
    (safe : Safe sc s.ledger) (xs : List (Attempt n)) :
    let result := run x.file c s xs
    run x.file c s (xs.map (enforce sc)) = result ↔
      Fits sc (packets c result.1 (accepted xs result.2)) := by
  constructor
  · intro same
    have precise := (batch (c := c) ok localBook safe xs).2
    rw [same] at precise
    exact precise
  induction xs generalizing s with
  | nil => intro; rfl
  | cons a xs ih =>
    simp only [List.map_cons,enforce,run]
    cases hit : execute x.file c a.ctx s a.id a.call with
    | none =>
      rw [rejected safe hit]
      intro fits
      have tail := ih localBook safe fits
      simp only [Option.map_none,Option.getD_none,tail]
    | some result =>
      obtain ⟨valid,terms⟩ := saved ok localBook hit xs
      intro fits
      simp only [Option.map_some,Option.getD_some,Option.isSome_some,accepted,packets,
        List.flatMap_cons,terms] at fits
      have exactAmount : Precise sc (packet x.file c a.ctx s a.id a.call) :=
        fun p mem => fits p (List.mem_append_left _ mem)
      have strictHit := (settle ok localBook safe).mpr ⟨hit,exactAmount⟩
      have last := ((execute_iff safe).mp strictHit).2.2
      have tail := ih valid last (fun p mem => fits p (List.mem_append_right _ mem))
      rw [strictHit]
      simp only [Option.map_some,Option.getD_some,tail]

def Stored (sc : Asset → Nat) (s : State n) :=
  ∀ i r, s.book i = some r → AtScale (sc r.terms.asset) r.terms.amount

private theorem writes {receipt : Option (Escrow.Receipt n)} {t : State n}
    (prior : Stored sc s) (step : Escrow.Step c auth s i receipt t)
    (scale : Fits sc (record c t i)) : Stored sc t := by
  intro j row seen
  by_cases same : j = i
  · subst j
    cases step with
    | fund offer slot l _ valid _ =>
      simp only [Escrow.write,ite_true,Option.some.injEq] at seen
      subst row
      have packetMem :
          ⟨offer.asset,.transfer offer.owner c.custody offer.amount⟩ ∈
            record c (Escrow.write s i ⟨offer,slot,none⟩ l) i := by
        simp [record,Escrow.write,EscrowJournal.booked,EscrowJournal.leg,Nat.ne_of_gt valid.1]
      exact scale _ packetMem
    | finish offer slot _ _ found _ =>
      simp only [Escrow.write,ite_true,Option.some.injEq] at seen
      subst row
      exact prior i ⟨offer,slot,none⟩ found
  cases step <;> simp only [Escrow.write,ite_eq_right same] at seen <;> exact prior j row seen

theorem stored (ok : CodeEscrowImage.Checked x) (localBook : Local s) (safe : Safe sc s.ledger)
    (prior : Stored sc s) (xs : List (Attempt n)) :
    Stored sc (run x.file c s (xs.map (enforce sc))).1 := by
  induction xs generalizing s with
  | nil => exact prior
  | cons a xs ih =>
    simp only [List.map_cons,enforce,run]
    cases hit : execute x.file c (strict sc a.ctx) s a.id a.call with
    | none => exact ih localBook safe prior
    | some result =>
      obtain ⟨paid,exactAmount,last⟩ := (execute_iff safe).mp hit
      unfold Precise at exactAmount
      rw [recorded ok localBook paid] at exactAmount
      rw [posted ok (atKey localBook a.id)] at paid
      exact ih (localStep localBook paid) last
        (writes prior (EscrowExecution.refinement paid) exactAmount)

/-- The total obligation in any finite set of names fits at the asset
scale too, even when the opening book has unrelated prior obligations. -/
theorem reserves (safe : Safe sc s.ledger) (terms : Stored sc s)
    (covered : EscrowExecution.Covered c s) (coin : Asset) (ids : List Nat)
    (distinct : ids.Nodup) :
    AtScale (sc coin) (EscrowExecution.reserved s coin ids) := by
  refine LedgerScale.atScale (safe.digits coin) ?_
    (Nat.lt_of_le_of_lt (Nat.le_trans (covered coin ids distinct)
      (LedgerScale.balance_bound safe.backed coin c.custody)) (safe.capacity coin))
  clear distinct
  induction ids with
  | nil => exact Nat.dvd_zero _
  | cons j js ih =>
    simp only [EscrowExecution.reserved,List.map_cons,List.sum_cons] at ih ⊢
    refine Nat.dvd_add ?_ ih
    cases found : s.book j with
    | none => exact Nat.dvd_zero _
    | some r =>
      have exactAmount := terms j r found
      obtain ⟨offer,slot,receipt⟩ := r
      cases receipt with
      | some => exact Nat.dvd_zero _
      | none =>
        simp only [EscrowExecution.due,EscrowExecution.units]
        split
        · rename_i equal
          subst coin
          exact ((LedgerScale.atScale_iff (safe.digits _)).mp exactAmount).1
        exact Nat.dvd_zero _

end SoraSwap.CodeEscrowScale
