/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalLimits

/-! Reconcile a finite set of approvals with a sequence of successful
batches. Tickets are removed on use, even if the batch spent less than
the limit. Unused tickets retain their original order. -/
namespace SoraSwap.TicketLedger
open PrincipalLimits
open PostedHistory (Batch)
open SharedCheck (Keys request)

variable {n : Nat} {pk : Keys} {book rest middle : List (Ticket n)}
    {t : Ticket n} {b : Batch n} {bs more : List (Batch n)}

def available (pk : Keys) (bs : List (Batch n)) (t : Ticket n) :=
  !(bs.any fun b => decide (request pk b = some (identity t)))

abbrev Line (n : Nat) := Ticket n × Batch n

def Accounts (pk : Keys) (book : List (Ticket n)) (bs : List (Batch n))
    (rest : List (Ticket n)) (lines : List (Line n)) :=
  lines.map Prod.snd = bs ∧ book.Perm (lines.map Prod.fst ++ rest) ∧
    ∀ p ∈ lines, request pk p.2 = some (identity p.1) ∧
      ∀ u, cost u p.2.ops ≤ limit p.1 u

def cap (u : Bucket n) (book : List (Ticket n)) :=
  (book.map fun t => limit t u).sum

def spent (u : Bucket n) (bs : List (Batch n)) :=
  (bs.map fun b => cost u b.ops).sum

def expired (u : Bucket n) (lines : List (Line n)) :=
  (lines.map fun p => limit p.1 u - cost u p.2.ops).sum

theorem ok : run pk book bs = some rest ↔
    valid book = true ∧ process pk book bs = some rest := by
  unfold run
  split <;> simp_all

theorem stable (pass : run pk book bs = some rest) :
    rest = book.filter (available pk bs) := by
  induction bs generalizing book with
  | nil =>
    obtain ⟨_,eq⟩ := ok.mp pass
    have same : book = rest := Option.some.inj eq
    rw [same,eq_comm,List.filter_eq_self]
    intros; rfl
  | cons x xs ih =>
    obtain ⟨good,go⟩ := ok.mp pass
    obtain ⟨mid,h,next⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨a,_,tag,_,rfl⟩ := (consume_iff good).mp h
    have ran : run pk (remove book (identity a)) xs = some rest :=
      ok.mpr ⟨restrict good List.filter_sublist,next⟩
    rw [ih ran,remove,List.filter_filter]
    congr 1
    funext t
    simp [available,tag,eq_comm,Bool.not_or,Bool.and_comm]

theorem remains (pass : run pk book bs = some rest) :
    valid rest = true ∧ rest.Sublist book := by
  rw [stable pass]
  exact ⟨restrict (ok.mp pass).1 List.filter_sublist,List.filter_sublist⟩

theorem remaining (pass : run pk book bs = some rest) :
    t ∈ rest ↔ t ∈ book ∧ ∀ b ∈ bs, request pk b ≠ some (identity t) := by
  rw [stable pass]
  simp [available]

theorem split :
    run pk book (bs ++ more) = some rest ↔
      ∃ mid, run pk book bs = some mid ∧ run pk mid more = some rest := by
  rw [ok,process,PostedHistory.scan_append,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨good,mid,first,second⟩
    have pass : run pk book bs = some mid := ok.mpr ⟨good,first⟩
    exact ⟨mid,pass,ok.mpr ⟨(remains pass).1,second⟩⟩
  · rintro ⟨mid,first,second⟩
    exact ⟨(ok.mp first).1,mid,(ok.mp first).2,(ok.mp second).2⟩

theorem removed (good : valid book = true) (m : t ∈ book) :
    book.Perm (t :: remove book (identity t)) := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem m
  rw [exactRemoval good]
  exact List.perm_middle

theorem assign (pass : run pk book bs = some rest) :
    ∃ lines, Accounts pk book bs rest lines := by
  induction bs generalizing book with
  | nil =>
    have eq : some book = some rest := (ok.mp pass).2
    cases Option.some.inj eq
    exact ⟨[],rfl,List.Perm.refl _,by simp⟩
  | cons x xs ih =>
    obtain ⟨good,go⟩ := ok.mp pass
    obtain ⟨mid,h,next⟩ := Option.bind_eq_some_iff.mp go
    obtain ⟨a,m,tag,le,rfl⟩ := (consume_iff good).mp h
    obtain ⟨lines,atBatch,perm,amounts⟩ := ih (ok.mpr ⟨restrict good List.filter_sublist,next⟩)
    refine ⟨(a,x) :: lines,by simp [atBatch],(removed good m).trans (perm.cons a),?_⟩
    intro p hit
    rcases List.mem_cons.mp hit with rfl|mem
    · exact ⟨tag,le⟩
    · exact amounts p mem

theorem sufficient {lines : List (Line n)} (good : valid book = true)
    (account : Accounts pk book bs rest lines) :
    ∃ unused, run pk book bs = some unused ∧ unused.Perm rest := by
  obtain ⟨rfl,perm,matched⟩ := account
  induction lines generalizing book with
  | nil => exact ⟨book,ok.mpr ⟨good,rfl⟩,perm⟩
  | cons pair lines ih =>
    obtain ⟨ticket,x⟩ := pair
    have member : ticket ∈ book := perm.mem_iff.mpr List.mem_cons_self
    obtain ⟨tag,bound⟩ := matched _ List.mem_cons_self
    have step : consume pk book x = some (remove book (identity ticket)) :=
      (consume_iff good).mpr ⟨ticket,member,tag,bound,rfl⟩
    have next := ((removed good member).symm.trans perm).cons_inv
    obtain ⟨unused,pass,same⟩ := ih (restrict good List.filter_sublist) next
      (fun _ m => matched _ (List.mem_cons_of_mem _ m))
    refine ⟨unused,ok.mpr ⟨good,?_⟩,same⟩
    rw [List.map_cons,process,PostedHistory.scan,step,Option.bind_some]
    exact (ok.mp pass).2

theorem exactRun :
    (∃ rest, run pk book bs = some rest) ↔
      valid book = true ∧ ∃ rest lines, Accounts pk book bs rest lines := by
  constructor
  · rintro ⟨rest,h⟩
    exact ⟨(ok.mp h).1,rest,assign h⟩
  · rintro ⟨good,rest,lines,account⟩
    obtain ⟨unused,pass,_⟩ := sufficient good account
    exact ⟨_,pass⟩

theorem identityList {lines : List (Line n)} (account : Accounts pk book bs rest lines) :
    bs.map (request pk) = (lines.map Prod.fst).map (fun t => some (identity t)) := by
  rw [← account.1,List.map_map,List.map_map]
  exact List.map_congr_left (fun x m => (account.2.2 x m).1)

theorem unique (pass : run pk book bs = some rest) :
    (bs.map (request pk)).Nodup := by
  obtain ⟨lines,h⟩ := assign pass
  have ids := ((h.2.1.map identity).nodup_iff.mp (valid_iff.mp (ok.mp pass).1).1)
  rw [List.map_append,List.nodup_append] at ids
  rw [identityList h]
  have eq : (fun t : Ticket n => some (identity t)) = Option.some ∘ identity := rfl
  rw [eq,← List.map_map]
  exact ids.1.map Option.some (fun _ _ ne eq => ne (Option.some.inj eq))

theorem reconcile {lines : List (Line n)} (account : Accounts pk book bs rest lines)
    (u : Bucket n) : cap u book = spent u bs + expired u lines + cap u rest := by
  have eq := (account.2.1.map (fun t => limit t u)).sum_nat
  rw [cap,eq,List.map_append,List.sum_append,← account.1]
  apply congrArg (· + cap u rest)
  have matched := account.2.2
  clear account eq
  induction lines with
  | nil => rfl
  | cons x xs ih =>
    have h := (matched x List.mem_cons_self).2 u
    have tail := ih (fun _ m => matched _ (List.mem_cons_of_mem _ m))
    simp only [spent,expired,List.map_cons,List.sum_cons] at tail ⊢
    omega

theorem bounded (pass : run pk book bs = some rest) (u : Bucket n) :
    spent u bs + cap u rest ≤ cap u book := by
  obtain ⟨_,h⟩ := assign pass
  have eq := reconcile h u
  omega

end SoraSwap.TicketLedger
