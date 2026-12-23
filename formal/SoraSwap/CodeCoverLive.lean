/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CoverScan

/-!
Maintain the one-based live table used by the expiry scanner. Zero denotes
an absent slot or ID. Closing an interior policy relocates the last live
policy. The count and both maps are updated only on successful calls.
-/
namespace SoraSwap.CodeCoverLive
open CoverScan (Table Valid Dense Live Indexed)
open CoverScan.Projection (erase)
open CoverExecution (Config Controls Call State Ticket active)
open CoverExecution.Projection (lookup initial nextId issue execute close)

def empty : Table := ⟨0,fun _ => 0,fun _ => 0⟩

def append (b : Table) (id : Nat) : Table :=
  ⟨b.count + 1,fun j => if j = b.count + 1 then id else b.slot j,
    fun key => if key = id then b.count + 1 else b.index key⟩

def remove (b : Table) (id : Nat) : Table :=
  let i := b.index id
  let moved := b.slot b.count
  ⟨b.count - 1,
    fun j => if j = b.count then 0 else if j = i then moved else b.slot j,
    fun key => if key = id then 0 else if key = moved then i else b.index key⟩

/-- Density by itself puts no constraints on unused forward slots. -/
def Cleared (b : Table) := ∀ j, ¬ Valid b.count j → b.slot j = 0

variable {n : Nat} {b : Table} {s t : State n} {id j : Nat}
  {c : Config n} {k : Controls n} {auth : Ledger.Admit n} {actor : Fin n} {now : Nat}
  {terms : CoverExecution.Terms} {push : Bool} {action : Call n}

theorem initialized (l : Ledger.State n) :
    Dense empty ∧ Indexed empty (initial l) ∧ Cleared empty := by
  refine ⟨⟨?_,?_⟩,⟨rfl,?_⟩,fun _ _ => rfl⟩
  · intro _ h
    simp [Valid,empty] at h
    omega
  · simp [empty]
  · simp [empty,Live,lookup,initial]

theorem location (d : Dense b) (ok : Indexed b s) (live : Live s id) :
    1 ≤ b.index id ∧ b.index id ≤ s.live ∧ b.slot (b.index id) = id := by
  obtain ⟨valid,hit⟩ := d.reverse id ((ok.2 id).mpr live)
  exact ⟨valid.1,ok.1 ▸ valid.2,hit⟩

theorem positive (d : Dense b) (ok : Indexed b s) (valid : Valid b.count j) :
    0 < b.slot j ∧ b.index (b.slot j) = j := by
  have roundTrip := d.forward j valid
  have present : b.index (b.slot j) ≠ 0 := roundTrip.symm ▸ Nat.ne_of_gt valid.1
  obtain ⟨_,found,_⟩ := (ok.2 _).mp present
  exact ⟨(CoverExecution.located found).1,roundTrip⟩

theorem absent (ok : Indexed b s) (missing : lookup s id = none) : b.index id = 0 := by
  apply Classical.byContradiction
  intro present
  obtain ⟨_,found,_⟩ := (ok.2 _).mp present
  rw [missing] at found
  contradiction

theorem appendDense (d : Dense b) (fresh : b.index id = 0) : Dense (append b id) := by
  constructor
  · intro j valid
    by_cases last : j = b.count + 1
    · simp [append,last]
    have prev : Valid b.count j := by simp only [Valid,append] at valid; unfold Valid; omega
    have hit := d.forward j prev
    have other : b.slot j ≠ id := by
      intro same
      rw [same,fresh] at hit
      have := prev.1
      omega
    simp [append,last,other,hit]
  · intro key present
    by_cases same : key = id
    · simp [append,same,Valid]
    simp only [append,ite_eq_right same] at present ⊢
    obtain ⟨v,hit⟩ := d.reverse key present
    have ne : b.index key ≠ b.count+1 := by have := v.2; omega
    exact ⟨⟨v.1,Nat.le_succ_of_le v.2⟩,by rw [ite_eq_right ne,hit]⟩

theorem removed (d : Dense b) (present : b.index id ≠ 0) :
    remove b id = erase b (b.index id) := by
  simp only [remove,erase,(d.reverse id present).2]

theorem removeDense (d : Dense b) (present : b.index id ≠ 0) : Dense (remove b id) := by
  rw [removed d present]
  exact d.after (d.reverse id present).1

theorem remaining (d : Dense b) (present : b.index id ≠ 0) (key : Nat) :
    (remove b id).index key ≠ 0 ↔ b.index key ≠ 0 ∧ key ≠ id := by
  obtain ⟨valid,hit⟩ := d.reverse id present
  rw [removed d present,d.removed valid,hit]

theorem appendCleared (clean : Cleared b) (id : Nat) : Cleared (append b id) := by
  intro j out
  simp only [append,Valid] at out ⊢
  exact (ite_eq_right (show j ≠ b.count + 1 by omega)).trans (clean j (by unfold Valid; omega))

theorem removeCleared (d : Dense b) (clean : Cleared b) (present : b.index id ≠ 0) :
    Cleared (remove b id) := by
  intro j out
  have valid := (d.reverse id present).1
  simp only [remove,Valid] at out ⊢
  split
  · rfl
  split
  · unfold Valid at valid
    omega
  exact clean j (by unfold Valid; omega)

private theorem newLookup (s : State n) (t : State n) (x : Ticket n)
    (new : t.book = s.book ++ [x]) (different : j ≠ nextId s) :
    lookup t j = lookup s j := by
  unfold lookup
  rw [new]
  unfold nextId at different
  split
  · by_cases old : j - 1 < s.book.length
    · exact List.getElem?_append_left old
    rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
  rfl

theorem buy (d : Dense b) (ok : Indexed b s)
    (ran : execute c k auth s actor now (.buy terms) = some t) :
    Dense (append b (nextId s)) ∧ Indexed (append b (nextId s)) t := by
  obtain ⟨_,_,_,_,_,_,missing,found,_,_,changed⟩ := CoverExecution.registration ran
  refine ⟨appendDense d (absent ok missing),by rw [changed]; exact congrArg Nat.succ ok.1,?_⟩
  intro id
  by_cases same : id = nextId s
  · subst id
    exact iff_of_true (by simp [append]) ⟨_,found,rfl⟩
  have book : t.book = s.book ++ [issue actor now terms] := by rw [changed]
  simp only [append,ite_eq_right same,ok.2,Live,newLookup _ _ _ book same]

private theorem retained {x y : Ticket n} (found : lookup s id = some x)
    (book : t.book = s.book.set (id-1) y) (other : j ≠ id) : lookup t j = lookup s j := by
  have pos := (CoverExecution.located found).1
  by_cases positive : 0 < j
  · have diff : id - 1 ≠ j - 1 := by omega
    simp [lookup,book,positive,List.getElem?_set_ne diff]
  simp [lookup,positive]

theorem closed {x : Ticket n} (d : Dense b) (ok : Indexed b s)
    (found : lookup s id = some x) (activeBefore : active x = 1)
    (paid : Bool) (out : Ledger.State n) :
    Dense (remove b id) ∧ Indexed (remove b id) (close s id x paid out) := by
  have present := (ok.2 id).mpr ⟨x,found,activeBefore⟩
  refine ⟨removeDense d present,by simp [remove,close,ok.1],?_⟩
  intro j
  rw [remaining d present,ok.2]
  by_cases same : j = id
  · subst j
    obtain ⟨pos,_,bound⟩ := CoverExecution.located found
    cases paid <;> simp [Live,lookup,close,pos,List.getElem?_set_self bound,active]
  have record : lookup (close s id x paid out) j = lookup s j := retained found rfl same
  simp [Live,record,same]

theorem claim (d : Dense b) (ok : Indexed b s)
    (ran : execute c k auth s actor now (.claim id push) = some t) :
    Dense (remove b id) ∧ Indexed (remove b id) t := by
  obtain ⟨x,found,_,status,_,_,_,_,_,rfl⟩ := CoverExecution.claim ran
  exact closed d ok found (by simp [active,status]) true _

theorem expire (d : Dense b) (ok : Indexed b s)
    (ran : execute c k auth s actor now (.expire id) = some t) :
    Dense (remove b id) ∧ Indexed (remove b id) t := by
  obtain ⟨x,found,ready,_,rfl⟩ := CoverExecution.expiry ran
  exact closed d ok found (by simp [active,ready.1]) false _

theorem observe {o : CoverExecution.Observation} (ok : Indexed b s)
    (ran : execute c k auth s actor now (.observe id o) = some t) : Indexed b t := by
  obtain ⟨x,found,allowed,rfl⟩ := CoverExecution.observation ran
  refine ⟨ok.1,fun j => ?_⟩
  rw [ok.2]
  by_cases same : j = id
  · subst j
    obtain ⟨pos,_,bound⟩ := CoverExecution.located found
    have live : Live s id := ⟨x,found,by simp [active,allowed.2.1]⟩
    refine iff_of_true live ⟨CoverExecution.Projection.record k now x o,
      by simp [lookup,pos,List.getElem?_set_self bound],?_⟩
    unfold CoverExecution.Projection.record
    split <;> simp [active,allowed.2.1]
  unfold Live
  rw [retained (t := { s with book := s.book.set (id-1) (CoverExecution.Projection.record k now x o) })
    found rfl same]

def update (b : Table) (s : State n) : Call n → Table
  | .buy _ => append b (nextId s)
  | .claim id _ | .expire id => remove b id
  | _ => b

theorem preserved (d : Dense b) (ok : Indexed b s)
    (ran : execute c k auth s actor now action = some t) :
    Dense (update b s action) ∧ Indexed (update b s action) t := by
  cases action with
  | buy => exact buy d ok ran
  | claim => exact claim d ok ran
  | expire => exact expire d ok ran
  | observe => exact ⟨d,observe ok ran⟩
  | fund =>
    obtain ⟨_,_,_,rfl⟩ := CoverExecution.funded ran
    exact ⟨d,ok⟩
  | withdraw =>
    obtain ⟨_,_,_,_,_,rfl⟩ := CoverExecution.withdrawal ran
    exact ⟨d,ok⟩

theorem cleared (d : Dense b) (ok : Indexed b s) (clean : Cleared b)
    (ran : execute c k auth s actor now action = some t) : Cleared (update b s action) := by
  cases action with
  | buy => exact appendCleared clean _
  | claim id push =>
    obtain ⟨x,found,_,status,_⟩ := CoverExecution.claim ran
    exact removeCleared d clean ((ok.2 id).mpr ⟨x,found,by simp [active,status]⟩)
  | expire id =>
    obtain ⟨x,found,ready,_⟩ := CoverExecution.expiry ran
    exact removeCleared d clean ((ok.2 id).mpr ⟨x,found,by simp [active,ready.1]⟩)
  | _ => exact clean

/-- From an empty index each successful registration, observation,
claim or expiry maintains both directions. A refused call retains the
same table. No bound on the length of the call sequence is required. -/
theorem history {l : Ledger.State n} (h : CoverExecution.History c (initial l) t) :
    ∃ b, Dense b ∧ Indexed b t ∧ Cleared b := by
  induction h with
  | start => exact ⟨empty,initialized l⟩
  | @next u _ controls grant who height call ih =>
    obtain ⟨b,d,ok,clean⟩ := ih
    unfold CoverExecution.Projection.applyCall
    cases ran : execute c controls grant u who height call with
    | none => exact ⟨b,d,ok,clean⟩
    | some v =>
      obtain ⟨dense,indexed⟩ := preserved d ok ran
      exact ⟨update b u call,dense,indexed,cleared d ok clean ran⟩

end SoraSwap.CodeCoverLive
