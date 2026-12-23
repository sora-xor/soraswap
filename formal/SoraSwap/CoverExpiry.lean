/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CoverScan

/-!
An enabled, due lifecycle tick on one coherent cover snapshot. The native
loop reads each record and reverse index after earlier removals. We prove
these reads agree with the projection using entry-time eligibility and that
the selected records form a sequence of successful expiry calls. This uses
CoverExecution's arithmetic and storage assumptions, a dense live index,
and a fixed clock and controls within one atomic tick.
-/
namespace SoraSwap.CoverExpiry

open CoverExecution (Config Controls Ticket State History Sound)
open CoverExecution.Projection (lookup execute applyCall initial close expirable)
open CoverScan (Table Dense Valid Indexed Live eligible visit payoutOf)
open CoverScan.Projection (Result scan tick erase bump normal)

variable {n : Nat} {c : Config n} {k : Controls n} {s t z : State n}
  {x : Ticket n} {now id fuel i first : Nat} {b : Table} {ids : List Nat}

/-- Expiry has no ledger instructions, independently of the actor or
    ledger permissions. Here permission is denied for every transfer. -/
def expire (c : Config n) (k : Controls n) (now : Nat) (s : State n) (id : Nat) :=
  execute c k (fun _ _ => false) s c.vault now (.expire id)

private theorem skip (miss : eligible k now s id ≠ true) : visit c k now s id = s := by
  have fail : expire c k now s id = none := by
    cases ok : expire c k now s id with
    | none => rfl
    | some t =>
      obtain ⟨x,seen,timed,_⟩ := CoverExecution.expiry ok
      exact False.elim (miss (by simp [eligible,seen,timed]))
  exact CoverExecution.rollback fail

/-- A selected expiry really executes. A failed reserve check would leave
    the count unchanged, contradicting the proved one-record accounting. -/
private theorem succeeds (safe : Sound c s) (hit : eligible k now s id = true) :
    expire c k now s id = some (visit c k now s id) := by
  cases ok : expire c k now s id with
  | some t =>
    unfold expire at ok
    simp [visit,applyCall,ok]
  | none =>
    have count := (CoverScan.sequence safe k now [id] (by simp)).count
    have unchanged : visit c k now s id = s := CoverExecution.rollback ok
    simp [hit, unchanged] at count

private theorem untouched {other : Nat} (different : other ≠ id) :
    lookup (visit c k now s id) other = lookup s other := by
  cases ok : expire c k now s id with
  | none => rw [show visit c k now s id = s from CoverExecution.rollback ok]
  | some t =>
    obtain ⟨x,seen,_,_,eq⟩ := CoverExecution.expiry ok
    unfold expire at ok
    have same : visit c k now s id = t := by simp [visit,applyCall,ok]
    rw [same,eq]
    by_cases pos : 0 < other
    · have ne : id - 1 ≠ other - 1 := by have := (CoverExecution.located seen).1; omega
      simp [lookup,close,pos,List.getElem?_set_ne ne]
    · simp [lookup,pos]

private theorem indexed_step (safe : Sound c s) (dense : Dense b) (indexed : Indexed b s)
    (valid : Valid b.count i) (k : Controls n) (now : Nat) :
    let id := b.slot i
    let drop := eligible k now s id
    Indexed (if drop then erase b i else b) (visit c k now s id) := by
  dsimp only
  split
  · rename_i hit
    have effect := CoverScan.sequence safe k now [b.slot i] (by simp)
    simp only [List.filter_cons_of_pos hit, List.filter_nil, List.foldl_cons,
      List.foldl_nil] at effect
    refine ⟨?_,fun j => ?_⟩
    · have count := effect.count
      simp only [List.length_cons,List.length_nil] at count
      simp only [erase, indexed.1]
      omega
    · rw [dense.removed valid, indexed.2, effect.active, List.mem_singleton]
  · rename_i miss
    rw [skip miss]
    exact indexed

/-- Read the current ticket and check the reverse index used by close_policy.
    A skipped ticket makes no state change. -/
def read (c : Config n) (k : Controls n) (now : Nat) (s : State n)
    (b : Table) (i : Nat) : Option (Bool × State n) := do
  let id := b.slot i
  let x ← lookup s id
  if expirable k now x then
    let j := b.index id
    if 1 ≤ j ∧ j ≤ b.count ∧ b.slot j = id then
      let next ← expire c k now s id
      return (true,next)
    else none
  else return (false,s)

theorem read_ok (safe : Sound c s) (dense : Dense b) (indexed : Indexed b s)
    (valid : Valid b.count i) (k : Controls n) (now : Nat) :
    read c k now s b i = some (eligible k now s (b.slot i), visit c k now s (b.slot i)) := by
  have found := dense.forward i valid
  have live := (indexed.2 (b.slot i)).mp (by rw [found]; have := valid.1; omega)
  obtain ⟨x,seen,_⟩ := live
  by_cases timed : expirable k now x
  · have hit : eligible k now s (b.slot i) = true := by simp [eligible,seen,timed]
    simp [read,seen,timed,found,valid.1,valid.2,succeeds safe hit,hit]
  · have miss : eligible k now s (b.slot i) ≠ true := by simp [eligible,seen,timed]
    rw [skip miss]
    simp [read,seen,timed,eligible]

structure Outcome (n : Nat) where
  table : Table
  cursor : Nat
  visits : List Nat
  selected : List Nat
  state : State n

/-- Execute in scan order using live record reads, including when the
    current slot just received the old tail. The initial budget is fixed. -/
def run (c : Config n) (k : Controls n) (now first : Nat) :
    Nat → Table → Nat → State n → Option (Outcome n)
  | 0, b, i, s => some ⟨b,i,[],[],s⟩
  | fuel + 1, b, i, s => do
    let (drop,t) ← read c k now s b i
    let id := b.slot i
    let next := if drop then erase b (b.index id) else b
    let cursor := normal next.count (bump first i b.count drop)
    let tail ← run c k now first fuel next cursor t
    return {tail with
      visits := id :: tail.visits
      selected := if drop then id :: tail.selected else tail.selected}

def output (c : Config n) (k : Controls n) (now : Nat) (s : State n)
    (exp : Nat → Bool) (r : Result) : Outcome n :=
  ⟨r.table,r.cursor,r.visits,r.visits.filter exp,r.visits.foldl (visit c k now) s⟩

private theorem scan_agrees {exp : Nat → Bool}
    (safe : Sound c s) (dense : Dense b) (indexed : Indexed b s) (positive : 1 ≤ first)
    (active : 0 < fuel → Valid b.count i ∧ fuel ≤ CoverScan.room first i b.count)
    (agree : ∀ id ∈ (scan exp first fuel b i).visits, eligible k now s id = exp id) :
    run c k now first fuel b i s = some (output c k now s exp (scan exp first fuel b i)) := by
  induction fuel generalizing i b s with
  | zero => rfl
  | succ fuel ih =>
    obtain ⟨valid,enough⟩ := active (by omega)
    let id := b.slot i
    let drop := exp id
    let next := if drop then erase b i else b
    let cursor := normal next.count (bump first i b.count drop)
    let tail := scan exp first fuel next cursor
    let t := visit c k now s id
    have unfoldScan : scan exp first (fuel+1) b i =
        {tail with visits := id :: tail.visits} := rfl
    have once := (CoverScan.scanned (expire := exp) dense positive active).once
    rw [unfoldScan] at once agree
    have fresh : id ∉ tail.visits := (List.nodup_cons.mp once).1
    have same : eligible k now s id = drop := agree id List.mem_cons_self
    have later (j : Nat) (mem : j ∈ tail.visits) : eligible k now t j = exp j := by
      have ne : j ≠ id := fun eq => fresh (eq ▸ mem)
      have eq : lookup t j = lookup s j := untouched ne
      rw [← agree j (List.mem_cons_of_mem _ mem)]
      simp only [eligible, eq]
    have newSound : Sound c t := (CoverScan.sequence safe k now [id] (by simp)).sound
    have newDense : Dense next := by
      unfold next
      split
      · exact dense.after valid
      · exact dense
    have newIndex : Indexed next t := by
      unfold next
      rw [← same]
      exact indexed_step safe dense indexed valid k now
    have nextActive : 0 < fuel → Valid next.count cursor ∧
        fuel ≤ CoverScan.room first cursor next.count := by
      intro more
      have count : next.count = CoverScan.size b.count drop := by cases h : drop <;> simp [next,h,CoverScan.size,erase]
      have turn : cursor = CoverScan.nextPos first i b.count drop := by rw [show
        cursor = normal next.count (bump first i b.count drop) from rfl,count]; rfl
      obtain ⟨index,progress⟩ := CoverScan.progress drop positive valid (by omega)
      rw [count,turn]
      exact ⟨index, by omega⟩
    have result := ih newSound newDense newIndex nextActive later
    have seen : read c k now s b i = some (drop,t) := by
      rw [read_ok safe dense indexed valid]
      exact congrArg some (Prod.ext same rfl)
    rw [run, seen, unfoldScan]
    simp only [dense.forward _ valid]
    change (do
      let r ← run c k now first fuel next cursor t
      return {r with visits := id :: r.visits, selected := if drop then id :: r.selected else r.selected})
      = some (output c k now s exp {tail with visits := id :: tail.visits})
    rw [result]
    simp [output, List.filter_cons, drop, t, tail]

def lifecycle (c : Config n) (k : Controls n) (now limit cursor : Nat) (s : State n)
    (b : Table) :=
  let first := normal b.count cursor
  run c k now first (min 64 (min limit b.count)) b first s

/-- The static predicate gives the same final table and cursor, visit list,
    ordered successful expiry list and final book as live reads. No lookup
    or reserve check fails. -/
theorem agrees (safe : Sound c s) (dense : Dense b) (indexed : Indexed b s)
    (k : Controls n) (now limit cursor : Nat) :
    lifecycle c k now limit cursor s b =
      some (output c k now s (eligible k now s) (tick (eligible k now s) limit cursor b)) := by
  apply scan_agrees safe dense indexed
  · unfold normal; grind
  · intro active
    unfold Valid CoverScan.room normal
    grind
  · exact fun _ _ => rfl

/-- Only successful expiry calls are recorded. No failed calls, claims,
    observations, sales or external transfers occur in this sequence. -/
inductive Executed (c : Config n) (k : Controls n) (now : Nat) :
    State n → List Nat → State n → Prop where
  | done {s : State n} : Executed c k now s [] s
  | step {s t z : State n} {id : Nat} {rest : List Nat} (ok : expire c k now s id = some t)
      (later : Executed c k now t rest z) : Executed c k now s (id :: rest) z

theorem successful (safe : Sound c s) (k : Controls n) (now : Nat) (ids : List Nat)
    (once : ids.Nodup) :
    Executed c k now s (ids.filter (eligible k now s)) (ids.foldl (visit c k now) s) := by
  induction ids generalizing s with
  | nil => exact .done
  | cons id ids ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp once
    let t := visit c k now s id
    have aligned : ids.filter (eligible k now t) = ids.filter (eligible k now s) := by
      apply List.filter_congr
      intro j mem
      have ne : j ≠ id := fun e => fresh (e ▸ mem)
      have same : lookup t j = lookup s j := untouched ne
      simp only [eligible,same]
    have post : Sound c t := (CoverScan.sequence safe k now [id] (by simp)).sound
    have rest := ih post nd
    rw [aligned] at rest
    rw [List.foldl_cons, List.filter_cons]
    split
    · rename_i hit
      exact .step (succeeds safe hit) rest
    · rename_i miss
      have same : t = s := skip miss
      rw [same] at rest
      rw [skip miss]
      exact rest

theorem Executed.history (steps : Executed c k now s ids z) (prior : History c t s) :
    History c t z := by
  induction steps with
  | done => exact prior
  | @step s mid _ id _ ok _ ih =>
    have next := History.next prior k (fun _ _ => false) c.vault now (.expire id)
    apply ih
    unfold expire at ok
    simpa [applyCall,ok] using next

theorem Executed.fixed (steps : Executed c k now s ids z) :
    z.ledger = s.ledger ∧ z.settled = s.settled ∧ z.premiums = s.premiums ∧
    z.book.length = s.book.length := by
  induction steps with
  | done => exact ⟨rfl,rfl,rfl,rfl⟩
  | step ok _ ih =>
    obtain ⟨_,_,_,_,eq⟩ := CoverExecution.expiry ok
    simpa [eq,close] using ih

theorem Executed.other (steps : Executed c k now s ids z) (miss : id ∉ ids) :
    lookup z id = lookup s id := by
  induction steps with
  | done => rfl
  | @step s t _ j _ ok _ ih =>
    simp only [List.mem_cons, not_or] at miss
    obtain ⟨diff,rest⟩ := miss
    have same : visit c k now s j = t := by
      unfold expire at ok
      simp [visit,applyCall,ok]
    rw [ih rest, ← same]
    exact untouched diff

theorem Executed.expired (steps : Executed c k now s ids z) (once : ids.Nodup)
    (selected : id ∈ ids) :
    ∃ x, lookup s id = some x ∧ expirable k now x ∧
      lookup z id = some {x with status := 4} := by
  induction steps with
  | done => contradiction
  | @step s t _ j _ ok later ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp once
    rcases List.mem_cons.mp selected with hit | rest
    · subst j
      obtain ⟨x,seen,timed,_,eq⟩ := CoverExecution.expiry ok
      have loc := CoverExecution.located seen
      refine ⟨x,seen,timed,?_⟩
      rw [later.other fresh, eq]
      simp [close,lookup,loc.1,List.getElem?_set_self loc.2.2]
    · obtain ⟨x,seen,timed,ended⟩ := ih nd rest
      have diff : id ≠ j := fun e => fresh (e ▸ rest)
      have same : visit c k now s j = t := by
        unfold expire at ok
        simp [visit,applyCall,ok]
      rw [← same,untouched diff] at seen
      exact ⟨x,seen,timed,ended⟩

variable {limit cursor : Nat} {out : Outcome n}

structure Verified (c : Config n) (k : Controls n) (now limit cursor : Nat)
    (s : State n) (b : Table) (out : Outcome n) : Prop where
  entry : Sound c s
  initialDense : Dense b
  initialIndex : Indexed b s
  ordered : out.visits = (tick (eligible k now s) limit cursor b).visits
  once : out.visits.Nodup
  selected : out.selected = out.visits.filter (eligible k now s)
  dense : Dense out.table
  indexed : Indexed out.table out.state
  effect : CoverScan.Effect c s out.state out.selected
  executed : Executed c k now s out.selected out.state

/-- Each successful sequence extends the original backed history. The
    returned table, cursor and records are the live loop's actual output. -/
theorem verified {l : Ledger.State n} (backed : Ledger.Backed l)
    (prior : History c (initial l) s) (dense : Dense b) (indexed : Indexed b s)
    (k : Controls n) (now limit cursor : Nat) :
    ∃ out, lifecycle c k now limit cursor s b = some out ∧
      Verified c k now limit cursor s b out ∧ History c (initial l) out.state := by
  have safe := (CoverExecution.accounting (CoverExecution.initialized c backed) prior).sound
  have ok := CoverScan.tick_ok (expire := eligible k now s) dense limit cursor
  obtain ⟨effect,post⟩ := CoverScan.tick_accounting safe dense indexed k now limit cursor
  have steps := successful safe k now _ ok.once
  exact ⟨_,agrees safe dense indexed k now limit cursor,
    ⟨safe,dense,indexed,rfl,ok.once,rfl,ok.dense,post,effect,steps⟩,steps.history prior⟩

theorem Verified.accounts (v : Verified c k now limit cursor s b out) :
    out.state.ledger = s.ledger ∧ out.state.settled = s.settled ∧
    out.state.premiums = s.premiums ∧ out.state.book.length = s.book.length ∧
    out.state.reserved + (out.selected.map (payoutOf s)).sum = s.reserved ∧
    out.state.live + out.selected.length = s.live ∧
    out.state.reserved ≤ CoverExecution.Projection.cash c out.state :=
  ⟨v.executed.fixed.1, v.executed.fixed.2.1, v.executed.fixed.2.2.1,
    v.executed.fixed.2.2.2, v.effect.reserve, v.effect.count, v.effect.sound.custody⟩

theorem Verified.selected_iff (v : Verified c k now limit cursor s b out)
    (found : lookup s id = some x) :
    id ∈ out.selected ↔ id ∈ out.visits ∧ expirable k now x := by
  rw [v.selected,List.mem_filter]
  simp [eligible,found]

theorem Verified.record (v : Verified c k now limit cursor s b out)
    (found : lookup s id = some x) :
    lookup out.state id = some (if id ∈ out.visits ∧ expirable k now x
      then {x with status := 4} else x) := by
  split
  · rename_i eligibleNow
    have once := v.once
    have distinct : out.selected.Nodup := by rw [v.selected]; exact once.filter _
    obtain ⟨actual,seen,_,ended⟩ := v.executed.expired distinct
      ((v.selected_iff found).mpr eligibleNow)
    rw [found] at seen
    cases seen
    exact ended
  · rename_i miss
    rw [v.executed.other (mt (v.selected_iff found).mp miss), found]

/-- Claimable policies keep their entire record, including owner, payout
    and readiness slot, even if the scan visited them. -/
theorem Verified.claimable (v : Verified c k now limit cursor s b out)
    (found : lookup s id = some x) (ready : x.status = 2) :
    lookup out.state id = some x := by
  simpa [expirable,ready] using v.record found

/-- With a full budget, every expirable ticket in the initial book is
    selected, regardless of cursor wrap or earlier tail replacements. -/
theorem Verified.all (v : Verified c k now limit cursor s b out)
    (full : b.count ≤ limit) (found : lookup s id = some x) :
    id ∈ out.selected ↔ expirable k now x := by
  rw [v.selected_iff found]
  refine ⟨And.right, fun timed => ⟨?_,timed⟩⟩
  have bound : b.count ≤ 64 := v.initialIndex.1 ▸ v.entry.limit
  have live := (v.initialIndex.2 id).mpr ⟨x,found,by simp [CoverExecution.active,timed.1]⟩
  rw [v.ordered]
  exact CoverScan.full_pass v.initialDense limit cursor id bound full live

/-- An expired ID remains terminal throughout every later modeled history.
    Neither direct owner claims nor third-party pushes can pay this ID. -/
theorem Verified.terminal (v : Verified c k now limit cursor s b out)
    (selected : id ∈ out.selected) (later : History c out.state z)
    (controls : Controls n) (policy : Ledger.Admit n) (actor : Fin n) (slot : Nat) :
    (∃ x, lookup s id = some x ∧ expirable k now x ∧ lookup z id = some {x with status := 4}) ∧
    (∀ push, execute c controls policy z actor slot (.claim id push) = none) ∧
    execute c controls policy z actor slot (.expire id) = none := by
  have once : out.selected.Nodup := by rw [v.selected]; exact v.once.filter _
  obtain ⟨x,seen,timed,ended⟩ := v.executed.expired once selected
  have gone := (CoverExecution.accounting v.effect.sound later).stable id _ ended (show 3 ≤ 4 by decide)
  exact ⟨⟨x,seen,timed,gone⟩, fun _ => by simp [execute,gone], by simp [execute,gone,expirable]⟩

/-- An immediate successful claim after the tick was already possible
    beforehand, with the same caller, clock, controls, admission policy
    and output ledger. Expiry cannot create a new payout opportunity. -/
theorem Verified.no_new_claim {controls : Controls n} {policy : Ledger.Admit n}
    {actor : Fin n} {slot : Nat} {push : Bool} (v : Verified c k now limit cursor s b out)
    (paid : execute c controls policy out.state actor slot (.claim id push) = some z) :
    id ∉ out.selected ∧ ∃ t, execute c controls policy s actor slot (.claim id push) = some t ∧
      t.ledger = z.ledger := by
  have missed : id ∉ out.selected := by
    intro hit
    have fail := (v.terminal hit .start controls policy actor slot).2.1 push
    rw [paid] at fail
    contradiction
  obtain ⟨x,seen,allowed,ready,fresh,pos,enough,l,payment,eq⟩ := CoverExecution.claim paid
  rw [v.executed.other missed] at seen
  have ledger := v.executed.fixed.1
  simp only [CoverExecution.Projection.move,ledger] at payment
  simp only [CoverExecution.Projection.authorized,CoverExecution.Projection.cash,ledger] at allowed
  have grant : CoverExecution.Projection.authorized c s actor slot x push := allowed
  have transfer : CoverExecution.Projection.move c policy s c.vault x.owner x.terms.payout = some l :=
    payment
  have funded : x.terms.payout ≤ s.reserved := by have := v.effect.reserve; omega
  refine ⟨missed,close s id x true l,?_,by rw [eq]; rfl⟩
  simp [execute,seen,grant,ready,fresh,pos,funded,transfer]

open CoverExecution.Projection (accepted continuing mature advance)

/-- At the exact expiry boundary a new breach inside the term or a late
    continuation may still arrive. For a selected policy, every report
    admissible at or after this tick is too late for either transition,
    assuming its permitted delay does not grow. This tests the old active
    record, before the terminal status would reject such a report. -/
theorem Verified.window_closed {controls : Controls n} {actor : Fin n}
    {slot : Nat} {o : CoverExecution.Observation} (v : Verified c k now limit cursor s b out)
    (selected : id ∈ out.selected) (found : lookup s id = some x)
    (height : now ≤ slot) (delay : controls.stale ≤ k.stale)
    (report : accepted controls actor slot x o) :
    x.opened + x.terms.term < o.slot ∧ ¬continuing controls x o ∧ ¬mature controls x o ∧
    expirable k now (CoverExecution.Projection.record controls slot x o) := by
  obtain ⟨active,ended,stopped⟩ := ((v.selected_iff found).mp selected).2
  have age := report.2.2.2.2.2.2.1
  have late : x.opened + x.terms.term < o.slot := by omega
  have cannot : ¬continuing controls x o := by unfold continuing; omega
  have notMature : ¬mature controls x o := fun h => cannot h.2.1
  have reset : (advance controls x o).count = 0 := by
    unfold advance
    split
    · simp [Nat.not_le_of_lt late]
    · rfl
  refine ⟨late,cannot,notMature,?_⟩
  rw [CoverExecution.Projection.record, ite_eq_right notMature]
  exact ⟨active,ended,Or.inl reset⟩

end SoraSwap.CoverExpiry
