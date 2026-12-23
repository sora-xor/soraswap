/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FillEntry
import SoraSwap.FillCredit
import SoraSwap.SwapHistory

/-!
Compose the instruction slices at the private-call boundary. The plan
producer is modeled by SwapExecution and FillHeap.publish. Admission is
atomic for storage and ledger together. Bin coordinates are directed.
-/
namespace SoraSwap.FillRoute

open SwapExecution (Pool posted Report execute deposits withdrawals fees)
open SwapFees (Inventory Linked post pot)
open FillEntry (select)
open FillPayments (Parties proposal)

inductive Selector where
  | exact (input : Ledger.Asset)
  | direct (base : Bool)

structure Caller (n : Nat) where
  base : Ledger.Asset
  quote : Ledger.Asset
  actor : Fin n
  vault : Fin n

variable {n : Nat}

def Caller.parties (who : Caller n) : Parties n :=
  ⟨who.base, who.quote, who.actor, who.vault, who.actor⟩

def entry (who : Caller n) : Selector → Option FillEntry.Result
  | .exact a => FillEntry.run FillEntry.program 6971 (decide (a = who.base)) (decide (a = who.quote))
  | .direct b => FillEntry.run FillEntry.program (if b then 7060 else 7097) false false

def decode (choice : Option FillEntry.Result) : Option (Bool × Bool) := do
  let .called ⟨6758,[.data .actor,.data .actor,.data .suppliedAmount,.data .minimum,
      .lit f,.lit b]⟩ (.data .paid) ← choice | none
  if (f = 0 ∨ f = 9) ∧ (b = 0 ∨ b = 9) then return (decide (f = 9), decide (b = 9))
  none

theorem selected (who : Caller n) (b : Bool) :
    decode (entry who (.direct b)) = some (true,b) := by
  rw [entry,FillEntry.directional]
  cases b <;> rfl

theorem generic (who : Caller n) (a : Ledger.Asset) :
    decode (entry who (.exact a)) =
      if a = who.base then some (false,true) else
      if a = who.quote then some (false,false) else none := by
  rw [entry,FillEntry.generic]
  by_cases x : a = who.base
  · simp only [x,decide_true,Bool.true_or,ite_true]
    rfl
  · by_cases y : a = who.quote
    · rw [decide_eq_false x,decide_eq_true y,ite_eq_right x,ite_eq_left y]
      rfl
    · rw [decide_eq_false x,decide_eq_false y,ite_eq_right x,ite_eq_right y]
      rfl

/-- A pool snapshot must use coordinates for the selected direction.
    The handle in register 6 denotes the plan's live list. -/
def bind (p : Pool) (base : Nat) (choice : Option FillEntry.Result) :
    Option (Bool × FillReader.Reg) := do
  let (full,dir) ← decode choice
  if dir ≠ p.cfg.baseInput then none
  let .ready req (.data .fills) (.data .active) ← FillEntry.run FillEntry.program 6758 false false
    | none
  if req ≠ FillEntry.request then none
  return (full,fun i => if i = 6 then .raw base else .unused)

theorem binding (p : Pool) (base : Nat) {who : Caller n} {selector : Selector} {full : Bool}
    (h : decode (entry who selector) = some (full,p.cfg.baseInput)) :
    bind p base (entry who selector) = some (full,fun i => if i = 6 then .raw base else .unused) := by
  unfold bind
  rw [h,FillEntry.prologue]
  simp

structure Changes (n : Nat) where
  used : Nat
  paid : Nat
  reads : Int → Option (Int × SwapFees.Sides)
  ops : List (Ledger.Op n)

variable {p : Pool} {who : Caller n} {selector : Selector} {full : Bool}
         {amount low base used paid : Nat} {s : Inventory} {old : FillHeap.Heap}

/-- Project each bin separately. The same fill trace supplies every
    projection. Allocation is assumed. A failed plan, publication or
    payment yields no proposal. -/
def prepare (p : Pool) (who : Caller n) (selector : Selector) (amount low base : Nat)
    (s : Inventory) (old : FillHeap.Heap) : Option (Changes n) := do
  let (full,r) ← bind p base (entry who selector)
  let (used,paid) ← execute p amount low full
  let m ← FillHeap.publish base (FillHeap.init base old) (posted p amount)
  let (output,ops) ← proposal who.parties p.cfg.baseInput used paid
  return ⟨used,output,FillPosting.project m r p s,ops⟩

def result (p : Pool) (who : Caller n) (amount used paid : Nat) (s : Inventory) : Changes n :=
  let dir := p.cfg.baseInput
  ⟨used,paid,fun k => some (FillBuffer.cursor p.active (posted p amount),post p amount s k),
    IndexedSwap.transfers (who.parties.source dir) (who.parties.destination dir)
      who.actor who.vault who.actor used paid⟩

theorem unknown (a : Ledger.Asset) (other : a ≠ who.base) (other' : a ≠ who.quote) :
    prepare p who (.exact a) amount low base s old = none := by
  unfold prepare bind
  rw [generic,ite_eq_right other,ite_eq_right other']
  rfl

theorem rejected (sel : decode (entry who selector) = some (full,p.cfg.baseInput))
    (fail : execute p amount low full = none) :
    prepare p who selector amount low base s old = none := by
  unfold prepare
  rw [binding p base sel]
  simp [fail]

theorem proposed (sel : decode (entry who selector) = some (full,p.cfg.baseInput))
    (region : FillHeap.Allocated base) (valid : BinIndex.Valid p.ids p.active p.step)
    (plan : execute p amount low full = some (used,paid)) :
    prepare p who selector amount low base s old =
      if who.vault = who.actor then none else some (result p who amount used paid s) := by
  let r : FillReader.Reg := fun i => if i = 6 then .raw base else .unused
  obtain ⟨m,stored,applied⟩ := FillPosting.plan (r := r) p amount region rfl old s
  have report := SwapExecution.execution valid plan
  unfold prepare
  rw [binding p base sel]
  have payments := FillPayments.legs who.parties p.cfg.baseInput report.debit.1 report.output.1
  have eq := funext applied
  change FillPosting.project m (fun i => if i = 6 then .raw base else .unused) p s = _ at eq
  by_cases same : who.vault = who.actor
  · simp [Caller.parties,same] at payments
    simp [plan,stored,same,Caller.parties,payments]
  · simp [Caller.parties,same] at payments
    simp [plan,stored,eq,result,Caller.parties,same,payments]

/-- The host publishes the projections only together with an admitted
    ledger. On failure even the cursor and the LP pots stay unchanged. -/
structure Snapshot (n : Nat) where
  ledger : Ledger.State n
  views : Int → Option (Int × SwapFees.Sides)

def commit (auth : Ledger.Admit n) (before : Snapshot n) (draft : Option (Changes n)) :
    Snapshot n :=
  match draft with
  | none => before
  | some d =>
    match Ledger.run auth before.ledger d.ops with
    | none => before
    | some t => ⟨t,d.reads⟩

theorem rollback {auth : Ledger.Admit n} {before : Snapshot n} {draft : Option (Changes n)}
    (failed : ∀ d, draft = some d → Ledger.run auth before.ledger d.ops = none) :
    commit auth before draft = before := by
  cases draft with
  | none => rfl
  | some d => simp [commit,failed d rfl]

def opening (p : Pool) (s : Inventory) (ledger : Ledger.State n) : Snapshot n :=
  ⟨ledger,fun k => some (p.active,s k)⟩

/-- For every present bin the proposed inventory still satisfies the
    reserve and LP obligations. At every written bin the compiled fee
    program, instantiated with faithful storage, yields exactly that
    inventory after the two reserve writes. -/
theorem settled {auth : Ledger.Admit n} {before after : Ledger.State n}
    (sel : decode (entry who selector) = some (full,p.cfg.baseInput))
    (region : FillHeap.Allocated base) (valid : BinIndex.Valid p.ids p.active p.step)
    (linked : Linked p s) (different : who.base ≠ who.quote) (outside : who.vault ≠ who.actor)
    (plan : execute p amount low full = some (used,paid))
    (admitted : Ledger.run auth before (result p who amount used paid s).ops = some after) :
    let dir := p.cfg.baseInput
    let src := who.parties.source dir
    let dst := who.parties.destination dir
    let ws := posted p amount
    let last := FillBuffer.cursor p.active ws
    let next := post p amount s
    let final := commit auth (opening p s before) (prepare p who selector amount low base s old)
    final.ledger = after ∧
    (∀ k, final.views k = some (last,next k)) ∧
    BinIndex.Valid p.ids last p.step ∧
    Report p amount low used paid full ∧
    after.balance src who.actor + used = before.balance src who.actor ∧
    after.balance dst who.actor = before.balance dst who.actor + paid ∧
    after.balance src who.vault + pot dir s ws =
      before.balance src who.vault + deposits p amount + pot dir next ws ∧
    after.balance dst who.vault + withdrawals p amount = before.balance dst who.vault ∧
    pot (!dir) next ws = pot (!dir) s ws ∧
    (∀ a, after.supply a = before.supply a) ∧
    (∀ a, a ≠ src → a ≠ dst → after.balance a = before.balance a) ∧
    (∀ k ∈ p.ids, SwapFees.Matches p.cfg (SwapExecution.postBin p amount k) (next k)) ∧
    (∀ k, k ∉ ws.map SwapExecution.Write.key → next k = s k) ∧
    ∀ w ∈ ws, SwapFees.AtWrite dir s next w ∧
      ∀ present, FillCredit.faithful (s w.key dir) present →
        FillCredit.project w dir w.key (FillCredit.reserved w s) true present = some (next w.key) := by
  dsimp only
  have postedOK : FillBuffer.unpack
      (FillBuffer.build p amount low full (fun _ => none)) = some (used,paid,posted p amount) := by
    rw [FillBuffer.unpacked,plan]
    rfl
  have cursor := (FillBuffer.writes_exact valid postedOK).2.1
  have distinct : who.parties.source p.cfg.baseInput ≠ who.parties.destination p.cfg.baseInput := by
    cases p.cfg.baseInput <;> simp [Parties.source,Parties.destination,Caller.parties,different,
      Ne.symm different]
  obtain ⟨report,debit,_,out,payout,supply,frame⟩ :=
    SwapExecution.settlement valid plan distinct outside outside admitted
  obtain ⟨vault,_,pots,consistent,credits,_⟩ :=
    SwapFees.settlement linked valid plan distinct outside outside admitted
  rw [proposed sel region valid plan,ite_eq_right outside,commit,opening]
  dsimp only
  rw [admitted]
  refine ⟨rfl,fun _ => rfl,cursor,report,debit,payout,vault,out,pots,supply,frame,
    consistent,fun k absent => SwapFees.untouched absent _ _,fun w mem =>
      ⟨credits w mem,fun present faithful => ?_⟩⟩
  obtain ⟨_,proof,rfl,_⟩ := FillCredit.funded linked report w mem present faithful
  exact proof

open SwapHistory (Market Sound History swapped turn)
open BinCache (orient)

def caller (m : Market n) (actor : Fin n) : Caller n :=
  ⟨m.asset true,m.asset false,actor,m.vault⟩

theorem cursor (dir : Bool) (ws : List SwapExecution.Write) (k : Int) :
    orient dir (FillBuffer.cursor k ws) =
      (ws.map SwapExecution.Write.key).foldl (fun _ key => orient dir key) (orient dir k) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih => exact ih w.key

def observe (dir : Bool) (a : SwapHistory.State n) : Snapshot n :=
  ⟨a.ledger,fun k => some (orient dir a.cache.active,turn dir a.inventory k)⟩

theorem observed (a : SwapHistory.State n) (p : Pool) (amount : Nat) (after : Ledger.State n) :
    observe p.cfg.baseInput (swapped a p amount after) =
      ⟨after,fun k => some (FillBuffer.cursor p.active (posted p amount),
        post p amount (turn p.cfg.baseInput a.inventory) k)⟩ := by
  have flip (d : Bool) (i : Int) : orient d (orient d i) = i := by
    cases d <;> simp [orient]
  unfold observe swapped
  simp only [SwapHistory.updated,turn,BinCache.lastTraded,← cursor,flip]

theorem prepared {draft : Changes n} (valid : BinIndex.Valid p.ids p.active p.step)
    (region : FillHeap.Allocated base)
    (someDraft : prepare p who selector amount low base s old = some draft) :
    ∃ complete, decode (entry who selector) = some (complete,p.cfg.baseInput) ∧
      execute p amount low complete = some (draft.used,draft.paid) ∧
      who.vault ≠ who.actor ∧ draft = result p who amount draft.used draft.paid s := by
  cases sel : decode (entry who selector) with
  | none => simp [prepare,bind,sel] at someDraft
  | some pair =>
    obtain ⟨complete,dir⟩ := pair
    by_cases aligned : dir = p.cfg.baseInput
    · subst dir
      cases plan : execute p amount low complete with
      | none => rw [rejected sel plan] at someDraft; contradiction
      | some amounts =>
        obtain ⟨debit,out⟩ := amounts
        rw [proposed sel region valid plan] at someDraft
        split at someDraft
        · contradiction
        · rename_i different
          cases someDraft
          exact ⟨complete,rfl,plan,different,rfl⟩
    · simp [prepare,bind,sel,aligned] at someDraft

/-- Every accepted proposal extends the *same* two funded histories,
    including previous trades in either direction. The accepted argument
    and execution are recovered from the draft, not assumed. -/
theorem history {m : Market n} {start a : SwapHistory.State n} {actor : Fin n}
    {draft : Changes n} {after : Ledger.State n}
    (initial : Sound m start) (past : History m start a) (snap : SwapHistory.Snapshot m a p)
    (region : FillHeap.Allocated base)
    (ready : prepare p (caller m actor) selector amount low base
      (turn p.cfg.baseInput a.inventory) old = some draft)
    (grant : Ledger.run m.auth a.ledger draft.ops = some after) :
    let next := swapped a p amount after
    History m start next ∧
    commit m.auth (observe p.cfg.baseInput a) (some draft) = observe p.cfg.baseInput next ∧
    low ≤ draft.paid ∧ draft.used ≤ amount ∧ (∀ b, selector = .direct b → draft.used = amount) ∧
    ∀ k side, (next.inventory k side).positions = (start.inventory k side).positions := by
  dsimp only
  have sound := (SwapHistory.preserved initial past).1
  have valid := SwapHistory.links sound snap
  obtain ⟨complete,sel,plan,outside,exactDraft⟩ := prepared valid region ready
  have ops : draft.ops = SwapHistory.transfers m p actor actor draft.used draft.paid := by
    have equal := congrArg Changes.ops exactDraft
    rw [equal]
    cases h : p.cfg.baseInput <;>
      simp [result,SwapHistory.transfers,caller,Caller.parties,Parties.source,Parties.destination,h]
  have run := grant
  rw [ops] at run
  have more : History m start (swapped a p amount after) :=
    .swap past snap plan (Ne.symm outside) (Ne.symm outside) run
  have report := SwapExecution.execution valid plan
  refine ⟨more,?_,report.output.2,report.debit.2.1,?_,
    fun k side => ((SwapHistory.preserved initial more).2.1 k side).2⟩
  · rw [observed,commit]
    change (match Ledger.run m.auth a.ledger draft.ops with
      | none => observe p.cfg.baseInput a
      | some t => ⟨t,draft.reads⟩) = _
    rw [grant,congrArg Changes.reads exactDraft]
    rfl
  · intro b eq
    rw [eq,selected] at sel
    exact report.debit.2.2 (congrArg Prod.fst (Option.some.inj sel)).symm

end SoraSwap.FillRoute
