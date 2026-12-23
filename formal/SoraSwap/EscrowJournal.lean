/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EscrowExit
import SoraSwap.AssetReplay

/-!
Reconstruct committed transfers from stored offer terms, status and solver
fill fields at the successful call's ID. A failed call contributes nothing.
An ordered history is for one venue, with no other changes to the allocated
ledger. The host supplies the tags and interprets the contract's stored fields.
-/
namespace SoraSwap.EscrowJournal

open Escrow EscrowExecution EscrowExecution.Projection
open AssetAccess (Entry Reach approved origins origins_iff)

variable {n : Nat}

def leg (coin : Ledger.Asset) (src dst : Fin n) (q : Nat) : List (Ledger.Op n) :=
  if q = 0 then [] else [⟨coin,.transfer src dst q⟩]

def booked (c : Config n) (o : Offer n) : Option (Receipt n) → List (Ledger.Op n)
  | none => leg o.asset o.owner c.custody o.amount
  | some ⟨_,_,.accepted ..⟩ =>
    match o.kind with
    | .escrow taker _ => leg o.asset c.custody taker o.amount
    | _ => []
  | some ⟨_,_,.cancelled⟩ | some ⟨_,_,.refunded⟩ => leg o.asset c.custody o.owner o.amount
  | some ⟨solver,_,.filled q cost⟩ =>
    match o.kind with
    | .intent output .. =>
      leg output solver o.owner (if solver = o.owner then 0 else q) ++
      leg o.asset c.custody solver (o.amount - cost) ++
      leg o.asset c.custody c.fees cost
    | _ => []

/-- The intent router stores the solver, amount out and fee on fill.
    Other caller and timing observations may be absent from storage. -/
def fillFields : Option (Receipt n) → Option (Fin n × Nat × Nat)
  | some ⟨solver,_,.filled q cost⟩ => some (solver,q,cost)
  | _ => none

def fromStorage (c : Config n) (o : Offer n) :
    Nat → Option (Fin n × Nat × Nat) → List (Ledger.Op n)
  | 1, _ => leg o.asset o.owner c.custody o.amount
  | 2, none =>
    match o.kind with
    | .escrow taker _ => leg o.asset c.custody taker o.amount
    | _ => []
  | 2, some (solver,q,cost) =>
    match o.kind with
    | .intent output .. =>
      leg output solver o.owner (if solver = o.owner then 0 else q) ++
      leg o.asset c.custody solver (o.amount - cost) ++
      leg o.asset c.custody c.fees cost
    | _ => []
  | 3, _ | 4, _ => leg o.asset c.custody o.owner o.amount
  | _, _ => []

theorem storage (c : Config n) (o : Offer n) (receipt : Option (Receipt n)) :
    booked c o receipt = fromStorage c o (status receipt) (fillFields receipt) := by
  rcases receipt with _ | ⟨actor,slot,result⟩
  · rfl
  · cases result <;> rfl

theorem independent (c : Config n) (o : Offer n) (x y : Option (Receipt n))
    (tag : status x = status y) (fields : fillFields x = fillFields y) :
    booked c o x = booked c o y := by
  rw [storage,storage,tag,fields]

def record (c : Config n) (out : State n) (id : Nat) :=
  match out.book id with
  | none => []
  | some r => booked c r.terms r.result

variable {v : Venue} {c : Config n} {ctx : Context n} {s t : State n} {id : Nat}
  {k : Call n} {out : Result n} {o : Offer n} {l u w : L n}
  {auth : Ledger.Admit n} {r : Option (Receipt n)}

private theorem leg_run {coin : Ledger.Asset} {a b : Fin n} {q : Nat}
    (h : Move auth l coin a b q u) : Ledger.run auth l (leg coin a b q) = some u := by
  unfold Move at h
  split at h
  · rename_i zero
    simp [leg,zero,h,Ledger.run]
  · rename_i pos
    simp [leg,pos,Ledger.run,h.2]

private theorem append {xs ys : List (Ledger.Op n)}
    (left : Ledger.run auth l xs = some u) (right : Ledger.run auth u ys = some w) :
    Ledger.run auth l (xs ++ ys) = some w := by
  induction xs generalizing l with
  | nil => cases left; exact right
  | cons x xs ih =>
    obtain ⟨mid,step,tail⟩ := Option.bind_eq_some_iff.mp left
    simp [Ledger.run,step,ih tail]

/-- In particular a solver's delivery precedes its net payment and the
    final fee. The grant at each position sees the ledger after earlier legs. -/
theorem saved (step : Step c auth s id r t) :
    Ledger.run auth s.ledger (record c t id) = some t.ledger := by
  cases step with
  | fund _ _ _ _ _ paid =>
    simpa [record,write,booked] using leg_run paid
  | finish _ _ _ _ _ paid =>
    cases paid with
    | accept _ _ _ _ _ _ terms _ _ moved =>
      simpa [record,write,booked,terms] using leg_run moved
    | fill _ _ _ _ _ _ _ _ _ _ terms _ _ _ _ delivered net fee =>
      simpa [record,write,booked,terms] using
        append (append (leg_run delivered) (leg_run net)) (leg_run fee)
    | _ =>
      rename_i moved
      simpa [record,write,booked] using leg_run moved

def Positive (ops : List (Ledger.Op n)) :=
  ∀ op ∈ ops, ∃ a b q, op.action = .transfer a b q ∧ 0 < q

private theorem leg_positive (coin : Ledger.Asset) (a b : Fin n) (q : Nat) :
    Positive (leg coin a b q) := by
  unfold leg
  split
  · simp [Positive]
  · rename_i ne
    intro x mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨a,b,q,rfl,Nat.pos_of_ne_zero ne⟩

private theorem combine {xs ys : List (Ledger.Op n)} (a : Positive xs) (b : Positive ys) :
    Positive (xs ++ ys) := by
  intro x mem
  exact (List.mem_append.mp mem).elim (a x) (b x)

theorem positive (c : Config n) (s : State n) (id : Nat) : Positive (record c s id) := by
  unfold record
  split
  · simp [Positive]
  · unfold booked
    split
    · exact leg_positive _ _ _ _
    · split
      · exact leg_positive _ _ _ _
      · simp [Positive]
    · exact leg_positive _ _ _ _
    · exact leg_positive _ _ _ _
    · split
      · exact combine (combine (leg_positive _ _ _ _) (leg_positive _ _ _ _)) (leg_positive _ _ _ _)
      · simp [Positive]

def names := ["escrow.conditional_escrow.open_escrow", "escrow.conditional_escrow.accept_escrow",
  "escrow.conditional_escrow.native_by_call_settle", "escrow.conditional_escrow.cancel_escrow",
  "escrow.conditional_escrow.refund_expired", "intents.settlement_router.open_intent",
  "intents.settlement_router.cancel_intent", "intents.settlement_router.fill_intent"]

def name (v : Venue) : Call n → String
  | .openEscrow .. => "escrow.conditional_escrow.open_escrow"
  | .openIntent .. => "intents.settlement_router.open_intent"
  | .accept .. => "escrow.conditional_escrow.accept_escrow"
  | .trigger => "escrow.conditional_escrow.native_by_call_settle"
  | .refund => "escrow.conditional_escrow.refund_expired"
  | .cancel => if v = .escrow then "escrow.conditional_escrow.cancel_escrow"
               else "intents.settlement_router.cancel_intent"
  | .fill .. => "intents.settlement_router.fill_intent"

theorem member (v : Venue) (k : Call n) : name v k ∈ names := by
  cases k <;> cases v <;> simp only [name] <;> decide

/-- Each public operation is associated with the name at its own venue.
    Direct acceptance and a decoded trigger have distinct entrypoints. -/
inductive Route : Venue → Call n → String → Prop
  | openEscrow (taker asset amount expiry code) :
    Route .escrow (.openEscrow taker asset amount expiry code) "escrow.conditional_escrow.open_escrow"
  | accept (code) : Route .escrow (.accept code) "escrow.conditional_escrow.accept_escrow"
  | trigger : Route .escrow .trigger "escrow.conditional_escrow.native_by_call_settle"
  | refund : Route .escrow .refund "escrow.conditional_escrow.refund_expired"
  | cancelEscrow : Route .escrow .cancel "escrow.conditional_escrow.cancel_escrow"
  | openIntent (input output amount minimum bps deadline nonce) :
    Route .router (.openIntent input output amount minimum bps deadline nonce)
      "intents.settlement_router.open_intent"
  | fill (q) : Route .router (.fill q) "intents.settlement_router.fill_intent"
  | cancelIntent : Route .router .cancel "intents.settlement_router.cancel_intent"

theorem routed (ok : execute v c ctx s id k = some out) : Route v k (name v k) := by
  by_cases close : closing k
  · obtain ⟨row,_,venueEq,_,done⟩ := selected close ok
    obtain ⟨outcome,ledger,bound,settled,_⟩ := completion done
    generalize ctx.actor = actor at settled
    cases settled with
    | cancel =>
      cases k <;> first | contradiction | cases v <;> constructor
    | accept _ _ _ _ triggered _ kind _ _ _ =>
      rw [kind,venue] at venueEq
      subst v
      cases triggered <;> cases k <;> first | contradiction | constructor
    | refund _ _ _ _ _ kind _ _ =>
      rw [kind,venue] at venueEq
      subst v
      cases k <;> first | contradiction | constructor
    | fill _ _ _ _ _ _ _ _ _ _ kind _ _ _ _ _ _ _ =>
      rw [kind,venue] at venueEq
      subst v
      cases k <;> first | contradiction | constructor
  · have h := (admitted ok).2.2
    cases k with
    | openEscrow => cases v <;> first | constructor | simp [perform] at h
    | openIntent => cases v <;> first | constructor | simp [perform] at h
    | _ => exact False.elim (close trivial)

def Linked (bundle : List Entry) (pick : String → Entry) :=
  ∀ key ∈ names, pick key ∈ bundle ∧ (pick key).name = key ∧ Reach (pick key).plan .transfer

structure Attempt (n : Nat) where
  ctx : Context n
  id : Nat
  input : Call n
  tag : Option CanonicalRequest.Accepted

/-- This is the committed journal only. Failure carries an empty batch,
    even if the host admitted the first two legs of a fill. -/
def operations (v : Venue) (c : Config n) (s : State n) (a : Attempt n) :=
  match execute v c a.ctx s a.id a.input with
  | some result => record c result.state a.id
  | none => []

def invocation (pick : String → Entry) (v : Venue) (c : Config n) (s : State n)
    (a : Attempt n) : SignedHistory.Call n :=
  ⟨⟨pick (name v a.input),a.ctx.auth,operations v c s a⟩,a.tag⟩

theorem one (v : Venue) (c : Config n) (s : State n) (a : Attempt n) :
    let ops := operations v c s a
    Positive ops ∧ Ledger.run a.ctx.auth s.ledger ops =
      some (applyCall v c a.ctx s a.id a.input).ledger := by
  unfold operations applyCall
  cases ok : execute v c a.ctx s a.id a.input with
  | none => exact ⟨(fun _ h => by cases h),rfl⟩
  | some result => exact ⟨positive _ _ _, saved (refinement ok)⟩

structure Report (n : Nat) where
  state : State n
  calls : List (SignedHistory.Call n)

def process (pick : String → Entry) (v : Venue) (c : Config n) (s : State n) :
    List (Attempt n) → Report n
  | [] => ⟨s,[]⟩
  | a :: xs =>
    let later := process pick v c (applyCall v c a.ctx s a.id a.input) xs
    ⟨later.state,invocation pick v c s a :: later.calls⟩

def postings (calls : List (SignedHistory.Call n)) :=
  calls.flatMap fun x => x.inv.ops.map (SignedHistory.Row.mk x.tag x.inv.entry)

variable {bundle : List Entry} {pick : String → Entry}

def Routed (select : String → Entry) : Prop :=
  ∀ {n : Nat} {venue : Venue} {config : Config n} {state : State n}
    {a : Attempt n} {result : Result n},
    execute venue config a.ctx state a.id a.input = some result →
    Route venue a.input (invocation select venue config state a).inv.entry.name

theorem attributed (linked : Linked bundle pick) : Routed pick := by
  intro n venue config state a result ok
  change Route venue a.input (pick (name venue a.input)).name
  rw [(linked _ (member venue a.input)).2.1]
  exact routed ok

theorem trace (linked : Linked bundle pick) (v : Venue) (c : Config n) (s : State n)
    (xs : List (Attempt n)) :
    let y := process pick v c s xs
    AssetTrace.Mapped bundle (y.calls.map SignedHistory.Call.inv) ∧
      AssetTrace.execute s.ledger (y.calls.map SignedHistory.Call.inv) = y.state.ledger ∧
      SignedHistory.log s.ledger y.calls = postings y.calls ∧
      ∀ start, History v c start s → History v c start y.state := by
  induction xs generalizing s with
  | nil => exact ⟨(fun _ h => by cases h),rfl,rfl,fun _ h => h⟩
  | cons a xs ih =>
    let t := applyCall v c a.ctx s a.id a.input
    obtain ⟨mapped,ledger,logged,hist⟩ := ih t
    obtain ⟨pos,ran⟩ := one v c s a
    dsimp only [process,List.map_cons]
    refine ⟨?_,?_,?_,fun start prior => hist start (.next prior a.ctx a.id a.input)⟩
    · intro inv mem
      rcases List.mem_cons.mp mem with eq | later
      · subst inv
        obtain ⟨root,_,reaches⟩ := linked _ (member v a.input)
        refine ⟨root,?_⟩
        intro op hit
        obtain ⟨x,y,q,paid,_⟩ := pos op hit
        rw [paid]
        exact reaches
      · exact mapped inv later
    · simp only [List.map_cons,AssetTrace.execute,invocation,Ledger.commit,ran,Option.getD_some]
      exact ledger
    · simp only [SignedHistory.log,invocation,ran,postings,List.flatMap_cons]
      exact congrArg (_ ++ ·) logged

def Checked (bundle : List Entry) : Prop :=
  ∃ pick, Linked bundle pick ∧ Routed pick ∧ ∀ {n : Nat} (v : Venue) (c : Config n) (l : L n)
      (xs : List (Attempt n)),
    let y := process pick v c (initial l) xs
    History v c (initial l) y.state ∧
      AssetTrace.Mapped bundle (y.calls.map SignedHistory.Call.inv) ∧
      SignedHistory.log l y.calls = postings y.calls ∧
      AssetReplay.replay l ((postings y.calls).map SignedHistory.Row.drop) = some y.state.ledger ∧
      (∀ coin, AssetHistory.Reconciled coin l y.state.ledger
        ((postings y.calls).map SignedHistory.Row.drop)) ∧
      ∀ before row after, postings y.calls = before ++ row :: after →
        AssetTrace.Attributed bundle row.entry row.op ∧
          AssetReplay.AdmittedAt l y.calls before row after

theorem checked (policy : approved bundle = true)
    (roots : ∀ key ∈ names, key ∈ origins bundle .transfer) : Checked bundle := by
  let get := fun key (h : key ∈ names) => (origins_iff _).mp (roots key h)
  let pick := fun key => if h : key ∈ names then Classical.choose (get key h)
    else (⟨"",false,.anyone,.none⟩ : Entry)
  have linked : Linked bundle pick := by
    intro key mem
    simpa only [pick, dite_eq_left mem] using Classical.choose_spec (get key mem)
  refine ⟨pick,linked,attributed linked,?_⟩
  intro n v c l xs
  let y := process pick v c (initial l) xs
  obtain ⟨mapped,ledger,logged,hist⟩ := trace linked v c (initial l) xs
  obtain ⟨result,_,atRow⟩ := AssetReplay.checked policy l y.calls mapped
  have replay : AssetReplay.replay l ((postings y.calls).map SignedHistory.Row.drop) =
      some y.state.ledger := by
    rw [← logged,← ledger]
    exact result
  exact ⟨hist _ .start, mapped, logged, replay, (AssetReplay.reconciles replay).2,
    fun pre row post split => atRow pre row post (logged.trans split)⟩

end SoraSwap.EscrowJournal
