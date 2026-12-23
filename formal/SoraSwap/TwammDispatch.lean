/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammOnline

/-! Re-execute the TWAMM requests without trusting any stored replies.
Admission may inspect every preceding reply and the resulting transfer queue.
A refused call ends the tick immediately, including after earlier routes. -/
namespace SoraSwap.TwammDispatch

open TwammReplay (Call Reply Entry Host)
open TwammOnline
open TwammTick.Projection
open TwammPool (size)
open SwapHistory (State swapped)
open SwapExecution (execute)

variable {n : Nat}

/-- Unlike immediate settlement, a route updates the provisional bins
    while the principal ledger remains the invocation snapshot. -/
def step (h : Host n) (allow : Gate n) (a : State n) : Call → Option (State n × Reply)
  | .config => h.config.map fun ok => (a,.venue ok)
  | .quote d q low => do
    let pool ← h.read a d
    let (used,v) ← execute pool q low true
    guard (used = q)
    return (a,.amount v)
  | .route d q low => do
    guard (allow a (.route d q low))
    let pool ← h.read a d
    let (used,v) ← execute pool q low true
    guard (used = q)
    return (swapped a pool q a.ledger,.amount v)

abbrev Policy (n : Nat) := List Entry → List (Ledger.Op n) → Call → Bool
abbrev Result (n : Nat) := List Entry × Option (State n)

def admit (h : Host n) (rule : Policy n) (past : List Entry) (c : Call) : Bool :=
  rule past (past.flatMap (effects h)) c

def pass : Policy n := fun _ _ _ => true

/-- The only inputs from the plan are requests. Recompute all replies. -/
def dispatch (h : Host n) (allow : Gate n) (rule : Policy n) :
    List Entry → State n → List Call → Result n
  | _, a, [] => ([],some a)
  | past, a, c :: cs =>
    match if admit h rule past c then step h allow a c else none with
    | none => ([(c,none)],none)
    | some (mid,r) =>
      let e : Entry := (c,some r)
      let rest := dispatch h allow rule (past ++ [e]) mid cs
      (e :: rest.1,rest.2)

def expected : Attempt n → Result n
  | .ready p => (p.entries,some p.overlay)
  | .stopped es => (es,none)

variable {h : Host n} {allow : Gate n} {a a' : State n} {b : Book} {now previous : Nat}
  {side : Nat → Bool} {rule : Policy n} {past : List Entry} {cs : List Call}

def Exact (h : Host n) (allow : Gate n) (a : State n) (x : Attempt n) : Prop :=
  ∀ history, dispatch h allow pass history a ((expected x).1.map Prod.fst) = expected x

private theorem failed {c : Call} (no : step h allow a c = none) :
    Exact h allow a (.stopped [(c,none)]) := by
  intro past
  simp [dispatch,expected,admit,pass,no]

private theorem answered {c : Call} {r : Reply} {next : Attempt n}
    (ok : step h allow a c = some (a',r)) (tail : Exact h allow a' next) :
    ∀ past, dispatch h allow pass past a (c :: (expected next).1.map Prod.fst) =
      ((c,some r) :: (expected next).1,(expected next).2) := by
  intro past
  simp [dispatch,admit,pass,ok,tail _]

private theorem quoted {d : Bool} {q : Nat} :
    step h allow a (.quote d q 0) =
      (price h a d q).map (fun pair => (a,.amount pair.2)) := by
  cases rd : h.read a d with
  | none => simp [step,price,rd]
  | some pool =>
    cases result : execute pool q 0 true with
    | none => simp [step,price,rd,result]
    | some pair =>
      obtain ⟨used,paid⟩ := pair
      by_cases full : used = q <;> simp [step,price,rd,result,guard,full]
      rfl

private theorem routed {d : Bool} {q v low : Nat} {pool : SwapExecution.Pool}
    (priced : price h a d q = some (pool,v)) (bound : low ≤ v)
    (yes : allow a (.route d q low) = true) :
    step h allow a (.route d q low) =
      some (swapped a pool q a.ledger,.amount v) := by
  obtain ⟨read,zeroQuote⟩ : h.read a d = some pool ∧ execute pool q 0 true = some (q,v) := by
    cases rd : h.read a d with
    | none => simp [price,rd] at priced
    | some bin =>
      cases result : execute bin q 0 true with
      | none => simp [price,rd,result] at priced
      | some pair =>
        obtain ⟨used,paid⟩ := pair
        by_cases full : used = q
        · simp [price,rd,result,guard,full] at priced
          obtain ⟨rfl,rfl⟩ := priced
          exact ⟨rfl,by rwa [full] at result⟩
        · simp [price,rd,result,guard,full] at priced
          contradiction
  simp [step,guard,yes,read,(TwammPool.reprice zeroQuote).mpr bound]

private theorem projected {es ops rs ws} {x : Attempt n} :
    expected (prepend es ops rs ws x) =
      (es ++ (expected x).1,(expected x).2) := by cases x <;> rfl

private theorem body {q : Prices} {ks : List Pick} :
    Exact h allow a (walk h allow b now side a q ks) := by
  induction ks generalizing q a with
  | nil => intro history; rfl
  | cons k ks ih =>
    simp only [walk]
    split
    · intro history
      rw [projected]
      exact ih history
    · split
      · rename_i no
        apply failed
        rw [quote,quoted,no]
        rfl
      · rename_i pool v priced
        have view : step h allow a (quote b side k) = some (a,.amount v) := by
          rw [quote,quoted,priced]
          rfl
        split
        · intro history
          rw [projected]
          exact answered view ih history
        · rename_i enough
          split
          · rename_i yes
            have fill := routed (allow := allow) priced (Nat.le_of_not_lt enough) yes
            intro history
            simp only [projected,List.cons_append,List.nil_append,List.map_cons]
            rw [dispatch]
            simp only [admit,pass,ite_true,view]
            exact congrArg (fun res : Result n =>
              ((quote b side k,some (.amount v)) :: res.1,res.2)) (answered fill ih _)
          · rename_i no
            have refusal : step h allow a (route b side k) = none := by
              simp [route,step,guard] at no ⊢
              simp [no]
            exact answered view (failed refusal)

/-- This covers successful plans, failed calls and plans whose principal
    transfers will fail later. There are no settlement hypotheses. -/
theorem exact_dispatch :
    Exact h allow a (prepare h allow b now side a) := by
  unfold prepare
  simp only
  split
  · split
    · rename_i no
      apply failed
      simp [step,no]
    · rename_i flag yes
      intro past
      rw [projected]
      have ok : step h allow a .config = some (a,.venue flag) := by simp [step,yes]
      exact answered ok body past
  · exact body


/-- Earliest refusal by a history-dependent policy. -/
def firstDenial (h : Host n) (rule : Policy n) :
    List Entry → List Entry → Option (List Entry × Call)
  | _, [] => none
  | past, e :: es =>
    if admit h rule past e.1 then
      (firstDenial h rule (past ++ [e]) es).map fun later => (e :: later.1,later.2)
    else some ([],e.1)

def permitted (h : Host n) (rule : Policy n) (past es : List Entry) : Prop :=
  ∀ pre e post, es = pre ++ e :: post → admit h rule (past ++ pre) e.1 = true

theorem accepts {es : List Entry} :
    firstDenial h rule past es = none ↔ permitted h rule past es := by
  induction es generalizing past with
  | nil => simp [firstDenial,permitted]
  | cons e es ih =>
    rw [firstDenial]
    split
    · rename_i ok
      rw [Option.map_eq_none_iff,ih]
      constructor
      · intro tail pre c post eq
        cases pre with
        | nil =>
          simp only [List.nil_append,List.cons.injEq] at eq
          simpa [← eq.1] using ok
        | cons v vs =>
          simp only [List.cons_append,List.cons.injEq] at eq
          rw [← eq.1]
          simpa using tail vs c post eq.2
      · intro all pre c post eq
        simpa using all (e :: pre) c post (by simp [eq])
    · rename_i no
      exact iff_of_false (by simp) (fun all => no (by simpa using all [] e es rfl))

theorem refused {es prior : List Entry} {c : Call}
    (denied : firstDenial h rule past es = some (prior,c)) :
    (∃ r rest, es = prior ++ (c,r) :: rest) ∧
      permitted h rule past prior ∧ admit h rule (past ++ prior) c = false := by
  induction es generalizing past prior with
  | nil => contradiction
  | cons e es ih =>
    rw [firstDenial] at denied
    split at denied
    · rename_i ok
      cases d : firstDenial h rule (past ++ [e]) es with
      | none => simp [d] at denied
      | some x =>
        obtain ⟨pre,call⟩ := x
        simp [d] at denied
        obtain ⟨rfl,rfl⟩ := denied
        obtain ⟨⟨r,rest,eq⟩,yes,no⟩ := ih d
        refine ⟨⟨r,rest,by simp [eq]⟩,accepts.mp ?_,by simpa using no⟩
        simp [firstDenial,ok,accepts.mpr yes]
    · rename_i no
      simp at denied
      obtain ⟨rfl,rfl⟩ := denied
      exact ⟨⟨e.2,es,rfl⟩,accepts.mp rfl,by simp [no]⟩

def filterReplies (h : Host n) (rule : Policy n) (past : List Entry)
    (all : Result n) : Result n :=
  match firstDenial h rule past all.1 with
  | none => all
  | some (pre,c) => (pre ++ [(c,none)],none)

/-- Policy decisions may depend on previous replies and transfers.
    Decisions after the first refusal are immaterial. -/
theorem causal :
    dispatch h allow rule past a cs =
      filterReplies h rule past (dispatch h allow pass past a cs) := by
  induction cs generalizing a past with
  | nil => rfl
  | cons c cs ih =>
    simp only [dispatch,show admit h pass past c = true from rfl,ite_true]
    cases permittedHere : admit h rule past c
    · cases response : step h allow a c <;> simp [filterReplies,firstDenial,permittedHere]
    · cases response : step h allow a c with
      | none => simp [filterReplies,firstDenial,permittedHere]
      | some pair =>
        obtain ⟨mid,r⟩ := pair
        simp only [ite_true,ih,filterReplies,firstDenial,permittedHere]
        cases firstDenial h rule (past ++ [(c,some r)]) (dispatch h allow pass
          (past ++ [(c,some r)]) mid cs).1 <;> rfl

theorem replay :
    let x := expected (prepare h allow b now side a)
    dispatch h allow rule past a (x.1.map Prod.fst) = filterReplies h rule past x := by
  dsimp only
  rw [causal,exact_dispatch past]

/-- An authorization failure publishes neither the successful prefix
    nor its escrow transfers. Retain attempts only for the proof. -/
def tick (h : Host n) (allow : Gate n) (rule : Policy n) (b : Book)
    (now previous : Nat) (side : Nat → Bool) (a : State n) : TwammOnline.Result n :=
  let attempt := prepare h allow b now side a
  let cs := (expected attempt).1.map Prod.fst
  match dispatch h allow rule [] a cs with
  | (es,none) => ⟨.childFailure,es,before a b previous⟩
  | (es,some overlay) =>
    match attempt with
    | .stopped _ => ⟨.childFailure,es,before a b previous⟩
    | .ready p =>
      match Ledger.run h.market.auth a.ledger (es.flatMap (effects h)) with
      | none => ⟨.settlementFailure,es,before a b previous⟩
      | some l => ⟨.committed,es,after h b now previous {p with overlay} l⟩

theorem gate :
    tick h allow rule b now previous side a =
      match firstDenial h rule [] (expected (prepare h allow b now side a)).1 with
      | none => run h allow b now previous side a
      | some (pre,c) => ⟨.childFailure,pre ++ [(c,none)],before a b previous⟩ := by
  unfold tick
  dsimp only
  rw [replay]
  cases plan : prepare h allow b now side a with
  | stopped es =>
    simp only [filterReplies,expected,run,plan]
    cases firstDenial h rule [] es <;> rfl
  | ready p =>
    simp only [filterReplies,expected,run,plan,queue plan]
    cases firstDenial h rule [] p.entries <;> rfl

theorem rollback
    (failed : (tick h allow rule b now previous side a).status ≠ .committed) :
    (tick h allow rule b now previous side a).published = before a b previous := by
  rw [gate] at *
  split at failed <;> simp_all [TwammOnline.rollback]

theorem success
    (ok : (tick h allow rule b now previous side a).status = .committed) :
    let outcome := tick h allow rule b now previous side a
    outcome = run h allow b now previous side a ∧
      permitted h rule [] outcome.entries ∧
      ∃ p l, prepare h allow b now side a = .ready p ∧ p.entries = outcome.entries ∧
        Ledger.run h.market.auth a.ledger (outcome.entries.flatMap (effects h)) = some l ∧
        outcome.published = after h b now previous p l := by
  dsimp only
  rw [gate] at *
  split at ok
  · rename_i yes
    obtain ⟨p,l,plan,paid,done⟩ := settled ok
    rw [plan] at yes
    rw [done]
    refine ⟨rfl,accepts.mp yes,p,l,plan,rfl,?_,rfl⟩
    rwa [← queue plan]
  · contradiction

private theorem snapshot_step {c : Call} {r : Reply}
    (ok : step h allow a c = some (a',r)) : a'.ledger = a.ledger := by
  cases c with
  | config =>
    cases cfg : h.config <;> simp [step,cfg] at ok
    exact congrArg State.ledger ok.1.symm
  | quote d q low =>
    cases rd : h.read a d with
    | none => simp [step,rd] at ok
    | some pool =>
      cases cost : execute pool q low true with
      | none => simp [step,rd,cost] at ok
      | some pair =>
        obtain ⟨used,paid⟩ := pair
        by_cases full : used = q
        · simp [step,rd,cost,guard,full] at ok
          exact congrArg State.ledger ok.1.symm
        · simp [step,rd,cost,guard,full] at ok
          contradiction
  | route d q low =>
    by_cases approved : allow a (.route d q low) = true
    · cases rd : h.read a d with
      | none => simp [step,rd,approved,guard] at ok
      | some pool =>
        cases cost : execute pool q low true with
        | none => simp [step,rd,cost,approved,guard] at ok
        | some pair =>
          obtain ⟨used,paid⟩ := pair
          by_cases full : used = q
          · simp [step,rd,cost,guard,full,approved] at ok
            rw [← ok.1]
            rfl
          · simp [step,rd,cost,guard,full,approved] at ok
            contradiction
    · simp [step,approved,guard] at ok
      contradiction

/-- Even for arbitrary request streams, no child consumes a queued
    payment as an already credited principal balance. -/
theorem snapshot (ok : (dispatch h allow rule past a cs).2 = some a') :
    a'.ledger = a.ledger := by
  induction cs generalizing past a with
  | nil => exact congrArg State.ledger (Option.some.inj ok).symm
  | cons c cs ih =>
    rw [dispatch] at ok
    by_cases yes : admit h rule past c = true
    · rw [ite_eq_left yes] at ok
      cases response : step h allow a c with
      | none => simp [response] at ok
      | some pair =>
        obtain ⟨mid,r⟩ := pair
        rw [response] at ok
        exact (ih (a := mid) (past := past ++ [(c,some r)]) ok).trans (snapshot_step response)
    · rw [ite_eq_right yes] at ok
      contradiction

theorem overlay {p : Plan n} (ok : prepare h allow b now side a = .ready p) :
    p.overlay.ledger = a.ledger := by
  have generated := exact_dispatch (h := h) (allow := allow) (b := b) (now := now)
    (side := side) (a := a) []
  rw [ok] at generated
  exact snapshot (congrArg Prod.snd generated)


private theorem before_denial {pre : List Entry} {c : Call}
    (no : firstDenial h rule past (dispatch h allow pass past a cs).1 = some (pre,c)) :
    Answered pre := by
  induction cs generalizing a past pre with
  | nil => contradiction
  | cons call cs ih =>
    simp only [dispatch,show admit h pass past call = true from rfl,ite_true] at no
    cases response : step h allow a call with
    | none =>
      rw [response] at no
      simp only [firstDenial] at no
      split at no
      · contradiction
      · cases no
        simp [Answered]
    | some pair =>
      obtain ⟨mid,r⟩ := pair
      rw [response] at no
      simp only [firstDenial] at no
      split at no
      · obtain ⟨⟨prior,attempt⟩,later,eq⟩ := Option.map_eq_some_iff.mp no
        cases eq
        have ans := ih later
        intro x hx
        rcases List.mem_cons.mp hx with rfl | mem
        · rfl
        · exact ans x mem
      · cases no
        simp [Answered]

theorem responses (h : Host n) (allow : Gate n) (rule : Policy n)
    (b : Book) (now previous : Nat) (side : Nat → Bool) (a : State n) :
    let result := tick h allow rule b now previous side a
    match result.status with
    | .childFailure => Refused result.entries
    | .settlementFailure | .committed => Answered result.entries := by
  rw [gate]
  split
  · exact TwammOnline.responses h allow b now previous side a
  · rename_i pre c no
    rw [← exact_dispatch []] at no
    exact ⟨pre,c,before_denial no,rfl⟩

/-- Transfer the funded-market result to a policy that can inspect arbitrary
    preceding calls. On failure all published state is restored by rollback. -/
theorem conservation {rows : TwammCustody.Book h.venue} {origin : Ledger.State n}
    (sound : SwapHistory.Sound h.market a) (bound : TwammPool.Bound h.market h.venue)
    (s : TwammTick.Snapshot b)
    (prior : TwammCustody.History h.venue origin rows a.ledger)
    (layout : TwammReplay.Layout h b side (batch (opening h b now) now) rows)
    (faithful : ∀ p, prepare h allow b now side a = .ready p → Faithful h p.reads)
    (ok : (tick h allow rule b now previous side a).status = .committed) :
    let final := (tick h allow rule b now previous side a).published.pool
    ∃ result, SwapHistory.Sound h.market final ∧
      TwammCustody.History h.venue origin result final.ledger ∧
      ∀ d, let asset := h.market.asset d
           let first := SwapHistory.book h.market.keys a.inventory d
           let last := SwapHistory.book h.market.keys final.inventory d
           BinLedger.assets last + TwammCustody.owed asset result =
             BinLedger.assets first + TwammCustody.owed asset rows ∧
           h.market.initial.balance asset h.market.vault * BinFees.scale +
             BinLedger.obligations last ≤ final.ledger.balance asset h.market.vault * BinFees.scale ∧
           final.ledger.balance asset h.venue.custody =
             origin.balance asset h.venue.custody + TwammCustody.owed asset result ∧
           final.ledger.supply asset = a.ledger.supply asset ∧
           ∀ i, i ≠ h.venue.custody → i ≠ h.venue.vault →
             final.ledger.balance asset i = a.ledger.balance asset i := by
  obtain ⟨same,_,p,l,plan,entries,paid,_⟩ := success ok
  rw [← entries,← queue plan] at paid
  obtain ⟨result,_,rest⟩ := TwammOnline.conservation previous sound bound s prior layout
    plan (faithful p plan) paid
  rw [same]
  exact ⟨result,rest⟩

end SoraSwap.TwammDispatch
