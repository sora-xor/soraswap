/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverCommit

/-!
Per-frame disclosure on all cover payment paths. Explicit publications,
storage queries and service arguments are host-visible. A helper's
transcript is separate from its caller. The caller's continuation
describes the case where that helper returns. A staged payment may
still be rejected and never appear on the ledger.
-/
namespace SoraSwap.CodeCoverDisclosure
open CodeCoverMachine (Cell Path Event End Result inputs interpret)
open CodeCoverSpec (global atKey key keyAt spec)
open CodeCoverQuestions (Subject Answers)
open CodeCoverSelect (select)
open CodeCoverGuards (inspect actual)
open CodePolicy (Loaded)
open CodeCoverInputs (Definition Accurate)
open CodeCoverRuntime (Receipt Value)
open CoverExecution (Config Controls State Ticket Call)
open CoverExecution.Projection (lookup nextId execute)
open CoverScan (Table Dense Indexed)

def published (r : Result) : List Cell := r.log.filterMap fun e => match e with
  | .publish v => some v
  | _ => none

def queried (r : Result) : List Cell := r.log.filterMap fun e => match e with
  | .lookup k => some k
  | _ => none

def services (r : Result) : List Event := r.log.filter fun e => match e with
  | .cash .. | .definition _ | .explicit _ | .payment .. => true
  | _ => false

def abort (code : Nat) := End.aborted 2 code

def result : Path → End
  | .ownerCheck false => abort 1
  | .existsCheck false => abort 19
  | .move true => abort 42
  | .fund false | .withdraw .zero | .pay .zero => abort 6
  | .close .reserve => abort 37
  | .close .zero | .close .high | .close .corrupt => abort 34
  | .route .owner => abort 20
  | .route .status | .push .status | .pay .status => abort 22
  | .route .cash | .withdraw .cash => abort 33
  | .push .delay => abort 45
  | .pay .paid => abort 23
  | .opening .withdrawal => abort 3
  | .opening .safeMode | .opening .backlog => abort 4
  | .opening .unconfigured => abort 39
  | .opening .stale => abort 12
  | .opening .negative | .opening .reversed => abort 5
  | .opening .width => abort 43
  | .opening .payout | .opening .missing | .pricing _ .precision => abort 6
  | .pricing _ .notional => abort 7
  | .pricing _ .short | .pricing _ .long => abort 9
  | .pricing _ .duration | .pricing _ .late => abort 38
  | .pricing _ .few | .pricing _ .many => abort 10
  | .pricing _ .premium => abort 8
  | .pricing _ .limit => abort 25
  | .pricing _ .uncovered | .pricing _ .insufficient => abort 33
  | .balance => .returned [.cash (global 27) (global 46)]
  | .pay .send => .returned [atKey 14]
  | .route .pay => .returned [.out 6925]
  | .push .pay => .returned [.out 4385]
  | .pricing _ .sold => .returned [global 58]
  | _ => .returned [.raw 0]

def explicitInputs : Path → List Cell
  | .ownerCheck _ => [global 0,.authority]
  | .route _ => [atKey 5,.authority]
  | .move true => [.src,.dst]
  | .move false => [.src,.dst,.src,.dst,global 46,.qty,.raw 0]
  | .balance => [global 27,global 46]
  | .opening .width | .opening .payout => [global 36]
  | .opening .missing => [global 36,global 46]
  | .pricing _ stop =>
    [global 36,global 46] ++
      if stop.ctorIdx ≥ CodeCoverMachine.Pricing.premium.ctorIdx then [.premium,.payout,global 30] else []
  | _ => []

def publications (p : Path) := explicitInputs p ++ match result p with
  | .aborted table _ => [Cell.lit table]
  | .returned _ => []

def serviceRequests : Path → List Event
  | .opening .missing => [.definition (global 46)]
  | .pricing .. => [.definition (global 46),.explicit (global 46)]
  | .balance => [.cash (global 27) (global 46)]
  | .move false => [.payment 2055 0x2c [.src,.dst,global 46,.qty,.raw 0]]
  | _ => []

def openingKeys : List (List Nat) :=
  [[12],[11],[10,9],[37],[28],[],[],[36],[35],[46]]

def priceKeys : List (List Nat) :=
  [[],[],[31],[32],[33],[],[34],[],[30],[18],[16],[16],[58,27,52,18]]

def keys : Path → List Cell
  | .ownerCheck _ => [.lit 0]
  | .existsCheck _ => [key 5]
  | .balance => [.lit 27,.lit 46]
  | .move false => [.lit 46]
  | .fund true => [.lit 27]
  | .withdraw .cash => [.lit 16]
  | .withdraw .send => [.lit 16,.lit 27]
  | .route .owner => [key 5,.lit 0]
  | .route .status => [key 5,.lit 0,key 22]
  | .route _ => [key 5,.lit 0,key 22,key 14]
  | .push .status => [key 22]
  | .push _ => [key 22,key 72]
  | .pay .status => [key 22]
  | .pay .paid => [key 22,key 70]
  | .pay .zero => [key 22,key 70,key 14]
  | .pay .send => [key 22,key 70,key 14,.lit 27,key 5,.lit 53]
  | .close .reserve => [key 14,.lit 16]
  | .close .zero | .close .high => [key 14,.lit 16,key 17,.lit 18]
  | .close stop => [key 14,.lit 16,key 17,.lit 18,keyAt 20 (atKey 17)] ++
      if stop = .swap then [keyAt 20 (global 18)] else []
  | .opening stop => ((openingKeys.take (stop.ctorIdx+1)).flatten).map Cell.lit
  | .pricing _ stop => (openingKeys.flatten ++ (priceKeys.take (stop.ctorIdx+1)).flatten).map Cell.lit
  | _ => []

/-- Track the provenance of the operands of all events, including
comparisons, tentative writes, and typed arguments to nested calls.
Only a preceding lookup, call or service may introduce its reply. -/
def source (available : List Cell) : Cell → Bool
  | .raw _ | .lit _ => true
  | .key _ value | .encoded _ value | .unary _ value => source available value
  | .binary _ a b => source available a && source available b
  | .div _ a b c d =>
    source available a && source available b && source available c && source available d
  | v => available.contains v

def origin (available : List Cell) (finish : End) : List Event → Bool
  | [] => match finish with
    | .returned xs => xs.all (source available)
    | .aborted .. => true
  | e :: events =>
    let (args,out) : List Cell × List Cell := match e with
      | .lookup k => ([k],[.field k])
      | .publish v => ([v],[])
      | .definition coin => ([coin],[])
      | .explicit coin => ([coin],[.scale coin])
      | .cash a b => ([a,b],[.cash a b])
      | .call pc _ args => (args,[.out pc])
      | .payment _ _ args => (args,[])
      | .test _ _ a b | .write a b => ([a,b],[])
    args.all (source available) && origin (out ++ available) finish events

def initial (p : Path) : List Cell := inputs p.frame ++ match p.frame with
  | .ownerCheck | .root .route | .root .fund => [.authority]
  | .root .register => [.authority,.height]
  | .root .push => [.height]
  | _ => []

def Describes (p : Path) (r : Result) : Prop :=
  r.final = result p ∧ published r = publications p ∧ queried r = keys p ∧
    services r = serviceRequests p ∧ origin (initial p) r.final r.log = true

instance (p : Path) (r : Result) : Decidable (Describes p r) := by
  unfold Describes
  infer_instance

set_option maxRecDepth 65536 in
set_option maxHeartbeats 30000000 in
theorem classified (p : Path) : Describes p (spec p) := by
  cases p <;> repeat' first | decide +kernel | (rename_i y; cases y)

variable {n : Nat} {image : Loaded}

theorem transcript (h : CodeCoverImage.Checked image) (p : Path) :
    ∃ r, interpret image.file p = some r ∧ Describes p r :=
  ⟨_,CodeCoverTrace.image h p,classified p⟩

theorem inspected (h : CodeCoverImage.Checked image) (m : Subject) {f : Answers}
    (fixed : f .fixed = true) :
    ∃ r, inspect image.file m f = some r ∧ Describes (select m f) r :=
  ⟨_,actual h m fixed,classified _⟩

def accounts (c : Config n) (actor : Fin n) (policy : Option (Ticket n)) : Cell → Option (Fin n)
  | .authority => some actor
  | .field (.lit 0) => some c.owner
  | .field (.key 5 (.encoded 4 .id)) => policy.map Ticket.owner
  | _ => none

def comparison (file : CodeImage.File) (m : Subject) (f : Answers)
    (c : Config n) (actor : Fin n) (policy : Option (Ticket n)) :=
  (inspect file m f).map fun r => ((published r).filterMap (accounts c actor policy),r.final)

theorem admin (h : CodeCoverImage.Checked image) (c : Config n) (actor : Fin n) :
    comparison image.file .ownerCheck (CodeCoverInputs.owner c actor) c actor none =
      some ([c.owner,actor],if actor = c.owner then .returned [.raw 0] else abort 1) := by
  rw [comparison,actual h _ rfl]
  by_cases same : actor = c.owner <;>
    simp only [select,CodeCoverQuestions.tree,CodeCoverQuestions.choose,
      CodeCoverInputs.owner,same,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false] <;> rfl

/-- Expand the initial existence check before recording the comparison.
The returned .out token still depends on the pay helper succeeding. -/
def routed (file : CodeImage.File) (c : Config n) (s : State n) (actor : Fin n) (now id : Nat) :
    Option (List (Fin n) × End) := do
  let gate ← inspect file .existsCheck (CodeCoverInputs.present s id)
  match gate.final with
  | .aborted t code => return ([],.aborted t code)
  | .returned _ =>
    let x ← lookup s id
    comparison file .route (CodeCoverInputs.claim c s actor now x) c actor (some x)

def routeResult (c : Config n) (s : State n) (actor : Fin n) (x : Ticket n) : End :=
  if actor = x.owner then
    if x.status = 2 then
      if CoverExecution.Projection.cash c s ≥ x.terms.payout then .returned [.out 6925]
      else abort 33
    else abort 22
  else abort 20

theorem owner (h : CodeCoverImage.Checked image) (c : Config n) (s : State n)
    (actor : Fin n) (now id : Nat) :
    routed image.file c s actor now id = some (match lookup s id with
      | none => ([],abort 19)
      | some x => ([x.owner,actor],routeResult c s actor x)) := by
  rw [routed,actual h _ rfl]
  cases found : lookup s id with
  | none =>
    simp only [select,CodeCoverQuestions.tree,CodeCoverQuestions.choose,CodeCoverInputs.present,found]
    rfl
  | some x =>
    have check : select .existsCheck (CodeCoverInputs.present s id) = .existsCheck true := by
      simp only [select,CodeCoverQuestions.tree,CodeCoverQuestions.choose,CodeCoverInputs.present,found]
      rfl
    rw [check]
    change comparison image.file .route (CodeCoverInputs.claim c s actor now x) c actor (some x) = _
    rw [comparison,actual h _ rfl]
    by_cases same : actor = x.owner <;> by_cases valid : x.status = 2 <;>
        by_cases enough : CoverExecution.Projection.cash c s ≥ x.terms.payout <;>
      simp only [select,CodeCoverQuestions.tree,CodeCoverQuestions.route,CodeCoverQuestions.chain,
        CodeCoverQuestions.choose,CodeCoverInputs.claim,CodeCoverInputs.payout,routeResult,
        same,valid,enough,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false] <;> rfl

theorem distinguish (h : CodeCoverImage.Checked image) (c : Config n) {s t : State n}
    {id : Nat} {x y : Ticket n} (left : lookup s id = some x) (right : lookup t id = some y)
    (different : x.owner ≠ y.owner) (actor : Fin n) (now : Nat) :
    routed image.file c s actor now id ≠ routed image.file c t actor now id := by
  rw [owner h,owner h,left,right]
  simp [different]

inductive Word (n : Nat) where
  | account (id : Fin n)
  | asset (a : Ledger.Asset)
  | quantity (q : Nat)
  | scope (i : Nat)
  | errorTable
  deriving DecidableEq, Repr

def word (c : Config n) (src dst : Fin n) (amount : Nat) : Cell → Option (Word n)
  | .src => some (.account src)
  | .dst => some (.account dst)
  | .field (.lit 46) => some (.asset c.asset)
  | .qty => some (.quantity amount)
  | .raw 0 => some (.scope 0)
  | .lit 2 => some .errorTable
  | _ => none

def candidate (file : CodeImage.File) (c : Config n) (src dst : Fin n) (amount : Nat) := do
  let r ← inspect file .move (CodeCoverInputs.self src dst)
  (published r).mapM (word c src dst amount)

theorem move (h : CodeCoverImage.Checked image) (c : Config n) (src dst : Fin n) (amount : Nat) :
    candidate image.file c src dst amount = some (
      [.account src,.account dst] ++
        if dst = src then [.errorTable]
        else [.account src,.account dst,.asset c.asset,.quantity amount,.scope 0]) := by
  rw [candidate,actual h _ rfl]
  by_cases same : dst = src <;>
    simp only [select,CodeCoverQuestions.tree,CodeCoverQuestions.choose,CodeCoverInputs.self,
      same,decide_true,decide_false,ite_true,Bool.false_eq_true,ite_false] <;> rfl

/-- The complete caller-visible value on a committed payment. Rejected
calls have no committed value. Their individual frames may reveal the
specific failure codes in result above. -/
def publicValue (s : State n) : Call n → Option Value
  | .fund _ | .withdraw .. => some .unit
  | .buy _ => some (.integer (nextId s))
  | .claim id _ => (lookup s id).map fun x => .quantity x.terms.payout
  | .observe .. | .expire .. => none

variable {g : Definition} {c : Config n} {k : Controls n} {auth : Ledger.Admit n}
  {s : State n} {b : Table} {actor : Fin n} {now : Nat} {call : Call n} {r : Receipt n}

theorem committed (h : CodeCoverImage.Checked image) (acc : Accurate g c) (d : Dense b)
    (index : Indexed b s) (k : Controls n) (auth : Ledger.Admit n) (actor : Fin n)
    (now : Nat) (call : Call n) :
    (CodeCoverRuntime.run image.file g c k auth s b actor now call).map Receipt.value =
      (execute c k auth s actor now call).bind fun _ => publicValue s call := by
  rw [CodeCoverCommit.exactCall h acc d index,CodeCoverCommit.expected]
  cases call with
  | fund q => cases execute c k auth s actor now (.fund q) <;> rfl
  | withdraw dst q => cases execute c k auth s actor now (.withdraw dst q) <;> rfl
  | buy terms => cases execute c k auth s actor now (.buy terms) <;> rfl
  | claim id push =>
    simp only [CoverPosted.transfer,publicValue]
    cases lookup s id <;> cases execute c k auth s actor now (.claim id push) <;> rfl
  | observe id o => cases execute c k auth s actor now (.observe id o) <;> rfl
  | expire id => cases execute c k auth s actor now (.expire id) <;> rfl

theorem returned (h : CodeCoverImage.Checked image) (acc : Accurate g c) (d : Dense b)
    (index : Indexed b s) (ran : CodeCoverRuntime.run image.file g c k auth s b actor now call = some r) :
    publicValue s call = some r.value := by
  have result := committed h acc d index k auth actor now call
  rw [ran,Option.map_some] at result
  obtain ⟨_,_,visible⟩ := Option.bind_eq_some_iff.mp result.symm
  exact visible

theorem agreement {other : Loaded} {g' : Definition} {c' : Config n} {k' : Controls n}
    {auth' : Ledger.Admit n} {t : State n} {b' : Table} {actor' : Fin n} {now' : Nat}
    {call' : Call n} {r' : Receipt n} (h : CodeCoverImage.Checked image) (acc : Accurate g c)
    (d : Dense b) (index : Indexed b s) (h' : CodeCoverImage.Checked other) (acc' : Accurate g' c')
    (d' : Dense b') (index' : Indexed b' t)
    (left : CodeCoverRuntime.run image.file g c k auth s b actor now call = some r)
    (right : CodeCoverRuntime.run other.file g' c' k' auth' t b' actor' now' call' = some r') :
    r.value = r'.value ↔ publicValue s call = publicValue t call' := by
  rw [returned h acc d index left,returned h' acc' d' index' right,Option.some.injEq]

end SoraSwap.CodeCoverDisclosure
