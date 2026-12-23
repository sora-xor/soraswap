/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10RollbackReplay

/-! Reconstruct the finalization plan from completed guest calls and
their selected roots. No extra address, outcome or recursion budget
is supplied by the host. Every dispatch is checked, even when neither
the child nor the rest of the caller emits an asset instruction. -/
namespace SoraSwap.CodeC10RollbackTree
open CodeC10RollbackCatalog (Mode Verified Matches mode matched allowed outer permit)
open CodeC10RollbackReplay (Plan Safe linear)
open CodeC10GuestCalls (Invocation Origin Site place Active active)
open CodeC10GuestTree (Tree Weave Closed Principal distinct descend)
open CodeC10GuestIsolation (Same Children outputs)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestJournal (windows)
open CodeC10ChildTree (Env Output Choice)
open CodeC10ArgumentCatalog (directoryRows field)
open CodeC10ChildSchema (publicPC)
open CodeC10Dispatch (Table)
open CodeC10Policy (Loaded)
open CodeC10ByteAudit (Checked)
open AssetAccess (Entry)

def tag (j : Invocation) : Option Nat := do
  let rows ← directoryRows j.image.file 8
  let row ← rows.find? (publicPC j.root)
  outer (← field row 5)

def walk : Nat → Invocation → List Occurrence → List Tree → Option Plan
  | _,_,[],[] => some .done
  | _,_,[],_::_ => none
  | 0,_,_::_,_ => none
  | fuel+1,j,v::vs,children => do
    if v.id = 0xa9 then
      let .node k sub :: rest := children | none
      let result ← tag k
      let ys ← k.calls
      let body ← walk fuel k ys sub
      return .call (mode k.source) result body (← walk fuel j vs rest)
    else
      let _ ← CodeC10ChildTree.op v.id
      return .issue (place j v).window (← walk fuel j vs children)

def plan (fuel : Nat) (j : Invocation) (children : List Tree) :=
  j.calls.bind fun vs => walk fuel j vs children

inductive Enough : Nat → List Occurrence → List Tree → Prop where
  | done {n} : Enough n [] []
  | issue {n v vs ts} : v.id ≠ 0xa9 → Enough n vs ts → Enough (n+1) (v::vs) ts
  | call {n v vs ts k ys sub} : v.id = 0xa9 → k.calls = some ys →
      Enough n ys sub → Enough n vs ts → Enough (n+1) (v::vs) (.node k sub::ts)

variable {files : List Loaded} {bundle : List Entry} {table : Table} {j k : Invocation}
  {vs : List Occurrence} {xs ys : List Tree} {ps : List Principal} {fuel : Nat}
  {env : Env} {choices : List Choice} {out : Output}

theorem sufficient (ok : CodeC10ChildTree.walk env fuel j vs choices = some out) :
    Enough fuel vs out.children := by
  induction fuel generalizing j vs choices out with
  | zero =>
    cases vs <;> cases choices <;> try contradiction
    cases Option.some.inj ok
    exact .done
  | succ n ih =>
    cases vs with
    | nil =>
      cases choices with
      | nil => cases Option.some.inj ok; exact .done
      | cons => contradiction
    | cons v vs =>
      simp only [CodeC10ChildTree.walk] at ok
      split at ok
      · rename_i id
        cases choices with
        | nil => contradiction
        | cons choice rest =>
          cases choice
          obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ok
          obtain ⟨_,done,more⟩ := Option.bind_eq_some_iff.mp more
          obtain ⟨_,inside,more⟩ := Option.bind_eq_some_iff.mp more
          obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
          cases Option.some.inj eq
          have first := ih inside
          have second := ih tail
          exact .call id done first second
      · rename_i id
        obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ok
        obtain ⟨_,tail,eq⟩ := Option.bind_eq_some_iff.mp more
        cases Option.some.inj eq
        have enough := ih tail
        exact .issue id enough

theorem plain (row : Matches j.image j.root j.source) :
    ∃ code, tag j = some code ∧ code ≠ 3 := by
  obtain ⟨vs,v,a,b,code,rows,found,_,_,_,_,hit,value,ok⟩ := row.row
  exact ⟨code,by simp [tag,rows,found,hit,value],ok⟩

theorem noWrites (audit : Checked files bundle table)
    (ok : Closed files bundle table j xs ps) (view : mode j.source = .view) : ps = [] := by
  apply CodeC10GuestTree.readOnly audit ok
  cases h : j.source.mutable
  · rfl
  · simp [mode,h] at view

theorem ordered (verified : Verified files bundle) (audit : Checked files bundle table)
    (ok : Weave files bundle table j vs xs ps)
    (origin : Origin files bundle j) (ran : ∀ v ∈ vs, Active (place j v))
    (quiet : mode j.source = .view → ps = []) (bound : Enough fuel vs xs) :
    ∃ p, walk fuel j vs xs = some p ∧ Safe (mode j.source) p ∧ linear p = windows ps := by
  induction ok generalizing fuel with
  | nil => exact ⟨.done,by cases fuel <;> rfl,.done,rfl⟩
  | @write j v vs children ps op id _ ih =>
    have different : v.id ≠ 0xa9 := id.symm ▸ distinct op
    cases bound with
    | call eq => contradiction
    | issue _ more =>
      have writer : mode j.source ≠ .view := fun h => List.cons_ne_nil _ _ (quiet h)
      obtain ⟨p,go,safe,order⟩ := ih origin (fun _ m => ran _ (List.mem_cons_of_mem _ m))
        (fun h => False.elim (writer h)) more
      have hit : CodeC10ChildTree.op v.id = some op := by rw [id]; cases op <;> rfl
      exact ⟨.issue (place j v).window p,by simp [walk,different,hit,go],
        .issue writer safe,by rw [linear,order]; rfl⟩
  | @call j v vs children ps k sub inner ts id edge child done inside _ left right =>
    cases bound with
    | issue ne => contradiction
    | call _ seen first second =>
      cases Option.some.inj (done.symm.trans seen)
      have readonly := noWrites audit (show Closed files bundle table k sub ts from
        ⟨child,_,done,inside⟩)
      obtain ⟨a,body,safe,innerOrder⟩ := left child (fun _ m => active done m) readonly first
      obtain ⟨b,rest,next,order⟩ := right origin (fun _ m => ran _ (List.mem_cons_of_mem _ m))
        (fun h => (List.append_eq_nil_iff.mp (quiet h)).2) second
      obtain ⟨s,hit,atPc,_,_⟩ := ran v List.mem_cons_self
      change CodeC10GuestAssets.At j.image j.root s v.id at hit
      rw [id] at hit
      obtain ⟨cs,c,row,listed,pc,name⟩ := edge
      have visit := CodeC10ByteAssets.visit origin.location (CodeC10GuestAssets.site hit)
      have chain := audit.coverage.delivery.chain
      have choice := CodeC10Dispatch.resolve chain.dispatch origin.member visit row listed
        (by rw [pc,Site.pc,atPc]; rfl)
      have allow := allowed verified chain origin.member child.member (by rw [name]; exact choice.edge)
      obtain ⟨tag,header,ordinary⟩ := plain (j := k) (matched verified chain child.member child.location)
      refine ⟨.call (mode k.source) tag a b,by simp [walk,id,header,done,body,rest],
        .call allow ordinary (fun h => by rw [innerOrder,readonly h]; rfl) safe next,?_⟩
      simp [linear,innerOrder,order,windows,descend,Function.comp_def]

structure Certified (fuel : Nat) (j : Invocation) (xs : List Tree) (ps : List Principal) : Prop where
  header : Matches j.image j.root j.source
  readonly : mode j.source = .view → ps = []
  program : ∃ p, plan fuel j xs = some p ∧ Safe (mode j.source) p ∧ linear p = windows ps

theorem certified (verified : Verified env.files env.bundle)
    (audit : Checked env.files env.bundle env.table)
    (closed : Closed env.files env.bundle env.table j out.children out.principals)
    (ok : CodeC10ChildTree.run env fuel j choices = some out) :
    Certified fuel j out.children out.principals := by
  have quiet := noWrites audit closed
  obtain ⟨origin,vs,ran,weave⟩ := closed
  obtain ⟨_,_,more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨zs,seen,go⟩ := Option.bind_eq_some_iff.mp more
  cases Option.some.inj (ran.symm.trans seen)
  have row := matched verified audit.coverage.delivery.chain origin.member origin.location
  refine ⟨row,quiet,?_⟩
  simpa only [plan,ran,Option.bind_some] using ordered verified audit weave origin
    (fun _ m => active ran m) quiet (sufficient go)

open CodeC10HostQueue (State Pricing change)
open CodeC10Queue (Valid Catalog)
open CodeC10GuestQueue (Settings)
open CodeC10RollbackHost (returned root)

variable {n : Nat}

def replay (query : Option Catalog) (fees : Pricing n) (s : State n) (fuel : Nat)
    (j : Invocation) (xs : List Tree) (ds : List (Settings n)) := do
  let p ← plan fuel j xs
  let (t,gas) ← CodeC10RollbackReplay.run query fees s (mode j.source) p ds
  let err ← returned (← tag j) none
  return ({t with queued := root err t.queued},gas)

theorem exact (ok : Certified fuel j xs ps) {s : State n} (valid : Valid change s.queued)
    (query : Option Catalog) (fees : Pricing n) (ds : List (Settings n)) :
    replay query fees s fuel j xs ds = CodeC10GuestQueue.replay query fees s (windows ps) ds := by
  obtain ⟨code,hit,ordinary⟩ := plain ok.header
  obtain ⟨p,go,safe,order⟩ := ok.program
  have good : returned code none = some false := ite_eq_left ordinary
  simp only [replay,go,hit,good,Option.bind_eq_bind,Option.bind_some,
    CodeC10RollbackReplay.equivalent safe valid,order]
  cases CodeC10GuestQueue.replay query fees s (windows ps) ds with
  | none => rfl
  | some pair => cases pair; rfl

theorem parallel (same : Same j k) (rest : Children xs ys) :
    walk fuel j vs xs = walk fuel k vs ys := by
  induction fuel generalizing j k vs xs ys with
  | zero =>
    cases rest <;> cases vs <;> rfl
  | succ n ih =>
    cases vs with
    | nil => cases rest <;> rfl
    | cons v vs =>
      by_cases dispatch : v.id = 0xa9
      · cases rest with
        | nil => simp [walk,dispatch]
        | @cons child other a b ts us eq sub tail =>
          have header : tag child = tag other := by cases eq; rfl
          have source : child.source = other.source := by cases eq; rfl
          have bodies : (fun vs => walk n child vs a) = (fun vs => walk n other vs b) := funext fun _ => ih eq sub
          simp only [walk,dispatch,↓reduceIte,header,source,(outputs eq).2,ih same tail]
          simp only [congrFun bodies]
      · have site : place j v = place k v := by cases same; rfl
        simp only [walk,dispatch,↓reduceIte,site,ih same rest]

theorem isolated (same : Same j k) (rest : Children xs ys) :
    plan fuel j xs = plan fuel k ys ∧
      ∀ {n} (query : Option Catalog) (fees : Pricing n) (s : State n) (ds : List (Settings n)),
        replay query fees s fuel j xs ds = replay query fees s fuel k ys ds := by
  have eq : plan fuel j xs = plan fuel k ys := by
    simp only [plan,(outputs same).2,parallel same rest]
  refine ⟨eq,?_⟩
  intro n query fees s ds
  unfold replay
  rw [eq]
  cases same
  rfl

end SoraSwap.CodeC10RollbackTree
