/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Completion
import NativeC10Registered

/-!
Specialize the lifecycle host to an ordered queue of native principal
operations. Use the very same dispatch and perform functions as settlement.
Every physical observation is indexed by the actual prefix store and count.
Other effects and the outer transaction are external to this projection.
-/
namespace SoraSwap.NativeC10Hook
open NativeC10Completion (Hook Hooks World Markers Scalar Outcome Checked queue run erase)
open NativeC10Authority (Invocation rootValid valid)
open NativeC10Live (Observe Gate Guarded Audited)
open NativeC10Routing (Domains dispatch)
open NativeC10Handlers (Handled)
open NativeC10Registry (Capture)
open NativeProgram (Store Call perform)
open NativeDirect (Row segments)
open NativeEffects (trace)
open NativeScale (Layout)
open SigningFiles (Bytes)
open CodeC10HostQueue (Effect)

/-- Iroha's lifecycle state key. Reason about equality of physical
paths without assuming that different names always give different keys. -/
def key (address : String) :=
  "lc/" ++ ArgumentHash.hex (PayloadHash.signing (ClientEcho.utf8 address))

theorem same {a b : String} :
    key a = key b ↔ PayloadHash.signing (ClientEcho.utf8 a) =
      PayloadHash.signing (ClientEcho.utf8 b) := by
  simp only [key,String.append_right_inj]
  exact ⟨ArgumentHash.hex_injective,congrArg ArgumentHash.hex⟩

structure Storage where
  markers : Nat → Store → Markers
  stored : Nat → Store → String → Option Bytes
  durable : Nat → Store → Bool
  overlay : String → Option (Option Bytes)
  added : Nat → Store → Nat → Nat → Option (List Scalar)
  wellTyped : Nat → Bytes → Bool
  publish : Nat → Store → Bool

abbrev Cursor := Nat × Store

def atStep (i : Invocation) (read : Observe) (p : Storage) (j : Nat) (w : Store) :
    World Cursor :=
  ⟨p.markers j w,(read j w).current i.root.address,p.stored j w,(j,w)⟩

/-- The hook takes the actual kind from the selected entry. The logical
marker observed at launch must match the physical marker before apply. -/
def select (i : Invocation) (read : Observe) (states : Capture) (w : Store) :
    Option Hook := do
  let name ← (read 0 w).manifest i.root.address i.root.code
  let row ← CodeC10Selectors.lookup i.catalog name i.root.entry
  return ⟨key i.root.address,row.kind,i.root.code,(states 0 w).markers i.root.address⟩

variable {n : Nat}
def host (i : Invocation) (read : Observe) (p : Storage) (m : Layout n) (d : Domains) :
    Hooks Cursor (Effect n) where
  root s := rootValid i (read s.context.1 s.context.2)
  durable s := p.durable s.context.1 s.context.2
  overlay := p.overlay
  added s := p.added s.context.1 s.context.2
  wellTyped := p.wellTyped
  effectAuth s e := valid i (read s.context.1 s.context.2) e.origin
  step s e := do
    let c ← dispatch m d e
    let v ← (perform s.context.2 c).toOption
    return atStep i read p (s.context.1 + 1) v
  publish s := p.publish s.context.1 s.context.2

variable {i : Invocation} {read : Observe} {p : Storage} {m : Layout n} {d : Domains}
  {states : Capture} {xs : List (Effect n)} {gate : Gate} {j : Nat} {cs : List Call}
  {rs : List Row} {w v : Store} {x : Hook} {out : Markers} {result : Outcome}

theorem replay (h : Guarded i read gate m d j w xs cs rs v) :
    queue (host i read p m d) (atStep i read p j w) xs =
      some (atStep i read p (j + xs.length) v) := by
  induction h with
  | done => rfl
  | @cons j w u v e es c cs row rs hit step before after tail ih =>
    rw [List.length_cons,show j + (es.length + 1) = j + 1 + es.length by omega]
    apply NativeC10Completion.cons.mpr
    exact ⟨before.1.root,NativeC10Authority.authorized.mpr before.1,
      atStep i read p (j+1) u,by simp [host,atStep,hit,step.ok,Except.toOption],
      after.1.root,NativeC10Authority.authorized.mpr after.1,ih⟩

theorem selected (found : select i read states w = some x) :
    x.key = key i.root.address ∧ x.code = i.root.code ∧
    x.expected = (states 0 w).markers i.root.address ∧
    ∃ name row, (read 0 w).manifest i.root.address i.root.code = some name ∧
      CodeC10Selectors.lookup i.catalog name i.root.entry = some row ∧ row.kind = x.kind := by
  obtain ⟨name,registered,h⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨row,entry,eq⟩ := Option.bind_eq_some_iff.mp h
  cases Option.some.inj eq
  exact ⟨rfl,rfl,rfl,name,row,registered,entry,rfl⟩

theorem completed (h : Audited i read gate m d w xs cs rs v) :
    run (host i read p m d) x result (atStep i read p 0 w) xs = some out ↔
    result = .success ∧ NativeC10Completion.eligible x = true ∧
      Checked (host i read p m d) x (atStep i read p 0 w) ∧
      Checked (host i read p m d) x (atStep i read p xs.length v) ∧
      p.publish xs.length v = true ∧ erase x (p.markers xs.length v) = out := by
  have q := replay (p := p) h.each
  rw [Nat.zero_add] at q
  rw [NativeC10Completion.applied]
  constructor
  · rintro ⟨ok,kind,first,_,t,steps,last,yes,eq⟩
    cases Option.some.inj (steps.symm.trans q)
    exact ⟨ok,kind,first,last,yes,eq⟩
  · rintro ⟨ok,kind,first,last,yes,eq⟩
    exact ⟨ok,kind,first,fun e mem => NativeC10Authority.authorized.mpr (h.queued e mem),
      _,q,last,yes,eq⟩

abbrev Commit := Store × Markers × Option (List Iroha.LedgerEvent)

/-- Publish the exact native event trace and marker update together.
Separate fees for rejected transactions remain outside this decision. -/
def apply (i : Invocation) (read : Observe) (states : Capture) (p : Storage)
    (m : Layout n) (d : Domains) (w : Store) (result : Outcome) (xs : List (Effect n)) :
    Option Commit := do
  let chosen ← select i read states w
  let markers ← run (host i read p m d) chosen result (atStep i read p 0 w) xs
  let (last,receipt) ← NativeC10Transaction.settle m d w xs
  guard receipt.error.isNone
  return (last,markers,some receipt.events)

def commit (i : Invocation) (read : Observe) (states : Capture) (p : Storage)
    (m : Layout n) (d : Domains) (w : Store) (result : Outcome) (xs : List (Effect n)) :
    Commit :=
  (apply i read states p m d w result xs).getD (w,p.markers 0 w,none)

theorem refused (bad : select i read states w = none ∨
    ∃ hook, select i read states w = some hook ∧
      run (host i read p m d) hook result (atStep i read p 0 w) xs = none) :
    commit i read states p m d w result xs = (w,p.markers 0 w,none) := by
  rcases bad with miss | ⟨hook,hit,no⟩
  · simp [commit,apply,miss]
  · simp [commit,apply,hit,no]

theorem settled (h : Handled m d w xs cs rs v) (found : select i read states w = some x)
    (ok : run (host i read p m d) x result (atStep i read p 0 w) xs = some out) :
    commit i read states p m d w result xs =
      (v,out,some (trace (segments rs))) := by
  simp [commit,apply,found,ok,NativeC10Transaction.settled h,guard]

def Permitted (i : Invocation) (read : Observe) (p : Storage) (m : Layout n) (d : Domains)
    (w : Store) (x : Hook) (result : Outcome) (length : Nat) (v : Store) :=
  result = .success ∧ NativeC10Completion.eligible x = true ∧
    Checked (host i read p m d) x (atStep i read p 0 w) ∧
    Checked (host i read p m d) x (atStep i read p length v) ∧
    p.publish length v = true

def Atomic (i : Invocation) (read : Observe) (states : Capture) (p : Storage)
    (m : Layout n) (d : Domains) (w : Store) (result : Outcome) (xs : List (Effect n))
    (v : Store) (log : List Iroha.LedgerEvent) :=
  ∃ x, select i read states w = some x ∧ x.key = key i.root.address ∧
    let allowed := Permitted i read p m d w x result xs.length v
    let actual := commit i read states p m d w result xs
    (actual.2.2.isSome = true ↔ allowed) ∧
    (allowed → actual = (v,erase x (p.markers xs.length v),some log) ∧
      actual.2.1 (key i.root.address) = .absent ∧
      p.markers 0 w x.key = (states 0 w).markers i.root.address ∧
      p.markers 0 w x.key ≠ .absent) ∧
    (¬allowed → actual = (w,p.markers 0 w,none))

theorem atomic (h : Handled m d w xs cs rs v) (audit : Audited i read gate m d w xs cs rs v) :
    Atomic i read states p m d w result xs v (trace (segments rs)) := by
  obtain ⟨_,_,live⟩ := NativeC10Authority.root_iff.mp audit.initial
  obtain ⟨owner,row,manifest,lookup,_⟩ := live.selector
  let chosen : Hook := ⟨key i.root.address,row.kind,i.root.code,(states 0 w).markers i.root.address⟩
  have found : select i read states w = some chosen := by
    simp [select,manifest,lookup,chosen]
  refine ⟨chosen,found,rfl,?_⟩
  dsimp only
  cases eq : run (host i read p m d) chosen result (atStep i read p 0 w) xs with
  | none =>
    have failed : ¬ Permitted i read p m d w chosen result xs.length v := by
      rintro ⟨ok,kind,first,last,yes⟩
      have hit := (completed (p := p) audit).mpr ⟨ok,kind,first,last,yes,rfl⟩
      rw [eq] at hit
      contradiction
    rw [refused (.inr ⟨chosen,found,eq⟩)]
    simp [failed]
  | some out =>
    obtain ⟨ok,kind,first,last,yes,final⟩ := (completed audit).mp eq
    have allowed : Permitted i read p m d w chosen result xs.length v :=
      ⟨ok,kind,first,last,yes⟩
    have exactKey := NativeC10Completion.consumed eq
    rw [settled h found eq]
    exact ⟨iff_of_true rfl allowed,fun _ =>
      ⟨by rw [final],exactKey.1,exactKey.2.1,
        fun miss => exactKey.2.2.1 (exactKey.2.1.symm.trans miss)⟩,fun no => (no allowed).elim⟩

theorem empty (initial : rootValid i (read 0 w) = true) :
    Atomic i read states p m d w result ([] : List (Effect n)) w [] := by
  exact atomic (.done w) (gate := fun _ _ _ => true)
    ⟨initial,fun e mem => by contradiction,.done initial⟩

open NativeC10Registry (Context observe)
open NativeOwnerRules (Encoding)
open NativeC10Privacy (View)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open CodeC10HostQueue (Input)

theorem registered {files : List CodeC10Policy.Loaded} {codes : List Nat}
    {bundle : List AssetAccess.Entry} {ctx : Context} {enc : Encoding} {chain : UInt16}
    {protect : Iroha.AccountId → Bool} {limit : Iroha.AssetKey → Nat}
    {tr : View n} {r : Run n Word} {inputs : List (Input n)} {log : List Iroha.LedgerEvent}
    (cert : NativeC10Deployment.Certified files bundle i (observe files codes ctx enc states)
      m protect limit d w v enc chain r inputs tr cs rs log) :
    Atomic i (observe files codes ctx enc states) states p m d w result tr.host.rows v log := by
  rw [cert.recorded]
  exact atomic cert.history.all cert.live

end SoraSwap.NativeC10Hook
