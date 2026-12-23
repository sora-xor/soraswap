/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Hook
import NativeC10Noninterference

/-!
Only the selected marker, durable admission, publication decision and the
results for the added scalar fields can affect the public completion log
once the native queue is certified. Even the field contents can differ.
-/
namespace SoraSwap.NativeC10HookPrivacy
open NativeC10Hook (Storage key atStep select host Atomic Permitted commit)
open NativeC10Completion (Hook Scalar Checked Outcome schema)
open NativeC10Authority (Invocation rootValid)
open NativeC10Live (Observe)
open NativeC10Registry (Capture Context observe)
open NativeC10Routing (Domains)
open NativeOwnerRules (Encoding)
open NativeProgram (Store)
open NativeScale (Layout)
open CodeC10HostQueue (Effect)

def passes (p : Storage) (j : Nat) (w : Store) (f : Scalar) :=
  ((p.overlay f.name).getD (p.stored j w f.name)).any (p.wellTyped f.schema)

structure Same (p q : Storage) (x : Hook) (j : Nat) (w : Store) : Prop where
  marker : p.markers j w x.key = q.markers j w x.key
  durable : p.durable j w = q.durable j w
  plan : ∀ id old code, x.expected = .kaizen id old code →
    p.added j w old code = q.added j w old code
  checked : ∀ id old code, x.expected = .kaizen id old code →
    ∀ fs, p.added j w old code = some fs → ∀ f ∈ fs, passes p j w f = passes q j w f

variable {n : Nat} {i : Invocation} {a b : Observe} {p q : Storage} {x : Hook}
  {j : Nat} {w v : Store} {m : Layout n} {d : Domains} {xs : List (Effect n)}
  {r s : Capture} {log : List Iroha.LedgerEvent} {result : Outcome}

theorem scalar (eq : Same p q x j w) :
    schema (host i a p m d) x (atStep i a p j w) =
      schema (host i b q m d) x (atStep i b q j w) := by
  cases marker : x.expected with
  | kaizen id old code =>
    simp only [schema,marker,host,atStep,NativeC10Completion.value]
    rw [← eq.plan id old code marker]
    cases plan : p.added j w old code with
    | none => rfl
    | some fields =>
      rw [Bool.eq_iff_iff]
      simp only [Option.any_some,List.all_eq_true]
      apply forall_congr' fun f => forall_congr' fun mem => ?_
      exact iff_of_eq (congrArg (· = true) (eq.checked _ _ _ marker _ plan f mem))
  | _ => simp [schema,marker]

theorem boundary (eq : Same p q x j w)
    (left : rootValid i (a j w) = true) (right : rootValid i (b j w) = true) :
    Checked (host i a p m d) x (atStep i a p j w) ↔
      Checked (host i b q m d) x (atStep i b q j w) := by
  obtain ⟨_,_,one⟩ := NativeC10Authority.root_iff.mp left
  obtain ⟨_,_,two⟩ := NativeC10Authority.root_iff.mp right
  rw [← NativeC10Completion.checked,← NativeC10Completion.checked]
  simp only [NativeC10Completion.ready,scalar (i := i) (a := a) (b := b) (m := m) (d := d) eq]
  simp only [NativeC10Lifecycle.unchanged,host,atStep,eq.marker,eq.durable,
    left,right,one.current,two.current]

structure Agreement (i : Invocation) (a : Observe) (r : Capture) (w : Store)
    (p q : Storage) (length : Nat) (v : Store) : Prop where
  opening : ∀ x, select i a r w = some x → Same p q x 0 w
  final : ∀ x, select i a r w = some x → Same p q x length v
  decision : p.publish length v = q.publish length v

def publicLog (i : Invocation) (a : Observe) (r : Capture) (p : Storage) (m : Layout n)
    (d : Domains) (w : Store) (result : Outcome) (xs : List (Effect n)) :=
  let out := commit i a r p m d w result xs
  (out.2.2,out.2.1 (key i.root.address))

theorem independent
    (left : Atomic i a r p m d w result xs v log)
    (right : Atomic i b s q m d w result xs v log)
    (selection : select i a r w = select i b s w)
    (rootA : rootValid i (a 0 w) = true) (rootB : rootValid i (b 0 w) = true)
    (lastA : rootValid i (a xs.length v) = true) (lastB : rootValid i (b xs.length v) = true)
    (same : Agreement i a r w p q xs.length v) :
    publicLog i a r p m d w result xs = publicLog i b s q m d w result xs := by
  obtain ⟨x,found,loc,_,yes,no⟩ := left
  obtain ⟨y,hit,_,_,ok,fail⟩ := right
  cases Option.some.inj (found.symm.trans (selection.trans hit))
  have first := same.opening x found
  have last := same.final x found
  have agree : Permitted i a p m d w x result xs.length v ↔
      Permitted i b q m d w x result xs.length v := by
    unfold Permitted
    rw [boundary first rootA rootB,boundary last lastA lastB,same.decision]
  unfold publicLog
  by_cases allowed : Permitted i a p m d w x result xs.length v
  · rw [(yes allowed).1,(ok (agree.mp allowed)).1]
    simp [NativeC10Completion.erase,loc]
  · rw [no allowed,fail (fun permitted => allowed (agree.mpr permitted))]
    simp only [← loc,first.marker]

open NativeC10Deployment (Certified)
open NativeC10Privacy (View)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open CodeC10HostQueue (Input)

variable {files : List CodeC10Policy.Loaded} {codes : List Nat}
  {ctx : Context} {enc : Encoding}

theorem selection (eq : NativeC10Footprint.Same ctx (r 0 w) (s 0 w) i.root) :
    select i (observe files codes ctx enc r) r w = select i (observe files codes ctx enc s) s w := by
  simp only [select,observe,NativeC10Registry.world,eq.manifest,eq.marker]

theorem certified {bundle : List AssetAccess.Entry} {chain : UInt16}
    {protect : Iroha.AccountId → Bool} {limit : Iroha.AssetKey → Nat}
    {tr : View n} {runs other : Run n Word} {inputs more : List (Input n)}
    {cs ds : List NativeProgram.Call} {rs ts : List NativeDirect.Row}
    {u : Store} {events : List Iroha.LedgerEvent}
    (left : Certified files bundle i (observe files codes ctx enc r)
      m protect limit d w v enc chain runs inputs tr cs rs log)
    (right : Certified files bundle i (observe files codes ctx enc s)
      m protect limit d w u enc chain other more tr ds ts events)
    (shared : NativeC10Noninterference.Equivalent ctx i r s m d w tr.host.rows)
    (same : Agreement i (observe files codes ctx enc r) r w p q tr.host.rows.length v) :
    publicLog i (observe files codes ctx enc r) r p m d w result tr.host.rows =
      publicLog i (observe files codes ctx enc s) s q m d w result tr.host.rows := by
  have pair := Prod.mk.inj (Option.some.inj (left.settled.symm.trans right.settled))
  have eq : log = events := congrArg NativeC10Transaction.Record.events pair.2
  cases pair.1
  cases eq
  apply independent (NativeC10Hook.registered left) (NativeC10Hook.registered right)
    (selection (shared.root _ _ _ .start)) left.live.initial right.live.initial _ _ same
  · simpa only [Nat.zero_add] using left.live.each.final
  · simpa only [Nat.zero_add] using right.live.each.final

end SoraSwap.NativeC10HookPrivacy
