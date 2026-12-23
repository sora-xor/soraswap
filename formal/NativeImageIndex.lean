/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSourceTrace
import SoraSwap.PostedIndex
import SoraSwap.ImagePrivacy

/-!
Principal positions in the recorded native ledger and in the signed
journal. A position includes the full split. Matching the same operation
value twice does not identify two positions.
-/
namespace SoraSwap.NativeImageIndex
open Iroha (LedgerEvent)
open NativeScale (Layout)
open NativeCompact (Record)
open NativeEffects (trace)
open NativePhysicalTrace (relevant)
open NativeSlice (rows)
open MultiSigner (Step ledger)
open SignerTimeline (Population)
open SourceBatch (Inputs)
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ComparedImages (Image Report)

structure Point where
  prior : List LedgerEvent
  event : LedgerEvent
  later : List LedgerEvent

def Point.live (e : Point) (out : Record) :=
  trace (rows out.groups) = e.prior ++ e.event :: e.later ∧ relevant e.event = true

def Point.rank (e : Point) := (e.prior.filter relevant).length

structure Leg (p : Population) (n : Nat) where
  front : List (Step p n)
  call : MultiSigner.Call n
  back : List (Step p n)
  finish : Ledger.State n
  first : List (Ledger.Op n)
  op : Ledger.Op n
  last : List (Ledger.Op n)

variable {n : Nat} {p : Population} {s : Ledger.State n} {xs : List (Step p n)}
  {m : Layout n} {out : Record} {a b : Point} {i j : Leg p n}

def Leg.paid (leg : Leg p n) (s : Ledger.State n) (xs : List (Step p n)) :=
  xs = leg.front ++ .invoke leg.call :: leg.back ∧
  Ledger.run leg.call.inv.auth (ledger s leg.front) leg.call.inv.ops = some leg.finish ∧
  leg.call.inv.ops = leg.first ++ leg.op :: leg.last

def Leg.rank (s : Ledger.State n) (leg : Leg p n) :=
  (PostedLeg.log s leg.front).length + leg.first.length

structure Match (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n) (out : Record)
    (leg : Leg p n) (point : Point) : Prop where
  paid : leg.paid s xs
  live : point.live out
  event : m.event leg.op = point.event
  rank : leg.rank s = point.rank

theorem Point.earlier (one : a.live out) (two : b.live out)
    (lt : a.prior.length < b.prior.length) : a.rank < b.rank := by
  rcases List.append_eq_append_iff.mp (one.1.symm.trans two.1) with
    ⟨extra,more,rest⟩ | ⟨extra,more,_⟩
  · cases extra with
    | nil => simp [more] at lt
    | cons e tail =>
      have eq := (List.cons.inj rest).1
      simp [Point.rank,more,← eq,one.2]
  simp [more] at lt
  omega

theorem Point.unique (one : a.live out) (two : b.live out) (eq : a.rank = b.rank) : a = b := by
  have len : a.prior.length = b.prior.length := by
    apply Nat.le_antisymm
    · exact Nat.le_of_not_gt (fun lt => Nat.ne_of_lt (earlier two one lt) eq.symm)
    · exact Nat.le_of_not_gt (fun lt => Nat.ne_of_lt (earlier one two lt) eq)
  obtain ⟨left,right⟩ := List.append_inj (one.1.symm.trans two.1) len
  obtain ⟨item,tail⟩ := List.cons.inj right
  cases a
  cases b
  congr

theorem Point.before_iff (one : a.live out) (two : b.live out) :
    a.rank < b.rank ↔ a.prior.length < b.prior.length := by
  refine ⟨fun lt => ?_,earlier one two⟩
  rcases Nat.lt_trichotomy a.prior.length b.prior.length with h|h|h
  · exact h
  · have eq := List.append_inj_left (one.1.symm.trans two.1) h
    simp [Point.rank,eq] at lt
  exact False.elim (Nat.lt_asymm lt (earlier two one h))

theorem Match.point (one : Match s xs m out i a) (two : Match s xs m out i b) : a = b :=
  Point.unique one.live two.live (one.rank.symm.trans two.rank)

theorem Match.leg (one : Match s xs m out i a) (two : Match s xs m out j a) : i = j := by
  obtain ⟨l,c,r,z,front,item,last⟩ := PostedIndex.unique
    one.paid.1 one.paid.2.1 one.paid.2.2 two.paid.1 two.paid.2.1 two.paid.2.2
    (one.rank.trans two.rank.symm)
  cases i
  cases j
  congr

theorem Match.before_iff (one : Match s xs m out i a) (two : Match s xs m out j b) :
    a.prior.length < b.prior.length ↔
      i.front.length < j.front.length ∨
        i.front.length = j.front.length ∧ i.first.length < j.first.length := by
  rw [← Point.before_iff one.live two.live,← one.rank,← two.rank]
  exact PostedIndex.before_iff
    one.paid.1 one.paid.2.1 one.paid.2.2 two.paid.1 two.paid.2.1 two.paid.2.2

structure Bijection (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n)
    (out : Record) : Prop where
  forward : ∀ i : Leg p n, i.paid s xs → ∃ a, Match s xs m out i a
  reverse : ∀ a : Point, a.live out → ∃ i, Match s xs m out i a
  onePoint : ∀ i a b, Match s xs m out i a → Match s xs m out i b → a = b
  oneLeg : ∀ i j a, Match s xs m out i a → Match s xs m out j a → i = j
  order : ∀ i a j b, Match s xs m out i a → Match s xs m out j b →
    (a.prior.length < b.prior.length ↔
      i.front.length < j.front.length ∨
        i.front.length = j.front.length ∧ i.first.length < j.first.length)

variable {plan : Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {x : Snapshot} {store : WriterArtifact.Snapshot} {env : Inputs n}

theorem signed (h : ImageProtection.Result plan files reports ports x store env s xs)
    (pair : Match s xs m out i a) :
    ∃ k req u v, i.call.tag = some (k,req) ∧
      ImageJournal.Receipt plan files reports ports x store env xs i.front i.call i.back i.finish k req ∧
      OperationDelta.At i.call.inv.auth (ledger s i.front) i.first i.op i.last i.finish u v ∧
      PostedLeg.Frames s xs a.rank i.call.inv.entry i.op u v := by
  obtain ⟨cut,ran,leg⟩ := pair.paid
  have active : i.call.inv.ops ≠ [] := by simp [leg]
  obtain ⟨k,req,tag,receipt⟩ := h.each _ _ _ _ cut ran active
  have whole := ran
  rw [leg] at whole
  obtain ⟨u,v,change⟩ := OperationDelta.run_iff.mp whole
  exact ⟨k,req,u,v,tag,receipt,change,PostedLeg.frames cut leg ran pair.rank change⟩

open NativeSourceTrace (Boundary)
open NativeProgram (Store)
open PostedHistory (posted)

structure Transition (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n)
    (w z : Store) (i : Leg p n) (a : Point) (u v : Ledger.State n) (b c : Iroha.Ledger) : Prop where
  delta : OperationDelta.At i.call.inv.auth (ledger s i.front) i.first i.op i.last i.finish u v
  frames : PostedLeg.Frames s xs a.rank i.call.inv.entry i.op u v
  before : Boundary m s (ledger s xs) w z (posted s xs) a.prior (a.event :: a.later) u b
  after : Boundary m s (ledger s xs) w z (posted s xs) (a.prior ++ [a.event]) a.later v c
  authorized : Ledger.step i.call.inv.auth u i.op = some v
  realized : a.event.apply b = .ok c

theorem Transition.unique {w z : Store} {u u' v v' : Ledger.State n} {l l' r r' : Iroha.Ledger}
    (left : Transition s xs m w z i a u v l r) (right : Transition s xs m w z i a u' v' l' r') :
    u = u' ∧ v = v' ∧ l = l' ∧ r = r' := by
  obtain ⟨before,start⟩ := left.before.unique right.before
  obtain ⟨after,finish⟩ := left.after.unique right.after
  exact ⟨before,after,start,finish⟩

def Joined (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (env : Inputs n) (s : Ledger.State n)
    (xs : List (Step p n)) (m : Layout n) (w z : Store) (out : Record) :=
  ∀ i a, Match s xs m out i a → ∃ k req u v l r, i.call.tag = some (k,req) ∧
    ImageJournal.Receipt plan files reports ports x store env xs i.front i.call i.back i.finish k req ∧
    Transition s xs m w z i a u v l r

theorem joined {w z : Store} {view : SourcePrivate.View n}
    (h : ImageProtection.Result plan files reports ports x store env s xs)
    (native : NativeSourceTrace.Result view s xs m w z out) :
    Joined plan files reports ports x store env s xs m w z out := by
  intro i a pair
  obtain ⟨k,req,u,v,tag,receipt,delta,frames⟩ := signed h pair
  obtain ⟨eq,keep⟩ := pair.live
  obtain ⟨pstate,l,prior⟩ := native.cuts _ native.batches _ _ eq
  have split : trace (rows out.groups) = (a.prior ++ [a.event]) ++ a.later := by simp [eq]
  obtain ⟨nstate,r,next⟩ := native.cuts _ native.batches _ _ split
  have priorEq : pstate = u := by
    have replay := prior.before
    rw [SourceReplay.projection,← List.map_take] at replay
    exact Option.some.inj (replay.symm.trans frames.before)
  have nextEq : nstate = v := by
    have replay := next.before
    have rank : ((a.prior ++ [a.event]).filter relevant).length = a.rank + 1 := by
      simp [Point.rank,keep]
    rw [rank,SourceReplay.projection,← List.map_take] at replay
    exact Option.some.inj (replay.symm.trans frames.after)
  subst pstate
  subst nstate
  refine ⟨k,req,u,v,l,r,tag,receipt,delta,frames,prior,next,OperationDelta.step_iff.mp delta.change,?_⟩
  have update := next.prior
  rw [Iroha.replay_append,prior.prior] at update
  obtain ⟨y,app,done⟩ := Iroha.replay_cons_ok (es := []) (e := a.event) (l := l) update
  cases done
  exact app

def routed (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n) (out : Record)
    (address method : String) :=
  ∃ i a k req, Match s xs m out i a ∧ i.call.tag = some (k,req) ∧
    SourceDirectory.address req.val = some address ∧ i.call.inv.entry.name = method

theorem targets (ok : Bijection s xs m out) (address method : String) :
    ImagePrivacy.invoked s xs address method ↔ routed s xs m out address method := by
  constructor
  · rintro ⟨l,call,r,z,k,req,cut,paid,active,tag,addr,name⟩
    cases ops : call.inv.ops with
    | nil => contradiction
    | cons op rest =>
      let i : Leg p n := ⟨l,call,r,z,[],op,rest⟩
      obtain ⟨a,located⟩ := ok.forward i ⟨cut,paid,ops⟩
      exact ⟨i,a,k,req,located,tag,addr,name⟩
  rintro ⟨i,a,k,req,located,tag,addr,name⟩
  obtain ⟨cut,paid,leg⟩ := located.paid
  exact ⟨_,_,_,_,_,_,cut,paid,by simp [leg],tag,addr,name⟩

theorem observable {q : Population} {r : Nat} {env' : Inputs r} {z : Ledger.State r}
    {ys : List (Step q r)} {layout : Layout r} {other : Record}
    (left : ImageProtection.Result plan files reports ports x store env s xs)
    (right : ImageProtection.Result plan files reports ports x store env' z ys)
    (first : Bijection s xs m out) (second : Bijection z ys layout other) :
    ImagePrivacy.output plan files x store (ImageDisclosure.batch env.users s xs) =
      ImagePrivacy.output plan files x store (ImageDisclosure.batch env'.users z ys) ↔
    ∀ address method, routed s xs m out address method ↔ routed z ys layout other address method := by
  rw [ImagePrivacy.observable left right]
  simp only [targets first,targets second]

end SoraSwap.NativeImageIndex
