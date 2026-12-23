/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBridgeDecode

/-!
Compute each reached map presence and comparison from the concrete call, controls
and storage. Optional rows may be present even at their default value. The
registration book and the fixed, complete route registry are distinct views.
All replies use pre-call storage. The only lookup after a write in a listing
reads the unchanged configured fee.
-/
namespace SoraSwap.CodeBridgeGuards
open CodeBridgeMachine (Path Cell Event comparison target)
open CodeBridgeSelect (Registration Encoding listing select stored)
open CodeBridgeDecode (Frame account)
open CodeBridgeSpec (spec)
open Settlement (Registry Controls State Call)
open BridgeCustody (Book)

variable {n : Nat}

def Context : Frame n → Type
  | .listing _ => Book n
  | .relay _ _ => Encoding × Controls n × State n

def present : (f : Frame n) → Context f → Cell → Option Bool
  | .listing r => fun s k => match k with
    | .key 22 (.encoded 3 .assetKey) => some (s.entries r.key).isSome
    | .lit 44 | .lit 37 | .lit 45 | .lit 46 => some true
    | _ => none
  | .relay c e => fun (z,p,s) k =>
    match k with
    | .lit 18 | .lit 37 | .lit 45 => some true
    | .key 4 (.encoded 3 .route) => some (z.key || p.registered e.route)
    | .key 27 (.encoded 3 .route) | .key 57 (.encoded 3 .route)
    | .key 59 (.encoded 3 .route) | .key 22 (.encoded 3 (.field 4))
    | .key 23 (.encoded 3 (.field 4)) => some (p.registered e.route)
    | .key 17 (.encoded 3 .route) => some (z.enabled || p.enabled e.route)
    | .key 48 (.encoded 3 .route) => some (z.nonce || s.nextNonce e.route != 1)
    | .key 32 (.encoded 31 (.field 57)) => some (z.paused || p.paused (c.asset (c.key e.route)))
    | .key 33 (.encoded 3 (.field 4)) => some (z.home || c.homeDomain (c.key e.route) != 0)
    | .key 34 (.encoded 3 (.field 4)) => some (z.held || s.locked (c.key e.route) != 0)
    | .key 40 (.encoded 3 .id) => some (z.seen || s.consumed e.id)
    | .key 47 (.encoded 3 .id) => some (s.outbound e.id).isSome
    | _ => none

def who : (f : Frame n) → Context f → Cell → Option (Fin n)
  | .listing r => fun _ => account (.listing r)
  | .relay c e => fun (_,p,_) v => match v with
    | .field 18 => some p.proofAuthority
    | _ => account (.relay c e) v

def literal : Cell → Option Int
  | .lit 6 | .lit 36 => some 0
  | .lit 16 => some 1
  | .lit 56 => some 28
  | _ => none

def number : (f : Frame n) → Context f → Cell → Option Int
  | .listing r => fun _ v => match v with
    | .domain => some r.home
    | .decimals => some r.decimals
    | .field 44 => some r.enabled.toNat
    | .field 46 => some r.fee
    | _ => literal v
  | .relay c e => fun (_,p,s) v => match v with
    | .qty => some e.amount
    | .field 17 => some (p.enabled e.route).toNat
    | .field 32 => some (p.paused (c.asset (c.key e.route))).toNat
    | .field 33 => some (c.homeDomain (c.key e.route))
    | .field 34 => some (s.locked (c.key e.route))
    | .field 40 => some (s.consumed e.id).toNat
    | _ => literal v

def test (f : Frame n) (σ : Context f) (op : Nat) (a b : Cell) : Option Bool := do
  if op = 0x5f then
    let x ← who f σ a
    let y ← who f σ b
    return decide (x = y)
  let x ← number f σ a
  let y ← number f σ b
  match op with
  | 0x1010a => return decide (x = y)
  | 0x1010d | 0x1014d => return decide (x ≤ y)
  | 0x1010f => return decide (y ≤ x)
  | 0x1014e => return decide (y < x)
  | _ => none

def reply (f : Frame n) (σ : Context f) : Event → Option Bool
  | .lookup k => present f σ k
  | .test op a b => test f σ op a b
  | _ => none

def expected (t : Path) : Event → Option Bool
  | .lookup k => (target k).map t.present
  | .test op a b => comparison t op a b
  | _ => none

def Answers (t : Path) (f : Frame n) (σ : Context f) :=
  ∀ v ∈ (spec t).log, expected t v = reply f σ v

private def simple (t : Path) : Event → Option Bool
  | .lookup (.lit i) | .lookup (.key i _) => some (t.present i)
  | .test op a b => comparison t op a b
  | _ => none

private def complete (t : Path) :=
  (spec t).log.all fun v =>
    expected t v == simple t v && match v with
    | .lookup _ | .test .. => (expected t v).isSome
    | _ => true

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem checked : CodeBridgeSpec.paths.all complete = true := by decide +kernel

theorem total (t : Path) (v : Event) (hit : v ∈ (spec t).log) :
    match v with
    | .lookup _ | .test .. => (expected t v).isSome = true
    | _ => True := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked t (CodeBridgeSpec.exhaustive t)) v hit
  simp only [Bool.and_eq_true] at h
  cases v <;> first | exact h.2 | trivial

private def ok (t : Path) (f : Frame n) (σ : Context f) (v : Event) :=
  decide (simple t v = reply f σ v)

private def valid (t : Path) (f : Frame n) (σ : Context f) :=
  (spec t).log.all (ok t f σ)

private theorem agree {t : Path} {f : Frame n} {σ : Context f}
    (evidence : valid t f σ = true) : Answers t f σ := by
  intro v hit
  have h := List.all_eq_true.mp (List.all_eq_true.mp checked t (CodeBridgeSpec.exhaustive t)) v hit
  simp only [Bool.and_eq_true] at h
  exact (eq_of_beq h.1).trans (of_decide_eq_true (List.all_eq_true.mp evidence v hit))

open CodeBridgeSpec (abort success key registry listed charge compareAccounts transfer payment)

theorem registration (s : Book n) (r : Registration n) :
    Answers (.register (listing s r)) (.listing r) s := by
  apply agree
  unfold listing
  repeat' split
  all_goals simp [valid,ok,spec,CodeBridgeSpec.listing,abort,success,registry,listed,charge,
    compareAccounts,transfer,payment,key,simple,reply,present,test,number,literal,who,account,
    Path.present,Path.action,comparison,bne,Bool.toNat]
  all_goals grind

open CodeBridgeSpec (denied existsRoute proof opening fallback route asset ticket terms positive record
  lock finalize consumed)
open CodeBridgeSelect (outbound inbound)

private theorem left (q : Event → Bool) (op : Nat) (b : Bool) (i j : Nat) (r : Cell) :
    q (.test op (fallback b i j) r) =
      if b then q (.test op (.field i) r) else q (.test op (.lit j) r) := by
  cases b <;> rfl

private theorem right (q : Event → Bool) (op : Nat) (b : Bool) (i j : Nat) (l : Cell) :
    q (.test op l (fallback b i j)) =
      if b then q (.test op l (.field i)) else q (.test op l (.lit j)) := by
  cases b <;> rfl

theorem relay (z : Encoding) (c : Registry n) (p : Controls n) (s : State n) (e : Call n) :
    Answers (select z c p s e) (.relay c e) (z,p,s) := by
  apply agree
  obtain ⟨i,j,q,d⟩ := e
  cases d <;> simp only [select,CodeBridgeSelect.opening,outbound,inbound,Call.outgoing]
  repeat' first | simp only [Option.getD_some,Option.getD_none] | split
  all_goals simp only [valid,spec,denied,abort,success,existsRoute,proof,CodeBridgeSpec.resolved,
    opening,route,asset,ticket,terms,positive,record,lock,finalize,consumed,compareAccounts,
    transfer,payment,key,List.all_append,List.all_cons,List.all_nil,List.nil_append,List.cons_append,List.take_succ_cons,List.take_zero]
  all_goals try simp only [left,right]
  all_goals simp [ok,simple,reply,present,test,number,literal,who,account,Path.present,Path.action,
    Path.home,Path.paused,Path.held,Path.nonce,Path.seen,comparison,bne,Bool.toNat,stored,
    Lean.Grind.beq_eq_decide_eq]
  all_goals simp [stored] at *
  all_goals grind

end SoraSwap.CodeBridgeGuards
