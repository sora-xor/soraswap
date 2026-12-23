/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaViewTrace
import SoraSwap.CodeRwaDirectory

/-!
Decoding actual public results. Accounts in this observation are
represented by their index in the authenticated account space. The
optional window map must implement the directory's effective window.
-/
namespace SoraSwap.CodeRwaRead
open CodeRwaDirectory (Directory Market)
open CodeRwaMachine (Cell)
open CodeRwaViewStep (Case interpret)
open CodePolicy (Loaded)
open Redemption (Ticket)

variable {n m v : Nat}

inductive Query (m v : Nat)
  | main | subject
  | market (k : Fin v)
  | window (k : Fin v)
  | state (i : Fin m)
  | terms (i : Fin m)
  deriving DecidableEq

abbrev Windows (v : Nat) := Fin v → Option Nat

def Accurate (d : Directory n m v) (w : Windows v) :=
  ∀ k, (w k).getD 7200 = ((d.markets k).map (·.window)).getD 7200

def choose (d : Directory n m v) (w : Windows v) : Query m v → Case
  | .main => .main
  | .subject => .subject
  | .market k =>
    let b := (d.markets k).isSome
    .market b b b b
  | .window k => .window (w k).isSome
  | .state i =>
    let b := (d.rows i).isSome
    .state b b b b
  | .terms i =>
    let b := (d.rows i).isSome
    .terms b b b

def lookup (d : Directory n m v) (w : Windows v) : Query m v → Nat → Option Nat
  | .market k,26 => (d.markets k).map (·.price)
  | .market k,28 => (d.markets k).map (·.total)
  | .market k,29 => (d.markets k).map (·.status)
  | .window k,46 => w k
  | .state i,16 => (d.rows i).map (·.2.shares)
  | .state i,10 => (d.rows i).map (·.2.status)
  | .state i,31 | .terms i,31 => (d.rows i).map (·.2.payout)
  | .terms i,33 => (d.rows i).map (·.2.price)
  | .terms i,34 => (d.rows i).map (·.2.deadline)
  | _,_ => none

def resolve (d : Directory n m v) (w : Windows v) (q : Query m v) : Cell → Option Nat
  | .lit 12 => some 1
  | .lit 21 | .lit 22 | .lit 23 => some 0
  | .lit 54 => some 7200
  | .subject => some d.custody.val
  | .field i => lookup d w q i
  | _ => none

def read (f : CodeImage.File) (d : Directory n m v) (w : Windows v) (q : Query m v) := do
  let r ← interpret f (choose d w q)
  r.values.mapM (resolve d w q)

structure MarketData where
  price : Nat
  total : Nat
  status : Nat
  window : Nat

structure Terms where
  shares : Nat
  price : Nat
  payout : Nat
  deadline : Nat
  status : Nat

structure Public (n m v : Nat) where
  custody : Fin n
  markets : Fin v → Option MarketData
  tickets : Fin m → Option Terms

def summarize (r : Ticket n) : Terms :=
  ⟨r.shares,r.price,r.payout,r.deadline,r.status⟩

def publicData (d : Directory n m v) : Public n m v :=
  ⟨d.custody,fun k => (d.markets k).map (fun a => ⟨a.price,a.total,a.status,a.window⟩),
    fun i => (d.rows i).map (fun pair => summarize pair.2)⟩

def answer (u : Public n m v) : Query m v → List Nat
  | .main => [1]
  | .subject => [u.custody.val]
  | .market k =>
    match u.markets k with
    | none => [0,0,0,0]
    | some a => [1,a.price,a.total,a.status]
  | .window k => [((u.markets k).map (·.window)).getD 7200]
  | .state i =>
    match u.tickets i with
    | none => [0,0,0,0]
    | some r => [1,r.shares,r.payout,r.status]
  | .terms i =>
    match u.tickets i with
    | none => [0,0,0]
    | some r => [r.price,r.payout,r.deadline]

theorem exact {x : Loaded} {d : Directory n m v} {w : Windows v}
    (ok : CodeRwaViews.Checked x) (fits : Accurate d w) (q : Query m v) :
    read x.file d w q = some (answer (publicData d) q) := by
  rw [read,CodeRwaViewTrace.image ok]
  cases q with
  | main | subject => rfl
  | market k =>
    cases hit : d.markets k <;>
      simp only [choose,answer,publicData,hit,Option.map_some,Option.map_none,
        CodeRwaViewTrace.spec,Option.bind_eq_bind,Option.bind_some]
    · rfl
    simp [CodeRwaViewTrace.bit,CodeRwaViewTrace.value,resolve,lookup,hit]
  | state i | terms i =>
    cases hit : d.rows i <;>
      simp only [choose,answer,publicData,hit,Option.map_some,Option.map_none,
        CodeRwaViewTrace.spec,Option.bind_eq_bind,Option.bind_some]
    · rfl
    simp [CodeRwaViewTrace.bit,CodeRwaViewTrace.value,resolve,lookup,hit,summarize]
  | window k =>
    have same : answer (publicData d) (.window k) = [(w k).getD 7200] := by
      rw [fits k]
      cases hit : d.markets k <;> simp [answer,publicData,hit]
    rw [same]
    cases hit : w k <;>
      simp [choose,CodeRwaViewTrace.spec,CodeRwaViewTrace.value,resolve,lookup,hit]

end SoraSwap.CodeRwaRead
