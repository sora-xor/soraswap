/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10OwnerJournal
import SoraSwap.CodeC10OwnerReset

/-! Bind each VM's read port before the browser and synchronous child
loaders run. Afterwards check the ordinary owner for the root and every
child, including invocations without asset operations. -/
namespace SoraSwap.CodeC10OwnerTree
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestTree (Tree)
open CodeC10ChildTree (Env Output Choice Linked Complete)
open CodeC10OwnerPort (guarded Limited)
open CodeC10OwnerOutput (Cleared)
open CodeC10OwnerReset (reset cleared)
open CodeC10OwnerMachine (layout Limits)
open CodeC10OwnerJournal (done Verified)
open CodeC10ArgumentBrowser (Seed)
open CodeC10DeliveryOutput (Internal)
open CodeC10GuestIsolation (Same Children)

abbrev Policy := String → Limits

def seed (policy : Policy) (e : Seed) : Seed :=
  {e with ctx := guarded (layout (policy e.source.name) e.ctx) e.ctx, mem := reset e.mem}

def wrap (policy : Policy) : List Choice → List Choice
  | [] => []
  | .child addr e sub::rest => .child addr (seed policy e) (wrap policy sub)::wrap policy rest

def Restricted (policy : Policy) (j : Invocation) :=
  Limited (layout (policy j.source.name) j.ctx) j.ctx ∧ Cleared j.mem

inductive Bound (policy : Policy) : List Choice → Prop where
  | nil : Bound policy []
  | cons {addr e sub tail} : Limited (layout (policy e.source.name) e.ctx) e.ctx →
      Cleared e.mem → Bound policy sub → Bound policy tail → Bound policy (.child addr e sub::tail)

def accepted (policy : Policy) (j : Invocation) := (done (policy j.source.name) j).isSome

def children (policy : Policy) : Nat → List Tree → Bool
  | _,[] => true
  | 0,_::_ => false
  | n+1,.node j sub::tail =>
    accepted policy j && children policy n sub && children policy n tail

def check (policy : Policy) (fuel : Nat) (j : Invocation) (out : Output) :=
  accepted policy j && children policy fuel out.children

def Certified (policy : Policy) (j : Invocation) (out : Output) :=
  ∀ k, j = k ∨ Internal k out.children → Verified (policy k.source.name) k ∧ Cleared k.mem

variable {policy : Policy} {j k : Invocation} {env : Env} {vs : List Occurrence}
  {choices : List Choice} {out : Output} {e : Seed} {fuel : Nat} {ts us : List Tree}

theorem wrapped (policy : Policy) : ∀ choices, Bound policy (wrap policy choices) := by
  intro choices
  cases choices with
  | nil => rw [wrap]; exact .nil
  | cons head tail =>
    obtain ⟨_,e,sub⟩ := head
    rw [wrap]
    exact .cons (CodeC10OwnerPort.limited (layout (policy e.source.name) e.ctx) e.ctx)
        (cleared e.mem) (wrapped policy sub) (wrapped policy tail)

theorem selected {n : Nat} {p : IdSyntax.Profile} {chain : UInt16}
    {pop : SignerTimeline.Population} {users : MultiSigner.Directory}
    {s : Ledger.State n} {steps : List (MultiSigner.Step pop n)}
    (go : CodeC10ArgumentSelection.start p chain users (seed policy e) s steps = some j) :
    Restricted policy j := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨_,_,launch⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,_,_,installed,rfl,_⟩ := (CodeC10ArgumentBrowser.started (e := seed policy e) launch).frame
  exact ⟨CodeC10OwnerPort.limited _ _,CodeC10OwnerReset.browser (cleared _) installed⟩

theorem restricted (ok : Linked env j vs choices out) (bound : Bound policy choices)
    (hit : Internal k out.children) : Restricted policy k := by
  induction ok with
  | nil => cases hit
  | write _ _ _ ih => exact ih bound hit
  | call _ edge _ _ _ inner later =>
    cases bound with
    | cons host clean sub tail =>
      cases hit with
      | here =>
        obtain ⟨_,_,_,_,_,_,_,_,_,_,_,start,_⟩ := edge.handoff
        obtain ⟨_,_,install,rfl,_⟩ := start.frame
        exact ⟨host,CodeC10OwnerReset.child clean install⟩
      | nested h => exact inner sub h
      | later h => exact later tail h

theorem internal (go : children policy fuel ts) (hit : Internal k ts) : accepted policy k := by
  induction hit generalizing fuel with
  | here =>
    cases fuel with
    | zero => contradiction
    | succ n => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp go).1).1
  | nested _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp go).1).2
  | later _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n => exact ih (Bool.and_eq_true_iff.mp go).2

theorem certified (root : Restricted policy j)
    (tree : Complete env j (wrap policy choices) out) (ok : check policy fuel j out) :
    Certified policy j out := by
  obtain ⟨_,_,_,linked⟩ := tree
  obtain ⟨one,many⟩ := Bool.and_eq_true_iff.mp ok
  rintro u (rfl|hit)
  · exact ⟨CodeC10OwnerJournal.verified root.1 one,root.2⟩
  · have other := restricted linked (wrapped _ _) hit
    exact ⟨CodeC10OwnerJournal.verified other.1 (internal many hit),other.2⟩

theorem same (eq : Same j k) : accepted policy j = accepted policy k := by
  cases eq with
  | @replace m h =>
    unfold accepted done
    cases init : CodeC10Guest.setup j.ctx j.root j.regs with
    | none => simp only [CodeC10OwnerMachine.result,init,bind,Option.bind_none]
    | some d =>
      have fresh : CodeC10OwnerIsolation.Fresh (layout (policy j.source.name) j.ctx) d j.mem m :=
        fun i _ low away => (h d init).1 i low away
      exact congrArg Option.isSome (CodeC10OwnerIsolation.result_eq init fresh j.steps)

theorem pairs (eq : Children ts us) (fuel : Nat) :
    children policy fuel ts = children policy fuel us := by
  induction eq generalizing fuel with
  | nil => rfl
  | cons equal _ _ inner tail =>
    cases fuel with
    | zero => rfl
    | succ n => rw [children,children,same equal,inner n,tail n]

theorem isolated {other : Output} (root : Same j k) (sub : Children out.children other.children) :
    check policy fuel j out = check policy fuel k other := by
  rw [check,check,same root,pairs sub]

theorem parallel {others : List Choice} (h : CodeC10ChildIsolation.Parallel choices others) :
    CodeC10ChildIsolation.Parallel (wrap policy choices) (wrap policy others) := by
  induction h with
  | nil => rw [wrap]; exact .nil
  | cons ok _ _ sub tail =>
    rw [wrap,wrap]
    exact .cons (CodeC10OwnerReset.related ok) sub tail

end SoraSwap.CodeC10OwnerTree
