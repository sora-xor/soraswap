/- SPDX-License-Identifier: Apache-2.0 -/
import NativeSale
import NativePolicy

/-!
Transaction-local mint caches. Only the map and the last-read slot are
discarded. All live policies survive, including spent and limited grants.
This deliberately leaves other aspects of the execution context fixed.
-/
namespace SoraSwap.NativeRestart

open Iroha (AssetDefId LedgerEvent)
open Iroha.Isi.Asset.Numeric.MintCache (empty_coherent)
open NativeProgram (Store Receipt Step Call Executes committed mints mintAt)
open NativeDirect (Row History segments)
open NativeEffects (trace principal)
open NativeSale (Spent)
open NativeScale (Layout)
open NativePolicy (Aligned)

def reset (w : Store) : Store :=
  {w with numeric := {w.numeric with fam := {w.numeric.fam with
    mintCache := fun _ => none
    lastMint := none}}}

theorem fresh (w : Store) : (reset w).consistent :=
  empty_coherent _ (fun _ => rfl) rfl

/-- Failed batches return the complete original store, including the
    caller's cache. The next attempt always starts with an empty cache. -/
def schedule (w : Store) : List (List Call) → List Receipt × Store
  | [] => ([],w)
  | cs :: txs =>
    match NativeProgram.run (reset w) cs with
    | .error e =>
      let tail := schedule w txs
      (⟨some e,[]⟩ :: tail.1,tail.2)
    | .ok u =>
      let tail := schedule u txs
      (⟨none,cs⟩ :: tail.1,tail.2)

/-- Boundary steps have no ledger writes and cannot insert an
    independent authorization, ledger, or numeric family. -/
inductive Chain : Store → List Call → List Row → Store → Prop
  | empty (w) : Chain w [] [] w
  | boundary {w cs rs v} (tail : Chain (reset w) cs rs v) : Chain w cs rs v
  | cons {w u v c r cs rs} (first : Step w c r u) (tail : Chain u cs rs v) :
      Chain w (c :: cs) (r :: rs) v

variable {w u v : Store} {cs ts : List Call} {r : Row} {rs ss : List Row}
  {txs : List (List Call)} {out : List Receipt} {d : AssetDefId} {spec : Iroha.NumericSpec}

theorem Chain.prepend (first : Executes w cs rs u) (tail : Chain u ts ss v) :
    Chain w (cs ++ ts) (rs ++ ss) v := by
  induction first with
  | empty => exact tail
  | cons h _ ih => exact .cons h (ih tail)

theorem project (execution : schedule w txs = (out,v)) :
    out.length = txs.length ∧ ∃ rs, Chain w (committed out) rs v := by
  induction txs generalizing w out with
  | nil => cases execution; exact ⟨rfl,[],.empty _⟩
  | cons cs txs ih =>
    rw [schedule] at execution
    cases ok : NativeProgram.run (reset w) cs with
    | error e =>
      rw [ok] at execution
      cases rest : schedule w txs with
      | mk more last =>
        simp only [rest,Prod.mk.injEq] at execution
        obtain ⟨rfl,rfl⟩ := execution
        obtain ⟨size,rows,tail⟩ := ih rest
        exact ⟨congrArg Nat.succ size,rows,tail⟩
    | ok u =>
      rw [ok] at execution
      cases rest : schedule u txs with
      | mk more last =>
        simp only [rest,Prod.mk.injEq] at execution
        obtain ⟨rfl,rfl⟩ := execution
        obtain ⟨size,rows,tail⟩ := ih rest
        obtain ⟨here,first⟩ := NativeProgram.project (fresh w) ok
        exact ⟨congrArg Nat.succ size,here ++ rows,.boundary (tail.prepend first)⟩

theorem Chain.history (h : Chain w cs rs v) : History w.numeric.ledger rs v.numeric.ledger := by
  induction h with
  | empty => exact .empty _
  | boundary _ ih => exact ih
  | cons first _ ih => exact .cons first.issued ih

theorem Chain.cut (h : Chain w cs rs v) {left right} (split : rs = left ++ r :: right) :
    ∃ pre c post x y, cs = pre ++ c :: post ∧ Chain w pre left x ∧
      Step x c r y ∧ Chain y post right v := by
  induction h generalizing left with
  | empty => simp at split
  | boundary _ ih =>
    obtain ⟨pre,c,post,x,y,order,first,here,tail⟩ := ih split
    exact ⟨pre,c,post,x,y,order,.boundary first,here,tail⟩
  | cons first last ih =>
    cases left with
    | nil =>
      cases split
      exact ⟨[],_,_,_,_,rfl,.empty _,first,last⟩
    | cons next left =>
      obtain ⟨rfl,rest⟩ := List.cons.inj split
      obtain ⟨pre,c,post,x,y,order,before,here,tail⟩ := ih rest
      subst_vars
      exact ⟨_ :: pre,c,post,x,y,rfl,.cons first before,here,tail⟩

theorem Chain.budget (h : Chain w cs rs v) (known : w.numeric.ledger.spec d = some spec) :
    (v.left d).map (· + mints d rs) = w.left d := by
  induction h with
  | empty => simp [mints,NativeWallet.volume,trace,segments]
  | boundary _ ih => exact ih known
  | @cons w u v c r cs rs first tail ih =>
    have step := first.count known
    specialize ih (first.fixed known)
    have head : mints d (r :: rs) = mintAt d r.segment.operation + mints d rs := by
      have one := (Executes.cons first (.empty _)).full d
      have firstOnly : mints d [r] = mintAt d r.segment.operation := by
        simpa [principal,segments,NativeWallet.volume] using one
      rw [← firstOnly]
      simp [mints,trace,segments,NativeWallet.volume]
    rw [head,← step,← ih]
    cases v.left d <;> simp [Nat.add_comm,Nat.add_left_comm]

theorem Chain.granted (h : Chain w cs rs v) {left right} (split : rs = left ++ r :: right)
    (installed : r.segment.operation = .define d spec) :
    ∃ pre c post x y, cs = pre ++ c :: post ∧ Chain w pre left x ∧
      Step x c r y ∧ Chain y post right v ∧
      (v.left d).map (· + mints d right) = c.capacity := by
  obtain ⟨pre,c,post,x,y,order,before,here,tail⟩ := h.cut split
  exact ⟨_,_,_,_,_,order,before,here,tail,
    (tail.budget (here.fresh d spec installed).2).trans (here.granted installed)⟩

theorem Chain.closed (h : Chain w cs rs v) (spent : Spent d w) :
    Spent d v ∧ ∀ k q, LedgerEvent.mint k q ∈ trace (segments rs) → k.definition ≠ d := by
  have eq := h.budget spent.1
  rw [show w.left d = some 0 from by rw [Store.left,spent.2]; rfl] at eq
  cases rest : v.left d <;> rw [rest] at eq
  · contradiction
  obtain ⟨zero,count⟩ := Nat.add_eq_zero_iff.mp (Option.some.inj eq)
  refine ⟨⟨Native.specification_fixed h.history.segmented.toBatch spent.1,?_⟩,?_⟩
  · rw [zero,Store.left] at rest
    cases policy : v.numeric.fam.mintability d <;> rw [policy] at rest <;> cases rest <;> rfl
  · intro k q mem same
    obtain ⟨before,after,split⟩ := List.append_of_mem mem
    simp [mints,NativeWallet.volume,split,mintAt,same] at count

theorem Chain.aligned {n} {m : Layout n} {s t : Ledger.State n} {ops : List (Ledger.Op n)}
    {auth : Ledger.Admit n} (h : Chain w cs rs v) (start : Aligned m s w)
    (application : Ledger.run auth s ops = some t) (standard : cs.all Call.standard = true)
    (ordered : ops.map m.event = principal (segments rs)) : Aligned m t v := by
  induction h generalizing s ops with
  | empty =>
    cases ops with
    | nil => cases application; exact start
    | cons => contradiction
  | boundary _ ih => exact ih start application standard ordered
  | cons first _ ih =>
    cases ops with
    | nil => contradiction
    | cons op ops =>
      obtain ⟨x,accepted,rest⟩ := Option.bind_eq_some_iff.mp application
      obtain ⟨head,more⟩ := List.cons.inj ordered
      obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp standard
      exact ih (NativePolicy.align start accepted first here head) rest later more

theorem spent_after_sale {n : Nat} {m : Layout n} {c : SaleIssuance.Terms n}
    (sale : NativeSale.Issued m c w cs rs u) (execution : schedule u txs = (out,v)) :
    Spent (m.id c.token) v ∧ ∃ rows, Chain u (committed out) rows v ∧
      ∀ k q, LedgerEvent.mint k q ∈ trace (segments rows) → k.definition ≠ m.id c.token := by
  obtain ⟨_,rows,actual⟩ := project execution
  have later := actual.closed sale.spent
  exact ⟨later.1,rows,actual,later.2⟩

open NativeProgramExample (opening created register issue pay destroy)
open NativeFunding (payer)

/-- Split issuance across transactions. A second mint fails both before
    and after a successful transfer and full burn, with no cached result. -/
def exampleBatches := [[register 1],[issue],[issue],[pay,destroy],[issue]]

set_option maxRecDepth 8192 in
theorem example_execution :
    let result := schedule opening exampleBatches
    result.1.map Receipt.error = [none,none,some .policy,none,some .policy] ∧
    result.2.left payer.definition = some 0 ∧
    result.2.numeric.ledger.supply payer.definition = 0 := by
  have reg : NativeProgram.run (reset opening) [register 1] = .ok (created 1) := by
    have first := NativeProgramExample.registered (word := 1) (p := .once) rfl
    exact (Executes.cons first (.empty _)).ok
  simp only [exampleBatches,schedule,reg]
  decide +kernel

open NativeOwnerRules (Encoding)
open NativePolicy (audit words)
open MultiSigner (Directory invocations)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n)
    (steps : List (MultiSigner.Step p n)) (allow : EffectAudit.Permits n)
    (chain : UInt16) (enc : Encoding) (protect : Iroha.AccountId → Bool)
    (m : Layout n) (w : Store) (txs : List (List Call)) (out : List Receipt) (v : Store),
    AssetTrace.Mapped entries (invocations steps) → NativeScale.Matches m s w.numeric.ledger →
    Aligned m s w → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations steps)) →
    schedule w txs = (out,v) →
    let cs := committed out
    (∃ rows, Chain w cs rows v) ∧
    ∀ rows, Chain w cs rows v →
      audit p users s (inputs steps) allow chain enc protect m w.numeric.ledger rows (words cs) = true →
      (∃ f, NativeExact.Exact m s steps w.numeric.ledger f (segments rows) v.numeric.ledger) ∧
      Aligned m (MultiSigner.ledger s steps) v ∧
      ∀ left r right, rows = left ++ r :: right →
        ∃ pre c post x y, cs = pre ++ c :: post ∧ Chain w pre left x ∧
          Step x c r y ∧ Chain y post right v ∧
          ∀ key, 0 < NativeWallet.paid key r.segment.operation → protect key.account = true →
            NativeDirect.Bound users s steps allow chain enc m left r right x.numeric.ledger key ∧
            c.actor = key.account

theorem verified {entries : List Entry} (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s steps allow chain enc protect m w txs out v mapped start policies safe room execution
  refine ⟨(project execution).2,?_⟩
  intro rows exec pass
  obtain ⟨valid,direct⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨actors,accepted⟩ := Bool.and_eq_true_iff.mp direct
  obtain ⟨f,report,closing⟩ := NativeExact.verified approved users s steps allow chain enc protect m
    w.numeric.ledger (segments rows) v.numeric.ledger mapped start safe room exec.history.segmented accepted
  have replay := AssetReplay.reconstruct s (invocations steps)
  refine ⟨⟨f,closing⟩,exec.aligned policies replay (NativePolicy.standard valid) report.ordered,?_⟩
  intro left r right split
  obtain ⟨pre,c,post,x,y,order,first,here,last⟩ := exec.cut split
  obtain ⟨l,_,before,_,_,bound⟩ := NativeDirect.bound report actors exec.history split
  have eq : l = x.numeric.ledger := Except.ok.inj
    (before.segmented.replayed.symm.trans first.history.segmented.replayed)
  subst l
  refine ⟨pre,c,post,x,y,order,first,here,last,?_⟩
  intro key pos guarded
  have signed := bound key pos guarded
  exact ⟨signed,here.actor.symm.trans signed.1⟩

end SoraSwap.NativeRestart
