/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCommit
import SoraSwap.AssetReplay

/-!
Connect the signed application's issuance policy to the live numeric
definition, step by step. The absence of a definition is checked by
NativeScale.Matches. No mint grant is inferred from an absent entry.
-/
namespace SoraSwap.NativePolicy

open Iroha (AccountId AssetKey LedgerEvent)
open Iroha.Isi.Asset.Numeric (Mintability consume)
open NativeDirect (Row segments)
open NativeEffects (principal trace)
open NativeProgram (Store Call Executes)
open NativeScale (Layout Matches)
open NativeWallet (paid)
open Native.Principal (Authorized Privileged)
open NativeOwnerRules (Encoding)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open SignerAudit (inputs Input)
open AssetAccess (Entry)

def Represents : Ledger.Policy → Mintability → Prop
  | .once, value => value = .once
  | .unlimited, value => value = .infinitely
  | .closed, value => value = .never
  | .absent, _ => True

def Aligned {n} (m : Layout n) (s : Ledger.State n) (w : Store) : Prop :=
  ∀ a, Represents (s.policy a) (w.numeric.fam.mintability (m.id a))

variable {n : Nat} {m : Layout n} {s t : Ledger.State n} {auth : Ledger.Admit n}
  {o : Ledger.Op n} {w u v : Store} {c : Call} {r : Row} {cs : List Call} {rs : List Row}
  {ops : List (Ledger.Op n)} {key : AssetKey}

/-- Even the charge's authorization and control tables are the ones
    at this precise position, including the effects of preceding calls. -/
theorem charge (h : NativeProgram.Step w c r u) (pos : 0 < paid key r.segment.operation) :
    ∃ k burn, let request : Native.Principal.Charge :=
        ⟨w.numeric,c.actor,k,paid key r.segment.operation,burn⟩
      Authorized key request ∧ Privileged key request := by
  have proof := h.binds
  cases c <;> cases op : r.segment.operation <;> rw [op] at proof pos <;>
    simp only [NativeProgram.Binds] at proof <;> try contradiction
  all_goals try simp [paid] at pos
  case transfer.move a s dst q src t amt =>
    obtain ⟨rfl,_,_,grant,_⟩ := proof
    simp only [paid]
    split at pos
    · rename_i same
      subst key
      simp only [ite_true]
      exact ⟨s,false,grant,Native.Principal.privilege grant⟩
    · contradiction
  case burn.burn a k q src amt =>
    obtain ⟨rfl,route,grant⟩ := proof
    simp only [paid]
    split at pos
    · rename_i same
      subst key
      simp only [ite_true]
      obtain ⟨acc,asset⟩ := Iroha.Isi.Asset.Routing.resolve_preserves_identity route
      have ok : Authorized src ⟨w.numeric,a,k,q,true⟩ :=
        ⟨Nat.ne_of_gt pos,acc.symm,asset.symm,route,grant⟩
      exact ⟨k,true,ok,Native.Principal.privilege ok⟩
    · contradiction

theorem align (start : Aligned m s w) (application : Ledger.step auth s o = some t)
    (h : NativeProgram.Step w c r u) (standard : c.standard = true)
    (eq : m.event o = r.segment.operation) : Aligned m t u := by
  have valid : Ledger.allowed s o.asset o.action = true ∧
      ∀ a, t.policy a = if a = o.asset then Ledger.nextPolicy (s.policy a) o.action else s.policy a := by
    unfold Ledger.step at application
    split at application
    · rename_i grant
      cases application
      exact ⟨(Bool.and_eq_true_iff.mp grant).2, fun _ => rfl⟩
    · contradiction
  intro a
  rw [valid.2 a]
  have rule := h.policy (m.id a)
  rw [← eq] at rule
  by_cases same : a = o.asset
  · subst a
    rw [ite_eq_left rfl]
    specialize start o.asset
    have admit := valid.1
    cases act : o.action with
    | registerOnce =>
      have event : r.segment.operation = .define (m.id o.asset) (m.spec o.asset) := by
        rw [← eq, Layout.event,act]
      exact h.once standard event
    | transfer | burn =>
      simp only [Layout.event,act,NativeProgram.Evolves] at rule
      rw [rule]
      exact start
    | mint i q =>
      simp only [Layout.event,act,NativeProgram.Evolves,m.definition,ite_true] at rule
      simp only [act,Ledger.allowed,decide_eq_true_eq] at admit
      rcases admit.1 with once | unlimited
      · rw [once] at start ⊢
        rw [show w.numeric.fam.mintability (m.id o.asset) = .once from start] at rule
        exact (Except.ok.inj rule).symm
      · rw [unlimited] at start ⊢
        rw [show w.numeric.fam.mintability (m.id o.asset) = .infinitely from start] at rule
        exact (Except.ok.inj rule).symm
  · rw [ite_eq_right same]
    have unchanged : u.numeric.fam.mintability (m.id a) = w.numeric.fam.mintability (m.id a) := by
      cases act : o.action <;>
        simpa only [Layout.event,act,NativeProgram.Evolves,m.definition,m.sameId,
          ite_eq_right (Ne.symm same)] using rule
    rw [unchanged]
    exact start a

theorem aligned (start : Aligned m s w) (application : Ledger.run auth s ops = some t)
    (h : Executes w cs rs v) (standard : cs.all Call.standard = true)
    (ordered : ops.map m.event = principal (segments rs)) : Aligned m t v := by
  induction h generalizing s ops with
  | empty =>
    cases ops with
    | nil => cases application; exact start
    | cons => contradiction
  | @cons w u v c r cs rs first tail ih =>
    cases ops with
    | nil => contradiction
    | cons op ops =>
      obtain ⟨x,accepted,rest⟩ := Option.bind_eq_some_iff.mp application
      obtain ⟨head,more⟩ := List.cons.inj ordered
      obtain ⟨here,later⟩ := Bool.and_eq_true_iff.mp standard
      exact ih (align start accepted first here head) rest later more

variable {p q : Population} {users : Directory} {entries : List Entry}
  {steps : List (Step p n)} {other : List (Step q n)} {allow : EffectAudit.Permits n}
  {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}

/-- Only the two registration words are needed in addition to the
    signed receipt. Never include an entire registry record in the check. -/
def words (cs : List Call) : List (Nat × Nat) :=
  cs.filterMap fun c => match c with
    | .register _ i _ => some (NativeRegistration.specWord i.spec, i.mintability)
    | _ => none

def saleWords (xs : List (Nat × Nat)) := xs.all fun x => decide (x = (29,1))

theorem standard (h : saleWords (words cs) = true) : cs.all Call.standard = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | register a i space =>
      change (decide ((NativeRegistration.specWord i.spec,i.mintability) = (29,1)) &&
        saleWords (words cs)) = true at h
      obtain ⟨both,tail⟩ := Bool.and_eq_true_iff.mp h
      have raw := (Prod.mk.inj (of_decide_eq_true both)).2
      exact Bool.and_eq_true_iff.mpr ⟨by simp only [Call.standard,raw,NativeRegistration.sale.2.1,
        decide_true],ih tail⟩
    | _ => exact Bool.and_eq_true_iff.mpr ⟨rfl,ih h⟩

def audit (p : Population) (users : Directory) (s : Ledger.State n) (seen : List (Input n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (l : Iroha.Ledger) (rs : List Row) (grants : List (Nat × Nat)) : Bool :=
  saleWords grants && NativeDirect.audit p users s seen allow chain enc protect m l rs

theorem independent {ts : List Call}
    (verification : p.verification = q.verification)
    (fields : p.fields = q.fields) (hashes : p.sha = q.sha) (seen : inputs steps = inputs other)
    (ledger : NativeEffectPrivacy.Agree (trace (segments rs)) w.numeric.ledger v.numeric.ledger)
    (same : words cs = words ts) :
    audit p users s (inputs steps) allow chain enc protect m w.numeric.ledger rs (words cs) =
    audit q users s (inputs other) allow chain enc protect m v.numeric.ledger rs (words ts) := by
  rw [audit,audit,same]
  exact congrArg (saleWords (words ts) && ·)
    (NativeDirect.independent verification fields hashes seen ledger)

/-- Every protected charge has a signed release and a privilege on
    the exact handler entry state. The earlier prefix fixes that state. -/
def Attributed (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (v : Store) : Prop :=
  ∀ left r right, rs = left ++ r :: right →
    ∃ pre c post x y, cs = pre ++ c :: post ∧ Executes w pre left x ∧
      NativeProgram.Step x c r y ∧ Executes y post right v ∧
      ∀ key, 0 < paid key r.segment.operation → protect key.account = true →
        NativeDirect.Bound users s steps allow chain enc m left r right x.numeric.ledger key ∧
        c.actor = key.account ∧
        ∃ k burn, let request : Native.Principal.Charge :=
            ⟨x.numeric,c.actor,k,paid key r.segment.operation,burn⟩
          Authorized key request ∧ Privileged key request

structure Result (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (v : Store) : Prop where
  exactLedger : ∃ f, NativeExact.Exact m s steps w.numeric.ledger f (segments rs) v.numeric.ledger
  policies : Aligned m (MultiSigner.ledger s steps) v
  standard : cs.all Call.standard = true
  charged : Attributed users s steps allow chain enc protect m w cs rs v
  once : ∀ left r right d spec, rs = left ++ r :: right → r.segment.operation = .define d spec →
    NativeProgram.mints d right ≤ 1 ∧
    (NativeProgram.mints d right = 1 → v.numeric.fam.mintability d = .never)

def Checked (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (cs : List Call) (rs : List Row) (v : Store),
    AssetTrace.Mapped entries (invocations steps) → Matches m s w.numeric.ledger →
    Aligned m s w → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations steps)) →
    Executes w cs rs v →
    audit p users s (inputs steps) allow chain enc protect m w.numeric.ledger rs (words cs) = true →
    Result users s steps allow chain enc protect m w cs rs v

theorem verified (approved : AssetAccess.approved entries) : Checked entries := by
  intro n p users s steps allow chain enc protect m w cs rs v mapped start policies safe room exec pass
  obtain ⟨valid,direct⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨actors,accepted⟩ := Bool.and_eq_true_iff.mp direct
  obtain ⟨f,report,closing⟩ := NativeExact.verified approved users s steps allow chain enc protect m
    w.numeric.ledger (segments rs) v.numeric.ledger mapped start safe room exec.history.segmented accepted
  have all := standard valid
  have replay := AssetReplay.reconstruct s (invocations steps)
  refine ⟨⟨f,closing⟩,aligned policies replay exec all report.ordered,all,?_,
    fun _ _ _ _ _ split define => exec.one_use all split define⟩
  intro left r right split
  obtain ⟨pre,c,post,x,y,order,first,here,last⟩ := exec.cut split
  obtain ⟨l,_,before,_,_,bound⟩ := NativeDirect.bound report actors exec.history split
  have eq : l = x.numeric.ledger := Except.ok.inj
    (before.segmented.replayed.symm.trans first.history.segmented.replayed)
  subst l
  refine ⟨pre,c,post,x,y,order,first,here,last,?_⟩
  intro key pos guarded
  have signed := bound key pos guarded
  exact ⟨signed,here.actor.symm.trans signed.1,charge here pos⟩


/-- A schedule supplies its own execution witnesses. The signed audit is
    applied to actual successful calls only, in their original order. -/
def Scheduled (entries : List Entry) : Prop :=
  ∀ {n : Nat} {p : Population} (users : Directory) (s : Ledger.State n) (steps : List (Step p n))
    (allow : EffectAudit.Permits n) (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (w : Store) (txs : List (List Call)) (receipts : List NativeProgram.Receipt)
    (v : Store),
    AssetTrace.Mapped entries (invocations steps) → Matches m s w.numeric.ledger →
    Aligned m s w → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations steps)) →
    w.consistent → NativeProgram.schedule w txs = (receipts,v) →
    let cs := NativeProgram.committed receipts
    v.consistent ∧ (∃ rows, Executes w cs rows v) ∧
      ∀ rows, Executes w cs rows v →
        audit p users s (inputs steps) allow chain enc protect m w.numeric.ledger rows (words cs) = true →
        Result users s steps allow chain enc protect m w cs rows v

theorem scheduled (approved : AssetAccess.approved entries) : Scheduled entries := by
  intro n p users s steps allow chain enc protect m w txs receipts v mapped start policies safe room initial out
  obtain ⟨final,rows,exec,_⟩ := NativeProgram.scheduled initial out
  exact ⟨final,⟨rows,exec⟩,fun _ => verified approved users s steps allow chain enc protect m w
    _ _ v mapped start policies safe room⟩

end SoraSwap.NativePolicy
