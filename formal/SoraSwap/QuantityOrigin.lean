/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityLink

/-! Starting from an arbitrary authenticated original, recover the
preceding browser delivery and actual successful invocation. Repeated
payments remain distinguishable by execution identity and ordinal. -/
namespace SoraSwap.QuantityOrigin
open StateRoot (Bytes)
open KeyedReceipt (Pin)
open KeyedWorld (World)
open QuantityCoverage (Authority Evidence Verified Joint)
open MultiSigner (Step Directory Call ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open Ledger (State)
open AssetEmission (Rules)
open EventIdentity (Index)
open EffectAudit (Permits batches)
open QuantitySource (Entry)

variable {n : Nat} {pop : Population} {s : State n} {xs : List (Step pop n)}
  {i j : Nat} {x : Call n}

def Occurs (s : State n) (xs : List (Step pop n)) (i : Nat) (x : Call n) :=
  ∃ l tail t, xs = l ++ .invoke x :: tail ∧ (batches s (inputs l)).length = i ∧
    Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧ x.inv.ops ≠ []

theorem prepend (h : Step pop n)
    (seen : Occurs (ledger s [h]) xs i x) :
    Occurs s (h :: xs) ((batches s (inputs [h])).length + i) x := by
  obtain ⟨l,tail,t,part,idx,ran,active⟩ := seen
  refine ⟨[h] ++ l,tail,t,by simp [part],?_,?_,active⟩
  · rw [EffectAudit.append,List.length_append,idx]
  · cases h <;> exact ran

theorem occurrence (hit : (batches s (inputs xs))[i]? = some x) : Occurs s xs i x := by
  induction xs generalizing s i with
  | nil => simp [inputs,batches] at hit
  | cons h rest ih =>
    have eq : batches s (inputs (h :: rest)) =
        batches s (inputs [h]) ++ batches (ledger s [h]) (inputs rest) :=
      EffectAudit.append s [h] rest
    rw [eq] at hit
    by_cases prior : i < (batches s (inputs [h])).length
    · rw [List.getElem?_append_left prior] at hit
      cases h with
      | observe evt =>
        cases evt with
        | send k e => cases e <;> contradiction
        | _ => contradiction
      | invoke y =>
        change (batches s [.invoke y])[i]? = some x at hit
        simp only [batches] at hit
        split at hit
        · simp at hit
        · rename_i t ran
          split at hit
          · simp at hit
          · rename_i active
            cases i with
            | zero =>
              cases Option.some.inj hit
              exact ⟨[],rest,t,rfl,rfl,ran,by simpa using active⟩
            | succ i => simp at hit
    · rw [List.getElem?_append_right (Nat.le_of_not_lt prior)] at hit
      have more := prepend h (s := s) (ih hit)
      rwa [Nat.add_sub_of_le (Nat.le_of_not_lt prior)] at more

variable {auth : Authority} {pin : Pin} {entries : List AssetAccess.Entry} {users : Directory}
  {r : Rules n} {d : Index n} {derive : CredentialBinding.Derive} {allow : Permits n}
  {plans : QuantitySource.Directory} {e : Evidence} {u v : World} {actual : List Bytes}
  {y : Entry} {raw : QuantityFact.Fact Bytes}

theorem recover (pass : Verified auth pin entries users r d derive s xs allow plans e u v actual)
    (atCall : e.source[i]? = some y) (atEffect : y.effects[j]? = some raw) :
    ∃ l x tail t p k req left o right a z fact,
      xs = l ++ .invoke x :: tail ∧ (batches s (inputs l)).length = i ∧
      Ledger.run x.inv.auth (ledger s l) x.inv.ops = some t ∧
      Joint auth e pin pop.fields i x y ∧
      KeyedJournal.Posted (e.transactions.source auth.toAuthority) pin e.cut e.transactions.records
        derive s l x allow ∧
      x.tag = some (k,req) ∧ allow k req.val = some x.inv.ops ∧ plans k req.val = some p ∧
      SpendAudit.Origin k l req ∧
      x.inv.ops = left ++ o :: right ∧ QuantityTape.count left = j ∧
      Ledger.run x.inv.auth (ledger s l) left = some a ∧ Ledger.step x.inv.auth a o = some z ∧
      QuantityTape.Paid r.keys e.tokens p y a z o j raw fact := by
  obtain ⟨w,_,call,_,_⟩ := QuantityChain.all pass.chain atCall
  obtain ⟨l,tail,t,part,idx,ran,active⟩ := occurrence call
  obtain ⟨_,_,p,source,approved,tape⟩ := QuantityChain.atCall pass.chain part ran active
  rw [idx] at source
  cases Option.some.inj (source.symm.trans atCall)
  obtain ⟨k,req,tag,permit,origin,_⟩ := pass.events.signed.origin _ _ _ _ part ran active
  obtain ⟨left,o,right,a,z,f,ops,_,pos,prior,step,paid⟩ := QuantityTape.covered tape atEffect
  exact ⟨l,w,tail,t,p,k,req,left,o,right,a,z,f,part,idx,ran,pass.joint i w _ call atCall,
    pass.events.confirmed _ _ _ _ part ran active,tag,permit,
    by simpa only [QuantitySource.approved,tag,Option.bind_some] using approved,
    origin,ops,pos,prior,step,paid⟩

theorem ordinal (pass : Verified auth pin entries users r d derive s xs allow plans e u v actual)
    (atCall : e.source[i]? = some y) (atEffect : y.effects[j]? = some raw) :
    raw.ordinal = j := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,paid⟩ :=
    QuantityCoverage.original pass atCall atEffect
  exact paid.ordinal

theorem unique (pass : Verified auth pin entries users r d derive s xs allow plans e u v actual)
    {k l : Nat} {w : Entry} {other : QuantityFact.Fact Bytes}
    (first : e.source[i]? = some y) (one : y.effects[j]? = some raw)
    (second : e.source[k]? = some w) (two : w.effects[l]? = some other)
    (identity : y.identity = w.identity) (same : raw.ordinal = other.ordinal) :
    i = k ∧ j = l ∧ y = w ∧ raw = other := by
  have a : (e.source.map Entry.identity)[i]? = some y.identity := by
    rw [List.getElem?_map,first]; rfl
  have b : (e.source.map Entry.identity)[k]? = some w.identity := by
    rw [List.getElem?_map,second]; rfl
  obtain ⟨_,ha⟩ := List.getElem?_eq_some_iff.mp a
  obtain ⟨_,hb⟩ := List.getElem?_eq_some_iff.mp b
  have index := (pass.order.unique.getElem_inj).mp (ha.trans (identity.trans hb.symm))
  have pos := (ordinal pass first one).symm.trans (same.trans (ordinal pass second two))
  subst k l
  cases Option.some.inj (first.symm.trans second)
  exact ⟨rfl,rfl,rfl,Option.some.inj (one.symm.trans two)⟩

end SoraSwap.QuantityOrigin
