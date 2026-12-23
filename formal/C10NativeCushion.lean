/- SPDX-License-Identifier: Apache-2.0 -/
import C10NativeLegs

/-! Decide whether a specified native balance ever falls below
the corresponding principal balance, including inside a handler.
Each key requires a single pass over tagged events. -/
namespace NativeCushion
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativePosting (Tagged Reconciled full selected extras auxiliary)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open Iroha (LedgerEvent AssetKey burnedBy)
open NativeWallet (paid received volume)
open Native (debit credit)
open NativeC10Conservation (Closing)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}

open NativeScope (Scope Allowed replayLedger)
variable {g : Scope n} {a : Ledger.Asset} {i : Fin n} {s t : Ledger.State n}
  {l u v : Iroha.Ledger} {key : AssetKey} {e : LedgerEvent}
  {left right : List Tagged} {xs ys : List (Ledger.Op n)}


open NativeLegs (incoming outgoing Movement Cut localState)

def scan (key : AssetKey) : List Tagged → Nat → Nat → Bool
  | [],debits,credits => decide (debits ≤ credits)
  | (principal,e)::es,debits,credits => decide (debits ≤ credits) &&
    if principal then scan key es debits credits else
      scan key es (debits + paid key e) (credits + received key e)

def check (m : Layout n) (g : Scope n) (ts : List Tagged) :=
  g.wallets.all fun (a,i) => scan (m.key a i) ts 0 0

theorem scanned {debits credits : Nat} :
    scan key ts debits credits ↔ ∀ pre post, ts = pre ++ post →
      debits + outgoing key pre ≤ credits + incoming key pre := by
  induction ts generalizing debits credits with
  | nil =>
    simp [scan,outgoing,incoming,extras,volume]
  | cons e ts ih =>
    obtain ⟨flag,e⟩ := e
    rw [scan,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨initial,next⟩ pre post eq
      cases pre with
      | nil => exact initial
      | cons event pre =>
        obtain ⟨rfl,parts⟩ := List.cons.inj eq
        cases flag
        · have le := ih.mp next pre post parts
          simp only [outgoing,incoming,extras,volume,List.filter_cons,Bool.not_false,ite_true,
            List.map_cons,List.sum_cons,Nat.add_assoc] at le ⊢
          exact le
        · exact ih.mp next pre post parts
    · intro safe
      refine ⟨safe [] _ rfl,?_⟩
      cases flag
      · apply ih.mpr
        intro pre post eq
        have le := safe ((false,e)::pre) post (by rw [eq]; rfl)
        simp only [outgoing,incoming,extras,volume,List.filter_cons,Bool.not_false,ite_true,
          List.map_cons,List.sum_cons,Nat.add_assoc] at le ⊢
        exact le
      · apply ih.mpr
        intro pre post eq
        exact safe ((true,e)::pre) post (by rw [eq]; rfl)

theorem checked :
    check layout g ts ↔ ∀ pre post, ts = pre ++ post →
      ∀ a i, (a,i) ∈ g.wallets → outgoing (layout.key a i) pre ≤ incoming (layout.key a i) pre := by
  simp only [check,List.all_eq_true,Prod.forall,scanned,Nat.zero_add]
  exact ⟨fun h pre post eq a i mem => h a i mem pre post eq,
    fun h a i mem pre post eq => h pre post eq a i mem⟩

theorem lower (move : Movement layout s l left) (a : Ledger.Asset) (i : Fin n) :
    s.balance a i ≤ l.amount (layout.key a i) ↔
      outgoing (layout.key a i) left ≤ incoming (layout.key a i) left := by
  have := move.balance a i
  omega

def Covered (layout : Layout n) (g : Scope n) (s : Ledger.State n) (bs : List (Batch n))
    (l : Iroha.Ledger) (ts : List Tagged) :=
  ∀ pre post, ts = pre ++ post → ∀ mid, Iroha.replay (full pre) l = .ok mid →
    ∀ a i, (a,i) ∈ g.wallets → (localState s bs pre).balance a i ≤ mid.amount (layout.key a i)

theorem exact (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows) (active : bs ≠ []) :
    check layout g ts ↔ Covered layout g s bs w.numeric.ledger ts := by
  rw [checked]
  constructor
  · intro good pre post cut mid pass a i hit
    obtain ⟨u,atCut⟩ := NativeLegs.atCut history active cut
    cases Except.ok.inj (atCut.first.replayed.symm.trans pass)
    exact (lower atCut.amounts a i).mpr (good pre post cut a i hit)
  · intro good pre post cut a i hit
    obtain ⟨u,atCut⟩ := NativeLegs.atCut history active cut
    exact (lower atCut.amounts a i).mp (good pre post cut u atCut.first.replayed a i hit)

theorem shortfall (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain
    layout protect strict network p s w endStore steps ts bs ps rows) (active : bs ≠ []) :
    check layout g ts = false ↔ ∃ pre post mid a i, ts = pre ++ post ∧
      Iroha.replay (full pre) w.numeric.ledger = .ok mid ∧ (a,i) ∈ g.wallets ∧
      mid.amount (layout.key a i) < (localState s bs pre).balance a i := by
  rw [Bool.eq_false_iff,ne_eq,exact history active,Covered]
  simp only [Classical.not_forall,Nat.not_le]
  constructor
  · rintro ⟨pre,post,eq,mid,run,a,i,mem,lt⟩
    exact ⟨pre,post,mid,a,i,eq,run,mem,lt⟩
  · rintro ⟨pre,post,mid,a,i,eq,run,mem,lt⟩
    exact ⟨pre,post,eq,mid,run,a,i,mem,lt⟩

open Lean in
run_elab do
  for name in #[`NativeCushion.scanned,
      `NativeCushion.checked,
      `NativeCushion.lower,
      `NativeCushion.exact,
      `NativeCushion.shortfall] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end NativeCushion
