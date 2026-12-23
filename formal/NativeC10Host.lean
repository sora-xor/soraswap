/- SPDX-License-Identifier: Apache-2.0 -/
import NativeScale
import SoraSwap.CodeC10HostCapture

/-!
Replay the C10 suffix through Iroha's numeric ledger. The translation
below reads the actual retained instructions. Registration contributes
the fixed SALE scale, and each balance key explicitly uses global scope.
Native settlement, authority, fees and definition metadata outside the
numeric event type are separate obligations.
-/
namespace SoraSwap.NativeC10Host
open CodeC10HostQueue (Input State Pricing Effect Instruction project change)
open CodeC10HostBatch (prepared)
open CodeC10HostLimits (suffix)
open CodeC10Queue (Catalog Valid)
open CodeC10Exposure (Checked Run Literals ops)
open NativeScale (Layout Matches Ready)
open LedgerScale (Safe FitsTrace Budget)
open Iroha (LedgerEvent)

variable {n : Nat}

def key (m : Layout n) (a : Ledger.Asset) (i : Fin n) : Iroha.AssetKey :=
  { m.key a i with scope := .global }

def event (m : Layout n) : Instruction n → Option LedgerEvent
  | .register a _ => some (.define (m.id a) ⟨some 28⟩)
  | .mint a i q => some (.mint (key m a i) q)
  | .burn a i q => some (.burn (key m a i) q)
  | .move a i j q .global => some (.move (key m a i) (key m a j) q)
  | _ => none

def consistent (m : Layout n) : Instruction n → Prop
  | .register a _ => m.spec a = ⟨some 28⟩
  | .mint a i _ | .burn a i _ => (m.key a i).scope = .global
  | .move a i j _ .global => (m.key a i).scope = .global ∧ (m.key a j).scope = .global
  | _ => False

def translate (m : Layout n) (es : List (Effect n)) :=
  es.mapM fun e => event m e.instruction

variable {m : Layout n} {es : List (Effect n)} {i : Instruction n} {os : List (Ledger.Op n)}
  {opening : Ledger.State n} {final : Ledger.State n} {l : Iroha.Ledger}

theorem global {a : Ledger.Asset} {j : Fin n} (h : (m.key a j).scope = .global) :
    key m a j = m.key a j := by
  unfold key
  rw [← h]

theorem one (ok : consistent m i) : event m i = (project i).map m.event := by
  cases i with
  | register => simp only [consistent] at ok; simp [event,project,NativeScale.Layout.event,ok]
  | mint | burn =>
    simp only [consistent] at ok
    simp [event,project,NativeScale.Layout.event,global ok]
  | move a x y q scope =>
    cases scope with
    | global =>
      simp only [consistent] at ok
      simp [event,project,NativeScale.Layout.event,global ok.1,global ok.2]
    | dataspace => contradiction
  | define | remove | other => contradiction

theorem ordered (valid : ∀ e ∈ es, consistent m e.instruction)
    (log : (es.mapM fun e => project e.instruction) = some os) :
    translate m es = some (os.map m.event) := by
  induction es generalizing os with
  | nil => cases log; rfl
  | cons e es ih =>
    simp [List.mapM_cons,Option.bind_eq_some_iff] at log
    obtain ⟨o,head,tail,more,rfl⟩ := log
    have rest := ih (fun row h => valid _ (List.mem_cons_of_mem _ h)) more
    unfold translate at rest ⊢
    simp only [List.mapM_cons,one (valid _ List.mem_cons_self),head,rest]
    rfl

theorem native (valid : ∀ e ∈ es, consistent m e.instruction)
    (log : (es.mapM fun e => project e.instruction) = some os)
    (posted : CodePublicLog.replay opening os = some final)
    (prior : Matches m opening l) (safe : Safe m.scale opening)
    (ready : ∀ o ∈ os, Ready m l o)
    (capacity : FitsTrace m.scale (fun _ _ => true) opening os) :
    translate m es = some (os.map m.event) ∧
    ∃ v, Iroha.replay (os.map m.event) l = .ok v ∧ Matches m final v ∧ v.account = l.account := by
  exact ⟨ordered valid log,NativeScale.batch prior safe ready
    ((LedgerScale.checked_run safe).mpr ⟨posted,capacity⟩)⟩

variable {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n CodeC10HostFrame.Word}
  {xs : List (Input n)} {s t : State n} {gs : List Nat} {fees : Pricing n} {query : Option Catalog}

theorem replayed (verified : CodeC10HostAudit.Refinement files bundle)
    (h : Checked files bundle names lit r) (calls : xs.map Input.event = r.calls)
    (preparedCalls : prepared r.d.resolve xs) (start : Valid change s.queued)
    (sent : CodeC10HostBatch.run query fees s xs = some (t,gs))
    (valid : ∀ row ∈ suffix s t, consistent m row.instruction)
    (prior : Matches m r.s l) (safe : Safe m.scale r.s)
    (ready : ∀ o ∈ ops r, Ready m l o)
    (capacity : FitsTrace m.scale (fun _ _ => true) r.s (ops r)) :
    translate m (suffix s t) = some ((ops r).map m.event) ∧
    ∃ v, Iroha.replay ((ops r).map m.event) l = .ok v ∧
      Matches m (MultiSigner.ledger r.s r.xs) v ∧ v.account = l.account := by
  obtain ⟨_,proj,post⟩ := verified query fees h calls preparedCalls start
  refine native valid ?_ (CodePublicLog.posted _ _) prior safe ready capacity
  rw [suffix,(post _ _ sent).2.1,List.drop_left]
  exact proj

theorem initialRun {auth : Ledger.Admit n} {tail : List (Ledger.Op n)}
    (run : Ledger.run auth opening (os ++ tail) = some final) :
    ∃ mid, Ledger.run auth opening os = some mid ∧ Ledger.run auth mid tail = some final := by
  induction os generalizing opening with
  | nil => exact ⟨_,rfl,run⟩
  | cons o os ih =>
    obtain ⟨u,first,rest⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨mid,more,last⟩ := ih rest
    exact ⟨mid,Option.bind_eq_some_iff.mpr ⟨u,first,more⟩,last⟩

/-- An intermediate state is reconstructed for every cut in a successful
submission. No assumption of independently accepted public prefixes. -/
theorem atCut (verified : CodeC10HostAudit.Refinement files bundle)
    (h : Checked files bundle names lit r) (calls : xs.map Input.event = r.calls)
    (preparedCalls : prepared r.d.resolve xs) (start : Valid change s.queued)
    (sent : CodeC10HostBatch.run query fees s xs = some (t,gs))
    (valid : ∀ row ∈ suffix s t, consistent m row.instruction)
    (prior : Matches m r.s l) (safe : Safe m.scale r.s)
    (ready : ∀ o ∈ ops r, Ready m l o)
    (capacity : FitsTrace m.scale (fun _ _ => true) r.s (ops r))
    {before after : List (Effect n)} (cut : suffix s t = before ++ after) :
    ∃ left right mid v, ops r = left ++ right ∧
      translate m before = some (left.map m.event) ∧
      translate m after = some (right.map m.event) ∧
      CodePublicLog.replay r.s left = some mid ∧
      CodePublicLog.replay mid right = some (MultiSigner.ledger r.s r.xs) ∧
      Iroha.replay (left.map m.event) l = .ok v ∧ Matches m mid v ∧ v.account = l.account := by
  obtain ⟨_,proj,post⟩ := verified query fees h calls preparedCalls start
  have joined : ((before ++ after).mapM fun row => project row.instruction) = some (ops r) := by
    rw [← cut,suffix,(post _ _ sent).2.1,List.drop_left]
    exact proj
  simp [List.mapM_append,Option.bind_eq_some_iff] at joined
  obtain ⟨left,first,right,last,split⟩ := joined
  have full := (LedgerScale.checked_run safe).mpr
    (show Ledger.run (fun _ _ => true) r.s (ops r) = some (MultiSigner.ledger r.s r.xs) ∧
       FitsTrace m.scale (fun _ _ => true) r.s (ops r) from ⟨CodePublicLog.posted _ _,capacity⟩)
  have raw : CodePublicLog.replay r.s (ops r) = some (MultiSigner.ledger r.s r.xs) :=
    CodePublicLog.posted _ _
  rw [← split] at full raw ready
  obtain ⟨mid,segment,_⟩ := initialRun full
  obtain ⟨u,head,tail⟩ := initialRun raw
  have same := ((LedgerScale.checked_run safe).mp segment).1
  cases Option.some.inj (same.symm.trans head)
  obtain ⟨v,step,ends,accounts⟩ := NativeScale.batch prior safe
    (fun o mem => ready _ (List.mem_append_left _ mem)) segment
  rw [cut] at valid
  exact ⟨left,right,mid,v,split.symm,ordered (fun e mem => valid _ (List.mem_append_left _ mem)) first,
    ordered (fun e mem => valid _ (List.mem_append_right _ mem)) last,head,tail,step,ends,accounts⟩

namespace Example

def layout : Layout 2 where
  id a := ⟨a⟩
  key a i := ⟨⟨i.val⟩,⟨a⟩,.global⟩
  spec _ := ⟨some 28⟩
  definition _ _ := rfl
  distinct eq := congrArg Iroha.AssetDefId.id eq
  separated eq := Fin.ext (congrArg (fun k : Iroha.AssetKey => k.account.id) eq)

def initial : Iroha.Ledger :=
  ⟨fun _ => none,fun _ => none,fun _ => 0,fun a => decide (a.id < 2)⟩

def observed (rows : List (Instruction 2)) := do
  let events ← translate layout (rows.map fun i => ⟨⟨5,none,none⟩,i⟩)
  let ledger ← (Iroha.replay events initial).toOption
  return (ledger.spec (layout.id 7),ledger.supply (layout.id 7),
    ledger.bal (key layout 7 0),ledger.bal (key layout 7 1))

def exampleRows : List (Instruction 2) :=
  [.register 7 "market",.mint 7 0 17,.move 7 0 1 11 .global,.burn 7 1 2]

theorem settled : observed exampleRows = some (some ⟨some 28⟩,15,some 6,some 9) := by
  decide +kernel

theorem refused :
    observed (exampleRows ++ [.move 7 0 1 1 (.dataspace 0)]) = none ∧
    observed (exampleRows ++ [.burn 7 1 10]) = none ∧
    observed (exampleRows ++ [.remove 7]) = none ∧
    observed (exampleRows ++ [.move 7 0 1 7 .global]) = none := by
  decide +kernel

end Example

end SoraSwap.NativeC10Host
