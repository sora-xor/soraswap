/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Conservation

/-!
Count successful mint instructions across calls. The number of uses
remains distinct from the amount issued. A new definition cannot reset
its budget at a receipt boundary.
-/
namespace SoraSwap.NativeC10Issuance
open CodeC10Policy (Loaded)
open NativeC10Consent (Users)
open NativeProgram (Store)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open PostedHistory (Batch)
open MultiSigner (Step)
open SignerTimeline (Population)
open CodeC10Privacy (Packet)
open SigningFiles (Bytes)
open NativePosting (Tagged full)
open NativeC10History (Span)
open NativeC10Series (entries)
open NativeC10Settlement (tagged)
open NativeWallet (volume)
open Iroha (LedgerEvent)

variable {n : Nat} {files : List Loaded} {codes : List Nat} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {users : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
open NativeProgram (Executes Call mintAt)
open NativeDirect (segments)
open NativeEffects (principal)
open Iroha (AssetDefId NumericSpec)

variable {d : AssetDefId} {spec : NumericSpec} {before after : List LedgerEvent}

theorem executes (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    : ∃ cs rs, Executes w cs rs v ∧ cs.all Call.standard = true ∧
      tagged rs = ts ∧ principal (segments rs) = entries m bs := by
  induction runs with
  | nil => exact ⟨[],[],.empty _,rfl,rfl,rfl⟩
  | @cons _ _ _ _ _ _ _ _ _ r _ _ _ _ _ cs rs _ call _ _ _ _ _ _ record _ _ ih =>
    obtain ⟨more,rows,last,standard,order,items⟩ := ih
    have one := record.receipt.native.history.all
    refine ⟨cs ++ more,rs ++ rows,one.executed.append last,?_,?_,?_⟩
    · rw [List.all_append,one.exact.2.1,standard]; rfl
    · rw [← order]
      simp only [tagged,NativePosting.mark,segments,List.map_append,List.flatMap_append]
    · have first := record.receipt.native.history.endState.ordered
      rw [tagged,NativePosting.selected_mark,record.receipt.browser.operations] at first
      rw [entries,List.flatMap_cons,List.map_append]
      simp only [segments,principal,List.map_append] at first items ⊢
      rw [first,items]; rfl

theorem existing (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (registered : w.numeric.ledger.spec d = some spec) :
    (v.left d).map (· + volume (mintAt d) (full ts)) = w.left d ∧
    volume (mintAt d) (full ts) = volume (mintAt d) (entries m bs) := by
  obtain ⟨_,rs,all,_,rfl,items⟩ := executes runs
  rw [tagged,NativePosting.full_mark,← items]
  exact ⟨all.budget registered,all.full d⟩

theorem limited (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (registered : w.numeric.ledger.spec d = some spec) {budget : Nat} (cap : w.left d = some budget) :
    ∃ remaining, v.left d = some remaining ∧
      remaining + volume (mintAt d) (full ts) = budget := by
  obtain ⟨_,rs,all,_,rfl,_⟩ := executes runs
  rw [tagged,NativePosting.full_mark]
  exact all.finite registered cap

theorem installed (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (created : entries m bs = before ++ .define d spec :: after) :
    volume (mintAt d) after ≤ 1 ∧
    (volume (mintAt d) after = 1 → v.numeric.fam.mintability d = .never) ∧
    ∃ x y c row, NativeProgram.Step x c row y ∧ row.segment.operation = .define d spec ∧
      x.numeric.ledger.spec d = none ∧ y.numeric.ledger.spec d = some spec ∧
      y.numeric.fam.mintability d = .once := by
  obtain ⟨cs,rs,all,standard,_,items⟩ := executes runs
  have path := items.trans created
  rw [principal,segments,List.map_map] at path
  obtain ⟨left,rest,split,_,tail⟩ := List.map_eq_append_iff.mp path
  obtain ⟨row,right,rfl,op,remaining⟩ := List.map_eq_cons_iff.mp tail
  change row.segment.operation = .define d spec at op
  have native : principal (segments right) = after := by
    rw [principal,segments,List.map_map]
    exact remaining
  obtain ⟨pre,c,post,x,y,calls,_,step,last⟩ := all.cut split
  have count := all.one_use standard split op
  have exactCount := last.full d
  rw [native] at exactCount
  rw [exactCount] at count
  obtain ⟨absent,present⟩ := step.fresh _ _ op
  have checked := List.all_eq_true.mp standard c (by rw [calls]; simp)
  exact ⟨count.1,count.2,x,y,c,row,step,op,absent,present,step.once checked op⟩

end SoraSwap.NativeC10Issuance
