/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10DlmmRead

/-! Keep each native approval with its own policy, run and returned
value. Carry the agreed principal ledger to the next batch. -/
namespace SoraSwap.NativeC10DlmmHistory
open NativeC10WriterHistory (Linked)
open NativeC10DlmmRead (readOne replay observed)
open NativeC10Stream (Row Receipt)
open NativeC10ReceiptOutput (Released Plan)
open CodeC10ReturnAccess (Source)
open CodeC10HubReturn (Returned)
open CodeC10Exposure (Run ops)
open CodeC10HostFrame (Word)
open CodeC10Policy (Loaded)
open CodeC10Privacy (Packet)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open PostedHistory (Batch batch lookup)
open MultiSigner (Call Step ledger)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open LiquidityPosted (Manager State Ready)
open DlmmPayment (Paid)
open DlmmReturn (Notice)
open DlmmSeries (Chain)
open DlmmRules (Trade)

variable {n : Nat} {files : List Loaded} {codes : List Nat} {entries : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {protect : Users} {strict : Bool} {network : Bytes} {p : Population}
  {w v : Store} {steps : List (Step p n)} {ts : List Tagged}
  {bs : List (Batch n)} {ps : List Packet} {rows : List Row} {sources : List Source}
  {c : Manager n} {s u z : State n} {rs : List (Notice n)} {a : Row} {b : Batch n}
  {src : Source} {r : Notice n}

structure Entry (c : Manager n) (s u : State n) (b : Batch n) (a : Row) (src : Source)
    (r : Notice n) : Prop where
  route : a.call.1.source.name = r.ticket.root
  owner : a.call.1.image.file.owner = r.ticket.contract
  returned : Returned a.codec src a.call.1 r.result
  positive : 0 < r.result
  active : b.ops ≠ []
  witness : ∃ tr, Receipt a tr r.ticket
  record : ∃ (run : Run n Word) (call : Call n) (plan : Plan n), ∃ fuel h approval,
    a = ⟨n,a.codec,a.call,run,plan,fuel,h,a.bytes⟩ ∧ b = batch call ∧
    run.s = s.ledger ∧ ledger run.s run.xs = u.ledger ∧ ops run = b.ops ∧
    lookup run.d b = some approval ∧ approval.ticket = r.ticket ∧
    Paid run.d c s u call r ∧ Trade run.d c s u call r

inductive Audit (c : Manager n) :
    State n → List (Batch n) → List Row → List Source → List (Notice n) → State n → Prop
  | nil {start : State n} (ready : Ready c start) : Audit c start [] [] [] [] start
  | cons {s u z : State n} {bs : List (Batch n)} {rows : List Row} {sources : List Source}
      {rs : List (Notice n)} {a : Row} {b : Batch n} {src : Source} {r : Notice n}
      (head : Entry c s u b a src r)
      (tail : Audit c u bs rows sources rs z) :
      Audit c s (b :: bs) (a :: rows) (src :: sources) (r :: rs) z

theorem audited {initial : Ledger.State n}
    (linked : Linked files codes entries table messages enc chain m protect strict network p
      initial w v steps ts bs ps rows)
    (ready : Ready c s) (start : s.ledger = initial)
    (ok : replay c s bs rows sources = some (z,rs)) :
    Audit c s bs rows sources rs z ∧ z.ledger = ledger initial steps := by
  induction linked generalizing s sources rs with
  | nil =>
    cases sources with
    | nil =>
      simp only [replay,NativeC10DlmmRead.readAll,Option.bind_some,DlmmVerify.scan,
        Option.some.injEq,Prod.mk.injEq] at ok
      obtain ⟨rfl,rfl⟩ := ok
      exact ⟨.nil ready,start⟩
    | cons => contradiction
  | @cons ctx hist states i limit d w v last run xs tr caps names lit cs rows' log call a req
      tail rest bs ps rows profile pair plan hub raw fuel record net released state more ih =>
    cases sources with
    | nil => contradiction
    | cons src sources =>
      obtain ⟨o,u,r,rs,first,bill,continueRun,rfl⟩ := NativeC10DlmmRead.cons.mp ok
      obtain ⟨policy,posted,root,owner,returned⟩ := observed first
      have same : run.d = o.policy := by simpa [NativeC10DlmmRead.policy] using policy
      obtain ⟨paid,agree⟩ := DlmmVerify.accepted ready posted bill
      rw [← same] at paid
      have evidence := record.receipt.browser
      have active : call.inv.ops ≠ [] := evidence.operations ▸ evidence.nonempty
      have pay := paid.executed
      rw [start] at pay
      have aligned := SwapPosted.same_run pay evidence.executed
      obtain ⟨matched,close⟩ := ih paid.after aligned continueRun
      obtain ⟨approved,lookup',ticket⟩ := paid.assigned
      cases Option.some.inj (lookup'.symm.trans evidence.approved)
      have wit : Released profile chain pair run tr plan r.ticket raw := ticket ▸ released
      have result : Returned ⟨profile,chain⟩ src pair.1 r.result := agree.2.2 ▸ returned
      rw [SharedSeries.ledger_append]
      exact ⟨.cons ⟨root.symm.trans agree.1,owner.symm.trans agree.2.1,result,
        DlmmRules.positive paid active,active,⟨tr,wit⟩,
        run,call,plan,fuel,hub,_,rfl,rfl,start.symm,aligned.symm,evidence.operations,
        evidence.approved,ticket,paid,DlmmRules.trade paid⟩ matched,close⟩

theorem series (ok : Audit c s bs rows sources rs z) :
    Chain c s bs rs z ∧ rows.length = rs.length ∧ sources.length = rs.length := by
  induction ok with
  | nil ready => exact ⟨.nil ready,rfl,rfl⟩
  | cons entry _ ih =>
    have active := entry.active
    obtain ⟨_,_,_,_,_,_,_,rfl,_,_,_,_,_,paid,_⟩ := entry.record
    exact ⟨.cons paid active ih.1,congrArg Nat.succ ih.2.1,congrArg Nat.succ ih.2.2⟩

theorem indexed (ok : Audit c s bs rows sources rs z) {i : Nat} (hit : rs[i]? = some r) :
    ∃ t u b a src, bs[i]? = some b ∧ rows[i]? = some a ∧ sources[i]? = some src ∧
      Audit c s (bs.take i) (rows.take i) (sources.take i) (rs.take i) t ∧
      Entry c t u b a src r ∧
      Audit c u (bs.drop (i+1)) (rows.drop (i+1)) (sources.drop (i+1)) (rs.drop (i+1)) z := by
  induction ok generalizing i with
  | nil => simp at hit
  | cons entry tail ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,paid,_⟩ := entry.record
      exact ⟨_,_,_,_,_,rfl,rfl,rfl,.nil paid.prior,entry,tail⟩
    | succ j =>
      obtain ⟨_,_,_,_,_,one,two,three,before,row,after⟩ := ih (i := j) hit
      exact ⟨_,_,_,_,_,one,two,three,.cons entry before,row,after⟩

end SoraSwap.NativeC10DlmmHistory
