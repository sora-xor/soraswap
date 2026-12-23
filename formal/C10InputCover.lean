/- SPDX-License-Identifier: Apache-2.0 -/
import C10InputReceipts
import C10TagCover

/-! Replay an integer from the raw V1 transport through a private read,
spill, partial public replacement and cleanup. Relate the result to the
signed reserve transfer. The budget here is net of non-service charges. -/
namespace InputCover
open SoraSwap
open CodeC10Image (File)
open CodeC10InputSteps (State Command Op run advance plan fee)
open CodeC10InputTransport (Packet width retain)
open CodeC10InputHost (issue cost block)
open CodeC10InputReplay (Capture initial eligible execute)
open CodeC10InputTree (Batch build)
open CodeC10TagMachine (Event)
open CodeC10TagWords (Record events)
open CodeC10TagStage (Stage)
open CodeC10InputRecord (encode tag)
open NumericScalar (Scalar Valid)
open NoritoChecksum (Bytes)
open GuestCover (seed payment ctx)
open ScrubCover (guest)
open TagCover (Small before envelope payload route)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option Elab.async false

/- Each command must supply exactly its recorded effect. After the first
read the ordinary suffix works for every intermediate register file. -/
inductive Matches (rs : Packet) : State → List Command → List Record → Prop where
  | nil {s} : Matches rs s [] []
  | cons {s c cs r records u} : c.charge ≤ s.gas →
      plan rs s (s.gas-c.charge) c.op = some (r,u) →
      (∀ p, Matches rs ⟨p,u,s.gas-c.charge-fee c.op⟩ cs records) →
      Matches rs s (c::cs) (r::records)

theorem replayed {f : File} {rs : Packet} {s : State} {cs : List Command}
    {records : List Record} {es : List Event} {t : Stage}
    (matchPath : Matches rs s cs records)
    (words : events f records = some es)
    (steps : CodeC10TagMachine.run s.stage es = some t) :
    ∃ u gas, run f rs s cs = some ⟨⟨t,u,gas⟩,es⟩ := by
  induction matchPath generalizing es with
  | nil =>
    cases Option.some.inj words
    cases Option.some.inj steps
    exact ⟨_,_,rfl⟩
  | cons funded chosen _ ih =>
    simp only [events,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at words
    obtain ⟨e,ok,tail,decoded,rfl⟩ := words
    rw [CodeC10TagMachine.run] at steps
    obtain ⟨p,step,rest⟩ := Option.bind_eq_some_iff.mp steps
    obtain ⟨u,g,h⟩ := ih p decoded rest
    refine ⟨u,g,?_⟩
    simp only [run,advance,Nat.not_lt.mpr funded,ite_false,chosen,ok,step,h,bind,pure,Option.bind_some]

def path : List Command :=
  [⟨.input 0x600000fd 1,0⟩,⟨.data 0x3157c000 2,0⟩,⟨.data 0x30f7c000 0,0⟩,
   ⟨.publish (TagCover.heap seed.mem) 2,0⟩,⟨.publish (TagCover.stack seed.mem) 2,0⟩,
   ⟨.data 0x20f80000 0,0⟩,⟨.data 0x20500000 0,0⟩]

def capture (f : File) (raw : Bytes) (rows gas : Nat) : Capture :=
  ⟨f,before seed.mem rows,[raw],0x10000,gas,path⟩

def batch (f : File) (raw : Bytes) (rows gas : Nat) : Batch :=
  ⟨⟨.privateRun (capture f raw rows gas),seed,true⟩,[]⟩

variable {x y : Scalar} {gas : Nat} (f : File)

theorem grant (a : Small x) (rows : Nat) (funds : cost ≤ gas) :
    issue [encode x] (before seed.mem rows) 0x10000 gas =
      some ⟨x,envelope (payload x),0x10058⟩ := by
  apply CodeC10InputHost.requested.mpr
  refine ⟨rfl,funds,rfl,?_,a.1,?_,?_,?_⟩
  · simp only [a.2.1]; rfl
  · simp only [block,width,TagCover.bytes84 a]; rfl
  · simp only [CodeC10InputHost.next,width,TagCover.bytes84 a]; rfl
  · change 0x10058 ≤ (0x50000 : Nat)
    decide

theorem matchesPath (a : Small x) (rows : Nat) (funds : cost ≤ gas) :
    Matches [encode x] (initial (capture f (encode x) rows gas)) path
      (TagCover.records seed.mem (payload x)) := by
  refine .cons (u := 0x10058) (Nat.zero_le _) ?_ (fun _ => ?_)
  · simp only [initial,capture,CodeC10TagStage.start,Nat.sub_zero,plan,grant a rows funds,Option.map_some]
  · repeat' first | exact .nil | refine .cons (u := 0x10058) (Nat.zero_le _) rfl (fun _ => ?_)

theorem acceptedRecord (a : Small x) : retain [encode x] := by
  apply CodeC10InputTransport.validPacket (xs := [x]) (by change 1 ≤ (64 : Nat); decide)
  simpa only [List.forall_mem_singleton] using a.1

theorem built (a : Small x) (rows : Nat) (funds : cost ≤ gas) (cap : gas < 2^64) :
    build (batch f (encode x) rows gas) = some (TagCover.batch (payload x) rows) := by
  have ready : CodeC10TagMachine.ready (before seed.mem rows) = true := rfl
  have mode : (before seed.mem rows).zk = true := rfl
  have yes : eligible (capture f (encode x) rows gas) := by
    simp only [eligible,capture,ready,acceptedRecord a,Bool.and_true,Bool.true_and,decide_eq_true_eq]
    exact ⟨trivial,by change 0x10000 ≤ (0x50000 : Nat); decide,cap⟩
  obtain ⟨p,finished,_⟩ := CodeC10TagBoundary.restored.mp (TagCover.computed seed.mem (payload x) rows)
  simp only [CodeC10TagBoundary.finish,route,mode,ite_true,CodeC10TagMachine.replay,ready] at finished
  obtain ⟨u,g,go⟩ := replayed (matchesPath f a rows funds)
    (TagCover.decoded f seed.mem (payload x) rows) finished
  have ran : execute (capture f (encode x) rows gas) =
      some ⟨⟨p,u,g⟩,(route seed.mem (payload x) rows).events⟩ := by
    rw [execute,ite_eq_left yes]; exact go
  simp only [batch,build,CodeC10InputTree.request,CodeC10InputReplay.prepare,ran,
    CodeC10InputTree.branches,Option.map_some,bind,pure,Option.bind_some]
  rfl

theorem required {raw : Bytes} {rows : Nat} {b : CodeC10TagTree.Batch}
    (ok : build (batch f raw rows gas) = some b) :
    cost ≤ gas ∧ gas < 2^64 ∧ ∃ z, Valid z ∧ z.kind = .integer ∧ raw = encode z := by
  obtain ⟨o,go,proof,_⟩ := (CodeC10InputTree.verified.mp ok).1.1
  unfold execute at go
  split at go
  · rename_i enabled
    simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at enabled
    have chain : CodeC10InputSteps.Chain f [raw] (initial (capture f raw rows gas))
        path o.events o.final := proof.execution
    generalize o.events = es at chain
    unfold path at chain
    cases chain with
    | cons first _ =>
      obtain ⟨_,_,_,g,_,_,req,_⟩ := first.service
      have record : some raw = some (encode g.value) := req.atIndex
      have k : 0 = tag g.value.kind := req.expected
      refine ⟨req.funds,enabled.2.2.2,g.value,req.valid,?_,Option.some.inj record⟩
      exact Option.some.inj (CodeC10InputRecord.requested.mpr k :
        CodeC10InputRecord.kind 0 = some g.value.kind).symm
  · contradiction

theorem refused {raw : Bytes} (rows : Nat)
    (bad : gas < cost ∨ 2^64 ≤ gas ∨
      ¬∃ z, Valid z ∧ z.kind = .integer ∧ raw = encode z) :
    build (batch f raw rows gas) = none := by
  cases h : build (batch f raw rows gas) with
  | none => rfl
  | some b =>
    obtain ⟨lo,hi,record⟩ := required f h
    rcases bad with short | long | invalid
    · exact (Nat.not_lt.mpr lo short).elim
    · exact (Nat.not_lt.mpr long hi).elim
    · exact (invalid record).elim

theorem same (a : Small x) (b : Small y) (rows gas : Nat) :
    CodeC10InputTree.Same (batch f (encode x) rows gas) (batch f (encode y) rows gas) := by
  refine ⟨⟨.runs ⟨rfl,?_,(acceptedRecord a).trans (acceptedRecord b).symm,?_,rfl,rfl,rfl⟩,rfl,rfl⟩,.nil⟩
  · exact ⟨rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
  · exact CodeC10InputTransport.substitute a.1 b.1 (a.2.1.trans b.2.1.symm)
      ((TagCover.bytes84 a).trans (TagCover.bytes84 b).symm) (fun _ _ => rfl)

open CoverPayment (steps opening closing authorize short)
open MultiSigner (ledger)
open ScrubCover (event actual)

def select (a : Batch) (s : Ledger.State 2) (allow : Ledger.Admit 2) :=
  (build a).bind fun b => TagCover.select b s allow

theorem settlement (a : Small x) (funds : cost ≤ gas) (cap : gas < 2^64)
    {s t : Ledger.State 2} {allow : Ledger.Admit 2} :
    (select (batch f (encode x) 3 gas) s allow = some guest ∧ ledger s (steps allow) = t) ↔
      CoverPayment.Ensures allow s t := by
  rw [select,built f a _ funds cap,Option.bind_some]
  exact TagCover.settlement _

theorem funded (a : Small x) :
    select (batch f (encode x) 3 2048) opening authorize = some guest ∧
    ledger opening (steps authorize) = closing ∧
    closing.balance 7 0 = 0 ∧ closing.balance 7 1 = 25 * 10^26 ∧
    closing.supply 7 = opening.supply 7 ∧ Ledger.Backed closing ∧
    CodeC10PrincipalFrame.issue ctx actual event.window = some payment := by
  rw [select,built f a _ (gas := 2048) (by decide) (by decide),Option.bind_some]
  exact (TagCover.funded a).2

theorem failures (a : Small x) :
    (select (batch f (encode x) 3 2048) short authorize = none ∧ ledger short (steps authorize) = short) ∧
    (select (batch f (encode x) 3 2048) opening (fun _ _ => false) = none ∧
      ledger opening (steps (fun _ _ => false)) = opening) ∧
    (select (batch f (encode x) 3 2048) closing authorize = none ∧ ledger closing (steps authorize) = closing) ∧
    select (batch f (encode x) 2 2048) opening authorize = none := by
  simp only [select,built f a _ (gas := 2048) (by decide) (by decide),Option.bind_some]
  exact TagCover.failures _

theorem exactPayment (a : Small x) {s t : Ledger.State 2} {allow : Ledger.Admit 2} :
    (select (batch f (encode x) 3 gas) s allow = some guest ∧ ledger s (steps allow) = t) ↔
    cost ≤ gas ∧ gas < 2^64 ∧ CoverPayment.Ensures allow s t := by
  constructor
  · intro ok
    obtain ⟨_,go,_⟩ := Option.bind_eq_some_iff.mp ok.1
    obtain ⟨lo,hi,_⟩ := required f go
    exact ⟨lo,hi,(settlement f a lo hi).mp ok⟩
  · rintro ⟨lo,hi,paid⟩
    exact (settlement f a lo hi).mpr paid

theorem witnesses :
    let left := encode ⟨.integer,1,0⟩
    let right := encode ⟨.integer,-1,0⟩
    left ≠ right ∧ CodeC10InputTree.Same (batch f left 3 2048) (batch f right 3 2048) ∧
    select (batch f left 3 2048) opening authorize = some guest ∧
    select (batch f right 3 2048) opening authorize = some guest := by
  obtain ⟨a,b,_⟩ := TagCover.integers
  exact ⟨fun h => (show (⟨.integer,1,0⟩ : Scalar) ≠ ⟨.integer,-1,0⟩ by decide)
    ((CodeC10InputRecord.unique a.1 b.1).mp h),same f a b _ _,(funded f a).1,(funded f b).1⟩

open Lean in
run_elab do
  for name in #[`InputCover.replayed,
      `InputCover.grant,
      `InputCover.matchesPath,
      `InputCover.acceptedRecord,
      `InputCover.built,
      `InputCover.required,
      `InputCover.refused,
      `InputCover.same,
      `InputCover.settlement,
      `InputCover.funded,
      `InputCover.failures,
      `InputCover.exactPayment,
      `InputCover.witnesses] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end InputCover
