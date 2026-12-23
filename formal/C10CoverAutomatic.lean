/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverEffects
import NativeC10HostReceipt

/-! No decoder in the sample. The cover replay derives the same decoder
and stamped transfer that were proved correct separately. -/
namespace CoverPayment
open SoraSwap
open GuestCover (observation reader mask guest seed payment event atTransfer)
open GuestChildren (env)
open IdentifierSamples (profile)
open CodeC10HostBuild (Sample sample build)
open CodeC10PriceSchedule (production)
open CodeC10HostQueue (Input)
open CodeC10HostAgreement (check)
open CodePublicFrame (recover)
open CodeC10Events (service)
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 1900000

def fundingSample : Sample := ⟨observation,⟨0,some ⟨1,1⟩,some 7⟩⟩

theorem built :
    build profile chain resolution 1 guest [] [mask] [fundingSample] = some [host observation] := by
  apply (CodeC10HostEffects.complete (r := run opening authorize) (xs := [host observation])
    (p := profile) (chain := chain) (fuel := 1) (j := guest) (ts := []) (ms := [mask])
    imageCoverage (checked paid) rfl _).mpr hostPrepared
  exact scanned observation

theorem committed :
    (build profile chain resolution 1 guest [] [mask] [fundingSample]).bind
      (CodeC10HostBatch.run catalog (production GuestPrices.fees) GuestPrices.queue) =
        some (queued,[180]) := by
  rw [built,Option.bind_some,hostRun]

private theorem count {j : CodeC10GuestCalls.Invocation} {a : CodeC10PrincipalTree.Visit}
    (collected : CodeC10PrincipalTree.collect 1 j [] = some [a])
    (m : CodeC10PrincipalBatch.Policy) (item : Sample) :
    build profile chain resolution 1 j [] [m] [] = none ∧
    build profile chain resolution 1 j [] [m] [item,item] = none ∧
    build profile chain resolution 1 j [] [] [item] = none ∧
    build profile chain resolution 1 j [] [m,m] [item] = none := by
  cases h : CodeC10PrincipalBatch.atCut (CodeC10PrincipalValue.context profile chain resolution)
    a m item.origin <;>
    simp only [build,CodeC10HostBuild.readers,collected,Option.bind_some,List.map_nil,List.map_cons,
      CodeC10PrincipalBatch.prepare,bind,Option.bind_none,h,and_self]

theorem missingOrExtra :
    build profile chain resolution 1 guest [] [mask] [] = none ∧
    build profile chain resolution 1 guest [] [mask] [fundingSample,fundingSample] = none ∧
    build profile chain resolution 1 guest [] [] [fundingSample] = none ∧
    build profile chain resolution 1 guest [] [mask,mask] [fundingSample] = none :=
  count GuestCover.journal.2 mask fundingSample

variable {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    {codes : List Nat} {ctx : NativeC10Registry.Context} {hist : NativeC10Controller.History}
    {states : NativeC10Registry.Capture} {i : NativeC10Authority.Invocation}
    {enc : NativeOwnerRules.Encoding} {layout : NativeScale.Layout 2}
    {protect : NativeC10Consent.Users} {limit : NativeC10Consent.Limits} {strict : Bool}
    {d : NativeC10Routing.Domains} {w : NativeProgram.Store} {query : Option CodeC10Queue.Catalog}
    {fees : CodeC10HostQueue.Pricing 2} {q : CodeC10HostQueue.State 2}
    {names : CodePublicFrame.Names 2} {lit : CodeC10Exposure.Literals} {tr : NativeC10Privacy.View 2}

theorem automatic (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10HostReceipt.verify profile seed env codes ctx hist states i enc chain layout protect
      limit strict d w query fees q names lit 1 [] [] [] [] [reading] (trace s allow inventory)
      [fundingSample] tr = some ([host observation],((pair,[]),[charge])) ↔
    NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w query (production fees) q names lit guest output.principals
      (run s allow) [host observation] tr = true := by
  rw [NativeC10HostReceipt.accepted]
  exact (and_iff_right built).trans (nativePriced inventory ok)

theorem automaticDenied (bad : Ledger.run allow s [payment.op] = none) :
    NativeC10HostReceipt.verify profile seed env codes ctx hist states i enc chain layout protect
      limit strict d w query fees q names lit 1 [] [] [] [] [reading] (trace s allow inventory)
      [fundingSample] tr = none := by
  cases result : NativeC10HostReceipt.verify profile seed env codes ctx hist states i enc chain
    layout protect limit strict d w query fees q names lit 1 [] [] [] [] [reading]
    (trace s allow inventory) [fundingSample] tr with
  | none => rfl
  | some got =>
    simp only [NativeC10HostReceipt.verify,bind,Option.bind_eq_some_iff] at result
    obtain ⟨j,started,_⟩ := result
    exact False.elim (by cases (declined bad).1.symm.trans started)

-- Change only the public interpretation of the quantity pointer. The
-- register window, guest bytes and signed request are unchanged.
private def changeAmount (e : CodeC10ChildJournal.Observation) :=
  {e with machine := {e.machine with view := fun w =>
    if w = 0x110000 then "0.24" else e.machine.view w}}

def altered := changeAmount observation

private theorem changedFrame {e : CodeC10ChildJournal.Observation}
    {j : CodeC10GuestCalls.Invocation} {v : CodeC10GuestHistory.Occurrence}
    (ok : CodeC10ChildJournal.compare [⟨[],CodeC10GuestCalls.place j v⟩] [e] = true)
    (id : e.card.op = .transfer)
    (regs : CodePublish.frame 0x2c (CodeC10PrincipalTree.Visit.mk j v).window.regs =
      CodePublish.frame 0x2c (CodeC10PrincipalChecks.move 0).regs) :
    service (changeAmount e) =
      (.transfer,some [e.machine.view 0x200100,e.machine.view 0x200200,
        e.machine.view 0x200000,"0.24",e.machine.view 0]) := by
  rw [CodeC10ChildJournal.compare,Bool.and_eq_true,CodeC10ChildJournal.single] at ok
  obtain ⟨⟨seen,found⟩,_⟩ := ok
  obtain ⟨b,hit⟩ := Option.isSome_iff_exists.mp found
  have rel : CodeC10HostFrame.release (changeAmount e) = some b := hit
  have args := seen.args b hit
  rw [id] at args
  rw [CodeC10HostInput.released rel,CodeC10HostFrame.viewed,
    show (changeAmount e).card.op = .transfer from id,args]
  change (_,some ((CodePublish.frame 0x2c (CodeC10PrincipalTree.Visit.mk j v).window.regs).map
    (changeAmount e).machine.view)) = _
  rw [regs]; rfl

set_option exponentiation.threshold 512 in
theorem changedOperation :
    recover (CodePublicFrame.reader resolution) (service altered) =
      some ⟨7,.transfer 0 1 (24*10^26)⟩ := by
  have view : service altered = (.transfer,some [Identifier.text 369 GuestCover.senderId,
      Identifier.text 369 (CodeC10PrincipalChecks.user 18),
      Identifier.text 369 CodeC10PrincipalChecks.coin,"0.24","0"]) :=
    changedFrame (j := guest) (v := GuestCover.visit) GuestCover.compared GuestCover.kind
      GuestCover.registers
  have who : resolution.account (Identifier.text 369 GuestCover.senderId) = some 0 := sender
  have coin : resolution.asset (Identifier.text 369 CodeC10PrincipalChecks.coin) = some 7 := rfl
  simp only [view,recover,CodePublicFrame.reader,who,recipient,coin,bind,Option.bind_some]
  rfl

private theorem alteredRefused {e : CodeC10ChildJournal.Observation}
    {d : CodeC10HostFrame.Decoder 2} {op : Ledger.Op 2}
    (found : recover (CodePublicFrame.reader resolution) (service (changeAmount e)) = some op)
    (original : CodeC10HostFrame.read d e = some (CodeC10HostFrame.expected (service e) payment.op))
    (wrong : payment.op ≠ op) :
    check d (CodePublicFrame.reader resolution) (changeAmount e) = false := by
  apply CodeC10HostAgreement.mismatch found
  have same : CodeC10HostFrame.read d (changeAmount e) = CodeC10HostFrame.read d e := rfl
  rw [same,original]
  intro equal
  exact wrong (congrArg CodeC10HostFrame.Request.op (Option.some.inj equal))

theorem disagreement : check reader (CodePublicFrame.reader resolution) altered = false :=
  alteredRefused (e := observation) (d := reader) (op := ⟨7,.transfer 0 1 (24*10^26)⟩)
    changedOperation readPayment (by decide +kernel)

private theorem refusedAt {m : CodeC10PrincipalBatch.Policy} {i : Input 2}
    (ok : CodeC10PrincipalBatch.scan GuestCover.ctx 1 guest [] [m] [i] =
      some [CodeC10GuestQueue.settings i])
    (bad : check i.decoder (CodePublicFrame.reader resolution) i.event = false) :
    build profile chain resolution 1 guest [] [m] [sample i] = none := by
  have context : CodeC10PrincipalValue.context profile chain resolution = GuestCover.ctx := rfl
  have off : CodeC10HostAgreement.checkAll resolution [i] = false := by
    simp only [CodeC10HostAgreement.checkAll,List.all_cons,bad,Bool.false_and]
  change build profile chain resolution 1 guest [] [m] ([i].map sample) = none
  rw [build,CodeC10HostBuild.scanned,context]
  have one : CodeC10PrincipalBatch.scan GuestCover.ctx 1 guest [] [m] [i] =
      some ([i].map CodeC10GuestQueue.settings) := ok
  simp only [one,bind,Option.bind_some,CodeC10HostBuild.restore,off]
  rfl

theorem wrongAmount :
    build profile chain resolution 1 guest [] [mask] [sample (host altered)] = none :=
  refusedAt (i := host altered) (scanned altered) disagreement

private def blocked : Input 2 :=
  ⟨observation,CodeC10PrincipalFrame.decoder GuestCover.ctx
    (CodeC10PrincipalBatch.frame event GuestCover.marked atTransfer) event.window.regs,
    fundingSample.origin⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 60000000 in
private theorem privateAmount :
    CodeC10HostFrame.visible blocked.decoder 0x2c = false := by decide +kernel

private theorem scannedAt {j : CodeC10GuestCalls.Invocation} {a : CodeC10PrincipalTree.Visit}
    {g : CodeC10Guest.State} (m : CodeC10PrincipalBatch.Policy) (i : Input 2)
    (visits : CodeC10PrincipalTree.collect 1 j [] = some [a])
    (cut : CodeC10DeliveryPacket.state a.guest a.event.cut = some g) :
    CodeC10PrincipalBatch.scan GuestCover.ctx 1 j [] [m] [i] =
      some [CodeC10PrincipalFrame.settings GuestCover.ctx (CodeC10PrincipalBatch.frame a m g)
        a.window i.origin] := by
  simp only [CodeC10PrincipalBatch.scan,visits,Option.bind_some,List.map_cons,List.map_nil,
    CodeC10PrincipalBatch.prepare,CodeC10PrincipalBatch.atCut,cut,Option.map_some]
  rfl

theorem privateByte :
    build profile chain resolution 1 guest [] [GuestCover.marked] [fundingSample] = none :=
  refusedAt (i := blocked)
    (scannedAt GuestCover.marked blocked GuestCover.journal.2 GuestCover.cut)
    (CodeC10HostAgreement.hidden (e := observation) privateAmount)


theorem oneStamp (sender : Nat) (tags : List CodeC10HostQueue.Stamp) :
    NativeC10HostReceipt.recover sender [observation] tags = some [fundingSample] ↔
      [stamped.origin] = tags ∧ 0 = sender := by
  rw [NativeC10HostReceipt.recovered]
  constructor
  · rintro ⟨_,eq,all⟩
    exact ⟨eq,(all _ List.mem_cons_self).1⟩
  · rintro ⟨eq,h⟩
    refine ⟨rfl,eq,?_⟩
    intro c hit
    obtain rfl := List.mem_singleton.mp hit
    exact ⟨h,rfl,rfl⟩

theorem invalidStamps :
    NativeC10HostReceipt.recover 0 [observation] [{stamped.origin with active := none}] = none ∧
    NativeC10HostReceipt.recover 0 [observation] [{stamped.origin with grant := none}] = none ∧
    NativeC10HostReceipt.recover 0 [observation] [{stamped.origin with authority := 0}] = none :=
  ⟨rfl,rfl,rfl⟩

theorem fromRetained (ok : Ledger.run allow s [payment.op] = some t) :
    NativeC10HostReceipt.fromRows profile seed env codes ctx hist states i enc chain layout protect
      limit strict d w query fees q names lit 1 [] [] [] [] [reading] (trace s allow inventory)
      [observation] tr = some ([host observation],((pair,[]),[charge])) ↔
    ([stamped.origin] = tr.host.rows.map CodeC10HostQueue.Effect.origin ∧ 0 = i.caller.id) ∧
    NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w query (production fees) q names lit guest output.principals
      (run s allow) [host observation] tr = true := by
  rw [NativeC10HostReceipt.rows]
  have eq : [host observation].map sample = [fundingSample] := rfl
  rw [eq,oneStamp,automatic ok]

open Lean in
run_elab do
  for name in #[`CoverPayment.automatic, `CoverPayment.automaticDenied, `CoverPayment.committed,
      `CoverPayment.missingOrExtra, `CoverPayment.wrongAmount, `CoverPayment.privateByte,
      `CoverPayment.certified, `CoverPayment.hostSettlement, `CoverPayment.hostRollback,
      `CoverPayment.hostRefusal, `CoverPayment.live, `CoverPayment.oneStamp,
      `CoverPayment.invalidStamps, `CoverPayment.fromRetained] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end CoverPayment
