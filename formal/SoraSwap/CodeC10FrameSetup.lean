/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10FrameLedger
import SoraSwap.CodeC10ArgumentPayment
import SoraSwap.CodeC10ChildTree
import SoraSwap.CodeC10DeliveryOutput

/-! The browser and synchronous child loaders reserve both tables
below the guest stack floor. This follows from the actual installation
and setup checks, including an optional inline child argument. -/
namespace SoraSwap.CodeC10FrameSetup
open CodeC10FrameLedger (separate)
open CodeC10FrameAccess (Frame floor)
open CodeC10ControlStep (Bank)
open CodeC10Guest (Context setup)
open CodeC10GuestCalls (Invocation)
open CodeC10Image (Root)
open CodeC10Region (Memory)
open CodeC10ArgumentHeap (Output Cursor Valid)
open CodeC10ArgumentStart (bank room install)
open CodeC10ArgumentBrowser (Seed Bound)
open CodeC10ChildCapture (Tape)
open CodeC10DeliveryOutput (Internal)
open NoritoChecksum (Bytes)

def Limits (b : Bank) :=
  (b 10).toNat + 8 * (b 11).toNat ≤ floor ∧ (b 12).toNat + 8 * (b 13).toNat ≤ floor

def Admitted (j : Invocation) :=
  ∃ d, setup j.ctx j.root j.regs = some d ∧ separate d

variable {ctx : Context} {r : Root} {b : Bank} {d : Frame} {c : Cursor} {m : Memory}
  {o : Output} {count : Nat} {xs : List Bytes} {j k : Invocation} {e : Seed}
  {arg : Option Bytes} {p : IdSyntax.Profile} {chain : UInt16} {t : Tape}

theorem Admitted.away (h : Admitted j) (go : setup j.ctx j.root j.regs = some d) :
    separate d := by
  obtain ⟨_,other,ok⟩ := h
  cases Option.some.inj (other.symm.trans go)
  exact ok

theorem limits (go : setup ctx r b = some d) : separate d ↔ Limits b := by
  obtain ⟨_,s,_,_,_,_,_,args,res,lenA,lenR,_⟩ :=
    CodeC10Directory.sourced (CodeC10Guest.admitted go).1
  change (b 11).toNat = s.args at lenA
  change (b 13).toNat = s.results at lenR
  have a : d.args.stop = (b 10).toNat + s.args * 8 := (CodeC10Region.extent args).2.1
  have u : d.results.stop = (b 12).toNat + s.results * 8 := (CodeC10Region.extent res).2.1
  rw [separate,Limits,a,u,lenA,lenR,Nat.mul_comm s.args 8,Nat.mul_comm s.results 8]

theorem placed (valid : Valid o.cursor) (fits : room o count)
    (go : setup ctx r (bank o count b) = some d) : separate d := by
  obtain ⟨a,n,z,q⟩ := CodeC10ArgumentStart.registers fits valid b
  obtain ⟨_,before,_,_,_,bound⟩ := CodeC10ArgumentStart.layout valid fits
  rw [limits go,Limits,a,n,z,q,floor]
  omega

theorem installed (ok : install c m xs count = some o)
    (go : setup ctx r (bank o count b) = some d) : separate d := by
  obtain ⟨valid,scattered,fits⟩ := CodeC10ArgumentStart.accepted.mp ok
  exact placed (CodeC10ArgumentHeap.packed valid scattered).valid fits go

theorem started (h : CodeC10ArgumentBrowser.Started e arg j) : Admitted j := by
  obtain ⟨o,count,d,ok,rfl,go,_⟩ := h.frame
  exact ⟨d,go,installed (ctx := e.ctx) (r := e.root) (b := e.regs) ok go⟩

theorem bound {z : SignedCalls.Context} {delivery : BrowserSubmission.Delivery z}
    {ticket : AssetIntent.Ticket} {vs : AssetValues.Values}
    (h : Bound p chain delivery ticket vs e j) : Admitted j := by
  obtain ⟨_,_,_,initial,_⟩ := h.args
  exact started initial

theorem paid {n : Nat} {run : CodeC10Exposure.Run n CodeC10HostFrame.Word}
    {call : MultiSigner.Call n} {a : AssetPermit.Approval n} {req : CanonicalRequest.Accepted}
    {delivery : BrowserSubmission.Delivery (run.p.context a.ticket.key)}
    (h : CodeC10ArgumentPayment.Paid p chain e j run call a req delivery) : Admitted j := by
  obtain ⟨_,_,_,boundToCall⟩ := h.fields
  exact bound boundToCall

theorem child (h : CodeC10ChildLaunch.Started e count t k) : Admitted k := by
  obtain ⟨o,d,ok,rfl,go⟩ := h.frame
  have p := CodeC10ChildInstall.placed ok
  exact ⟨d,go,placed (ctx := e.ctx) (r := e.root) (b := e.regs) p.valid p.fits go⟩

theorem forwarded {files bundle table resolve v address}
    (h : CodeC10ChildLaunch.Forwarded files bundle table resolve j v address e k) :
    Admitted k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,init,_⟩ := h.handoff
  exact child init

/-- Reading the initial child state alone gives setup. To recover the
same conclusion without the installation certificate, the two register
extents must still be checked against the floor. -/
theorem received {spec : CodeC10ChildSchema.Spec}
    (h : CodeC10ChildLaunch.Received k spec count t) : Admitted k ↔ Limits k.regs := by
  obtain ⟨_,initial,_⟩ := h
  obtain ⟨d,go,_⟩ := Option.bind_eq_some_iff.mp initial
  exact ⟨fun ready => (limits go).mp (ready.away go),fun fits => ⟨d,go,(limits go).mpr fits⟩⟩

theorem selected {n : Nat} {pop : SignerTimeline.Population} {users : MultiSigner.Directory}
    {s : Ledger.State n} {steps : List (MultiSigner.Step pop n)}
    (go : CodeC10ArgumentSelection.start p chain users e s steps = some j) : Admitted j := by
  obtain ⟨_,_,next⟩ := Option.bind_eq_some_iff.mp go
  obtain ⟨_,_,launch⟩ := Option.bind_eq_some_iff.mp next
  exact started (CodeC10ArgumentBrowser.started (e := e) launch)

variable {env : CodeC10ChildTree.Env} {choices : List CodeC10ChildTree.Choice}
  {out : CodeC10ChildTree.Output}

/-- Dispatch reconstructs an installed child even for calls which
have no principal asset operations. Descendants and siblings are
selected from the completed tree in its original order. -/
theorem internal {visits : List CodeC10GuestHistory.Occurrence}
    (ok : CodeC10ChildTree.Linked env j visits choices out)
    (hit : Internal k out.children) : Admitted k := by
  induction ok with
  | nil => cases hit
  | write _ _ _ ih => exact ih hit
  | call _ edge _ _ _ inner later =>
    cases hit with
    | here => exact forwarded edge
    | nested h => exact inner h
    | later h => exact later h

theorem tree (root : Admitted j) (ok : CodeC10ChildTree.Complete env j choices out)
    (hit : j = k ∨ Internal k out.children) : Admitted k := by
  obtain ⟨_,_,_,linked⟩ := ok
  exact hit.elim (fun eq => eq ▸ root) (internal linked)

end SoraSwap.CodeC10FrameSetup
