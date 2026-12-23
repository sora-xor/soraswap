/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReturnTree

/-! An offline policy can protect extra application data even when
the running VM has no private tags. Adding restrictions may reject
the call. A successful check still gives the original argument tape
and the original dispatch and return charges. -/
namespace SoraSwap.CodeC10CallPolicy
open CodeC10Region (Region Store)
open CodeC10MemoryView (Frames)
open CodeC10MemoryPort (Space)
open CodeC10ReturnAccess (Target Source clear)
open CodeC10ReturnCheck (Snapshot)
open CodeC10ChildSchema (Spec)
open CodeC10ChildCapture (Tape)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestCalls (Invocation)
open CodeC10Image (File)
open CodeC10TargetRows (Call)
open CodeC10ArgumentHeap (Cursor)
open CodeC10CallInspect (Bounds Outside)
open CodeC10ChildTree (Env)
open CodeC10ReturnGas (Charges)
open IdSyntax (Profile)
open NoritoChecksum (Bytes)

structure Extra where
  caller : List Region
  registers : List Nat
  child : List Region

def target (l : Target) (e : Extra) : Target :=
  {l with labels := l.labels ++ e.caller, tags := l.tags ++ e.registers}

def source (u : Source) (e : Extra) : Source :=
  {u with labels := u.labels ++ e.child}

def mark (x : Snapshot) (e : Extra) : Snapshot :=
  {x with target := target x.target e, source := source x.source e}

variable {f : File} {c : Call} {s : Spec} {t : Tape} {v : Occurrence} {a h n : Nat}
    {l : Target} {u : Source} {e : Extra} {p q : Space} {b : Bounds} {fs : Frames}
    {zs more : List Region} {env : Env} {j k : Invocation} {cursor : Cursor}
    {x : Snapshot} {bill : Charges} {profile : Profile} {packet : Store} {xs : List Bytes}

theorem probe (ok : CodeC10CallInspect.probe b (zs ++ more) p a) :
    CodeC10CallInspect.probe b zs p a := by
  simp only [CodeC10CallInspect.probe,clear,List.all_append,Bool.and_eq_true,Bool.or_eq_true] at *
  exact ⟨ok.1.imp_right And.left,ok.2.imp_right (fun r => ⟨r.1.1,r.2.imp_right And.left⟩)⟩

theorem inputs (ok : CodeC10CallInspect.check b (target l e) p v) :
    CodeC10CallInspect.check b l p v := by
  simp only [CodeC10CallInspect.check,target,List.all_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,List.mem_append,not_or] at *
  intro i hit
  exact ⟨(ok i hit).1.1,probe (ok i hit).2⟩

theorem descriptors (ok : CodeC10CallOwner.descriptors f c h (zs ++ more) fs v) :
    CodeC10CallOwner.descriptors f c h zs fs v := by
  simp only [CodeC10CallOwner.descriptors,CodeC10CallOwner.pointer,CodeC10CallOwner.inspect,
    clear,List.all_append,Bool.and_eq_true] at *
  obtain ⟨⟨⟨bound,⟨addr,vis,_⟩,owner⟩,header,pub,_⟩,idx⟩ := ok
  exact ⟨⟨⟨bound,⟨addr,vis⟩,owner⟩,header,pub⟩,idx⟩

theorem slots {ns : List NumericScalar.Scalar}
    (ok : CodeC10CallData.slots f h (zs ++ more) p a ns) : CodeC10CallData.slots f h zs p a ns := by
  induction ns generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [CodeC10CallData.slots,Option.any_eq_true,Bool.and_eq_true] at *
    obtain ⟨⟨w,read,ok⟩,rest⟩ := ok
    refine ⟨⟨w,read,?_⟩,ih rest⟩
    simp only [CodeC10CallOwner.pointer,CodeC10CallOwner.inspect,
      clear,List.all_append,Bool.and_eq_true] at ok ⊢
    exact ⟨⟨ok.1.1,ok.1.2.1⟩,ok.2⟩

theorem tape (ok : CodeC10CallData.inspect f h (zs ++ more) p a s t) :
    CodeC10CallData.inspect f h zs p a s t := by
  obtain ⟨tab,rows⟩ := Bool.and_eq_true_iff.mp ok
  refine Bool.and_eq_true_iff.mpr ⟨?_,slots rows⟩
  unfold CodeC10CallData.table at tab ⊢
  split at tab <;> rename_i width
  · simpa [width] using tab
  · simp only [clear,List.all_append,Bool.and_eq_true] at tab
    rw [ite_eq_right width]
    exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr tab.1,tab.2.1⟩

theorem ordinary (ok : CodeC10CallAdmission.check f c s v h (target l e) p = some t) :
    CodeC10CallAdmission.check f c s v h l p = some t := by
  obtain ⟨width,reg,addr,typed,seen⟩ := CodeC10CallAdmission.exact.mp ok
  exact CodeC10CallAdmission.exact.mpr ⟨width,inputs reg,descriptors addr,typed,tape seen⟩

theorem hidden (ok : CodeC10CallAdmission.check f c s v h (target l e) p = some t)
    (same : Outside e.caller p q) :
    CodeC10CallAdmission.check f c s v h l q = some t ∧
      ∀ address count,
        CodeC10ChildRequest.extract f l.stackTop c address s count v.regs
          (CodeC10MemoryPort.single p) (CodeC10MemoryPort.fetch p) =
        CodeC10ChildRequest.extract f l.stackTop c address s count v.regs
          (CodeC10MemoryPort.single q) (CodeC10MemoryPort.fetch q) := by
  have both : Outside (target l e).labels p q :=
    ⟨same.frames,fun i hit => same.bytes i (fun zone mem => hit zone (List.mem_append_right _ mem))⟩
  obtain ⟨accepted,reads⟩ := (CodeC10CallAdmission.accepted ok).privateBytes q both
  exact ⟨ordinary accepted,reads⟩

theorem pointers (ok : CodeC10ReturnAccess.pointers (source u e) packet a xs) :
    CodeC10ReturnAccess.pointers u packet a xs := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    simp only [CodeC10ReturnAccess.pointers,Bool.and_eq_true] at ok ⊢
    obtain ⟨⟨r,vis⟩,rest⟩ := ok
    simp only [source,clear,List.all_append,Bool.and_eq_true] at vis
    exact ⟨⟨decide_eq_true (of_decide_eq_true r),vis.1⟩,ih rest⟩

theorem access (ok : CodeC10ReturnAccess.check (source u e) (target l e) cursor v packet xs) :
    CodeC10ReturnAccess.check u l cursor v packet xs := by
  simp only [CodeC10ReturnAccess.check,Bool.and_eq_true] at ok ⊢
  obtain ⟨⟨⟨tab,out⟩,ptr⟩,tags⟩ := ok
  refine ⟨⟨⟨?_,?_⟩,pointers ptr⟩,?_⟩
  · simp only [CodeC10ReturnAccess.slots,source,clear,List.all_append,Bool.and_eq_true] at tab ⊢
    exact ⟨tab.1,tab.2.1⟩
  · simp only [CodeC10ReturnAccess.writable,target,clear,List.all_append,Bool.and_eq_true] at out ⊢
    exact ⟨out.1,out.2.1⟩
  · simp only [CodeC10ReturnAccess.publicInputs,target,List.all_append,Bool.and_eq_true] at tags
    exact tags.1

theorem result (ok : CodeC10ReturnCheck.check profile v k cursor (mark x e) = some bill) :
    CodeC10ReturnCheck.check profile v k cursor x = some bill := by
  simp only [CodeC10ReturnCheck.check,bind,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨ks,shape,pk,done,vals,read,⟨⟩,pub,u0,valid,price⟩ := ok
  have yes {b : Bool} (r : (guard (b = true) : Option Unit) = some ()) : b := by
    cases b <;> first | rfl | contradiction
  have visible : CodeC10ReturnAccess.check (source x.source e) (target x.target e)
      cursor v pk vals := yes pub
  exact ⟨ks,shape,pk,done,vals,read,(),by simp [guard,access visible],u0,valid,price⟩

theorem dispatch (ok : CodeC10ReturnDispatch.check env j v k cursor (mark x e) = some n) :
    CodeC10ReturnDispatch.check env j v k cursor x = some n := by
  simp only [CodeC10ReturnDispatch.check,bind,pure,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨site,found,s,shape,t,read,u0,fits,start⟩ := ok
  refine ⟨site,found,s,shape,t,?_,u0,fits,start⟩
  cases ran : CodeC10DeliveryPacket.state j v.cut <;>
    simp [CodeC10ReturnDispatch.observe,ran] at read ⊢
  exact ordinary read

end SoraSwap.CodeC10CallPolicy
