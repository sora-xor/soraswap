/- SPDX-License-Identifier: Apache-2.0 -/
import C10ArgumentExamples
import SoraSwap.CodeC10ChildIsolation

/-! Replay compiled C10 images with synthetic memory, registry and service replies. -/
namespace GuestChildren
open SoraSwap
open CodeC10GuestCalls (Invocation)
open CodeC10ChildTree (Env Choice run)
open CodeC10ChildLaunch (enter launch)
open CodeC10ArgumentBrowser (Seed)
open CodeC10GuestISA (Host set)
open CodeC10WordMemory (store applyStore load)
open CodeC10ArgumentHeap (copy)
set_option maxHeartbeats 60000000
set_option maxRecDepth 65536

def env : Env := ⟨compiled,bundle,targetCalls,fun _ => some raw1.owner⟩

def summary (j : Invocation) (fuel : Nat) (choices : List Choice) :=
  (run env fuel j choices).map fun r => (r.children.length,r.principals.length)

def Cover (j : Invocation) :=
  summary j 1 [] = some (0,1) ∧ summary j 0 [] = none ∧
    summary j 2 [.child "" GuestArguments.seed []] = none

theorem single (j : Invocation) (origin : CodeC10GuestCalls.Origin compiled bundle j)
    (check : j.calls.any GuestWrite.onlyTransfer) : Cover j := by
  have ok : CodeC10ChildLaunch.admits env.files env.bundle j :=
    CodeC10ChildLaunch.admitted.mpr origin
  obtain ⟨vs,done,hit⟩ : ∃ vs, j.calls = some vs ∧ GuestWrite.onlyTransfer vs := by
    simpa only [Option.any_eq_true] using check
  match vs with
  | [] | _::_::_ => contradiction
  | [v] =>
    simp only [GuestWrite.onlyTransfer,Bool.and_eq_true,beq_iff_eq] at hit
    have id := hit.1.1.1.1
    simp [Cover,summary,run,guard,ok,done,CodeC10ChildTree.walk,id]
    rfl

theorem cover : Cover GuestArguments.fixture := by
  obtain ⟨p,closed,_⟩ := GuestArguments.exact
  exact single _ closed.1 (by decide +kernel)

def address := String.ofList (List.replicate 60 'a')

def buffer : CodeC10Region.Memory :=
  let bytes := PointerEnvelope.wrap 6 (ClientEcho.utf8 address)
  let binding := PointerEnvelope.wrap 9 (CodeC10Literals.payload raw2 47)
  let m := copy (copy (fun _ => 0) 0x120200 bytes) 14058 binding
  applyStore (applyStore m (store 0x100000 0x120000)) (store 0x100008 1)

def bank : CodeC10ControlStep.Bank := fun i => match i with
  | 10 => 0x100000
  | 11 => 2
  | 12 => 0x100010
  | 13 => 1
  | _ => 0

def subject : Seed :=
  ⟨⟨"dlmm.dlmm_pool.execution_account",false,.anyone,plan213⟩,
    ⟨⟨raw1,roots1,certified1⟩,100000,fun _ id _ _ => if id = 0x10027 then some (set 10 0x120300) else none⟩,
    ⟨"execution_account",11924,0⟩,9,⟨0x130040,0x210000⟩,fun _ => 0,fun _ => 0⟩

-- Handles and the permission operation below are inert. The host puts
-- the same synthetic subject word in the caller's result slot.
def answers : Host := fun _ id b _ => do
  match id with
  | 0x50 => return set 10 0x120100
  | 0x10036 => return GuestSample.unpack 0x110100 0x120200
  | 0xa4 => return set 10 0x120200
  | 0x7a => return GuestSample.unpack 0x110200 0x120220
  | 0xe0 => return set 10 (b 10)
  | 0x5f => return set 10 1
  | 0xa9 => return ⟨[],[store (b 14).toNat 0x120300]⟩
  | 0x34 => return ⟨[],[]⟩
  | _ => none

def router : Invocation :=
  ⟨⟨"dlmm.dlmm_router.set_nested_transfer_permission",true,.admin,plan274⟩,
    ⟨⟨raw2,roots2,certified2⟩,100000,answers⟩,
    ⟨"set_nested_transfer_permission",7268,16⟩,bank,buffer,113⟩

theorem recorded : (router.calls.bind List.head?).isSome := by decide +kernel
def visit := (router.calls.bind List.head?).get recorded

private theorem singleton {α : Type} (l : Option (List α)) (v : α)
    (len : l.map List.length = some 1) (first : l.bind List.head? = some v) :
    l = some [v] := by
  match l with
  | some [x] => cases Option.some.inj first; rfl
  | none | some [] | some (_::_::_) => simp at len

theorem seen : router.calls = some [visit] :=
  singleton _ _ (by decide +kernel) (Option.some_get _).symm

open CodeC10ChildLaunch (admits site)
open CodeC10ChildSchema (plan)
open CodeC10ChildRequest (request)
open CodeC10Directory (lookup)
open CodeC10GuestHistory (Occurrence)

def extract (j : Invocation) (v : Occurrence) (a : String) (e : Seed) := do
  guard (v.id = 0xa9 ∧ env.resolve a = some e.ctx.image.file.owner)
  let c ← site env.files env.table j v
  guard (e.source.name = c.site.name)
  let s ← plan c.site.name
  let d ← lookup e.ctx.image.file (e.root.address/4)
  let t ← request j v c a s d.results
  return (d.results,t)

private theorem dispatch {j : Invocation} {v : Occurrence} {a : String} {e : Seed}
    {k : Invocation} {count : Nat} {t : CodeC10ChildCapture.Tape}
    (inputs : extract j v a e = some (count,t))
    (entered : enter e count t = some k) (auth : admits env.files env.bundle k) :
    launch env.files env.bundle env.table env.resolve j v a e = some k := by
  simp only [extract,bind,pure,Option.bind_eq_some_iff,Option.some.injEq,Prod.mk.injEq] at inputs
  obtain ⟨u,g,c,pos,x,name,s,shape,d,found,tape,ok,rfl,rfl⟩ := inputs
  simp only [launch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨u,g,c,pos,x,name,s,shape,d,found,tape,ok,k,entered,(),by simp [guard,auth],rfl⟩

theorem received : extract router visit address subject = some (1,⟨[],none⟩) := by decide +kernel

theorem ready : (enter subject 1 ⟨[],none⟩).isSome := by decide +kernel
def child := (enter subject 1 ⟨[],none⟩).get ready

theorem sent : launch env.files env.bundle env.table env.resolve router visit address subject =
    some child :=
  dispatch received (Option.some_get _).symm (by decide +kernel)

theorem completed : child.calls.map List.length = some 0 := by decide +kernel

private theorem one (j k : Invocation) (a : String) (e : Seed)
    (v : CodeC10GuestHistory.Occurrence)
    (auth : CodeC10ChildLaunch.admits env.files env.bundle j)
    (only : j.calls = some [v]) (id : v.id = 0xa9)
    (sent : launch env.files env.bundle env.table env.resolve j v a e = some k)
    (done : k.calls.map List.length = some 0) :
    summary j 1 [.child a e []] = some (1,0) := by
  have halt : k.calls = some [] := by
    obtain ⟨ys,ok,len⟩ := Option.map_eq_some_iff.mp done
    rw [List.length_eq_zero_iff.mp len] at ok
    exact ok
  simp [summary,run,guard,auth,only,CodeC10ChildTree.walk,id,sent,halt,CodeC10ChildTree.consCall]

theorem nested : summary router 1 [.child address subject []] = some (1,0) :=
  one router child address subject visit (by decide +kernel) seen (by decide +kernel)
    sent completed

private theorem absent (j : Invocation) (v : Occurrence)
    (auth : admits env.files env.bundle j) (only : j.calls = some [v]) (id : v.id = 0xa9) :
    summary j 1 [] = none := by
  simp [summary,run,guard,auth,only,CodeC10ChildTree.walk,id]

theorem missing : summary router 1 [] = none :=
  absent router visit (by decide +kernel) seen (by decide +kernel)

theorem different :
    extract router visit (String.ofList (List.replicate 60 'b')) subject = none := by
  decide +kernel

def qty (q : Int) : NumericScalar.Scalar := ⟨.quantity,q,28⟩

-- A second fixture uses the router's actual swap binding with a
-- synthetic live bank. The two child argument slots hold new pointers.
def inputMem : CodeC10Region.Memory :=
  let m := copy buffer 13628 (PointerEnvelope.wrap 9 (CodeC10Literals.payload raw2 41))
  let m := copy (copy m 0x140000 (NumericFrame.envelope (qty 25)))
    0x140100 (NumericFrame.envelope (qty 19))
  applyStore (applyStore m (store 0x100000 0x140000)) (store 0x100008 0x140100)

def swapBank : CodeC10ControlStep.Bank := fun i => match i with
  | 10 => 0x120200
  | 11 => 13628
  | 12 => 0x100000
  | 13 => 2
  | 14 => 0x100010
  | 15 => 1
  | _ => 0

def pool (gas : Nat) : Seed :=
  ⟨⟨"dlmm.dlmm_pool.swap_exact_in_base",true,.assetOps,plan243⟩,
    {subject.ctx with gas := gas},⟨"swap_exact_in_base",28240,1⟩,0,
    CodeC10ArgumentHeap.fresh,fun _ => 0,fun _ => 0⟩

def swap (gas : Nat) := do
  let c ← targetGroup2.calls[1]?
  let t ← CodeC10ChildRequest.extract raw2 0x310000 c address CodeC10ChildSchema.trade 1
    swapBank (fun i => some (inputMem i)) (fun i => some (load inputMem i))
  let k ← enter (pool gas) 1 t
  return (CodeC10ChildInstall.restored k.regs k.mem 0,
    CodeC10ChildInstall.restored k.regs k.mem 1)

theorem amounts : swap 290 = some (some (qty 25),some (qty 19)) := by decide +kernel
theorem short : swap 289 = none := by decide +kernel

end GuestChildren
