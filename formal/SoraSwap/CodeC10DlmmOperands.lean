/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalBatch
import SoraSwap.StateCell

/-! Recover the requests in visit order, with one host policy and origin
per service. The decoder reads the issuing guest at its actual cut. The
operation list is an output, independent of the signed journal. -/
namespace SoraSwap.CodeC10DlmmOperands
open CodeC10PrincipalTree (Visit Live Pair)
open CodeC10PrincipalBatch (Policy prepare frame Checked)
open CodeC10PrincipalFrame (settings inputs fields field)
open CodeC10PrincipalValue (context)
open CodeC10GuestQueue (Settings reads Aligned)
open CodeC10Guest (State current)
open CodeC10ControlStep (fetchAt)
open CodeC10DeliveryPacket (state)
open CodeC10HostQueue (Origin)
open CodeC10HostFrame (Request)
open AssetInstruction (Resolution)
open StateCell (Codec)

variable {n : Nat}

def decode (codec : Codec) (ρ : Resolution n) (us : List Visit) (ms : List Policy)
    (origins : List Origin) : Option (List (Settings n) × List (Request n)) := do
  let ds ← prepare (context codec.profile codec.network ρ) us ms origins
  let rs ← reads (us.map Visit.window) ds
  return (ds,rs)

structure Transfer (codec : Codec) (ρ : Resolution n) (a : Visit) (m : Policy) (o : Origin)
    (d : Settings n) (s : State) (r : Request n) : Prop where
  before : a.event.cut < a.guest.steps
  ran : state a.guest a.event.cut = some s
  fetched : fetchAt a.guest.image.file s.trail.frame.pc = some (.syscall 0x2c)
  service : a.event.id = 0x2c
  ordinal : a.event.ordinal = s.ordinal
  registers : a.event.regs = current s
  trail : a.event.trail = s.trail
  reader : d = settings (context codec.profile codec.network ρ) (frame a m s) a.window o
  origin : d.origin = o
  publicInputs : inputs (frame a m s) a.window
  scope : r.home = none ∧ r.dataspace = none ∧ a.event.regs 14 = 0
  operands :
    let f := field (context codec.profile codec.network ρ) (frame a m s) a.event.regs
    ∃ src dst amount, r.op.action = .transfer src dst amount ∧
      f 10 (.account src) ∧ f 11 (.account dst) ∧
      f 12 (.asset r.op.asset) ∧ f 13 (.amount amount)

structure Decoded (codec : Codec) (ρ : Resolution n) (us : List Visit) (ms : List Policy)
    (origins : List Origin) (ds : List (Settings n)) (rs : List (Request n)) : Prop where
  checked : Checked (context codec.profile codec.network ρ) us ms origins ds rs
  read : reads (us.map Visit.window) ds = some rs
  length : us.length = rs.length
  policies : ms.length = rs.length
  settings : ds.length = rs.length
  indexed : ∀ (i : Nat) r, rs[i]? = some r →
    ∃ a m o d s, us[i]? = some a ∧ ms[i]? = some m ∧ origins[i]? = some o ∧
      ds[i]? = some d ∧ Transfer codec ρ a m o d s r
  origins : ds.map Settings.origin = origins

variable {codec : Codec} {ρ : Resolution n} {us vs : List Visit} {ms : List Policy}
    {origins : List Origin} {ds : List (Settings n)} {rs : List (Request n)}
    {a : Visit} {m : Policy} {o : Origin} {s : State} {r : Request n}

theorem accepted : decode codec ρ us ms origins = some (ds,rs) ↔
    prepare (context codec.profile codec.network ρ) us ms origins = some ds ∧
    reads (us.map Visit.window) ds = some rs := by
  simp [decode,Option.bind_eq_some_iff]

theorem transfer (live : Live a) (id : a.event.id = 0x2c)
    (ran : state a.guest a.event.cut = some s) (safe : inputs (frame a m s) a.window)
    (data : fields (context codec.profile codec.network ρ) (frame a m s) a.window r) :
    Transfer codec ρ a m o (settings (context codec.profile codec.network ρ)
      (frame a m s) a.window o) s r := by
  obtain ⟨before,_,atCut,fetched,registers,ordinal,trail⟩ := live
  cases Option.some.inj (atCut.symm.trans ran)
  rw [id] at fetched
  obtain ⟨scope,typed⟩ := data
  have service : a.window.id = 0x2c := id
  cases action : r.op.action <;> simp [action,service] at typed
  obtain ⟨home,src,dst,asset,amount,global⟩ := typed
  exact ⟨before,ran,fetched,id,ordinal,registers,trail,rfl,rfl,safe,
    ⟨home,scope,global⟩,_,_,_,action,src,dst,asset,amount⟩

theorem indexed (checked : Checked (context codec.profile codec.network ρ) us ms origins ds rs)
    (transfers : ∀ a ∈ us, a.event.id = 0x2c) :
    ∀ (i : Nat) r, rs[i]? = some r →
      ∃ a m o d s, us[i]? = some a ∧ ms[i]? = some m ∧ origins[i]? = some o ∧
        ds[i]? = some d ∧ Transfer codec ρ a m o d s r := by
  induction checked with
  | nil => simp
  | cons s live ran safe data _ tail =>
    intro i r hit
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨_,_,_,_,s,rfl,rfl,rfl,rfl,transfer live (transfers _ List.mem_cons_self) ran safe data⟩
    | succ i => exact tail (fun a mem => transfers a (List.mem_cons_of_mem _ mem)) i r hit

theorem lengths (ok : decode codec ρ us ms origins = some (ds,rs)) :
    us.length = ms.length ∧ ms.length = origins.length ∧ ds.length = us.length ∧
      us.length = rs.length := by
  obtain ⟨init,done⟩ := accepted.mp ok
  clear ok
  induction us generalizing ms origins ds rs with
  | nil =>
    cases ms <;> cases origins <;> try contradiction
    cases Option.some.inj init
    cases Option.some.inj done
    simp
  | cons a us tail =>
    cases ms <;> cases origins <;> try contradiction
    simp only [prepare,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at init
    obtain ⟨_,_,_,rest,rfl⟩ := init
    simp only [List.map_cons,reads,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at done
    obtain ⟨_,_,_,more,rfl⟩ := done
    simpa using tail rest more

theorem decoded (live : ∀ a ∈ us, Live a) (transfers : ∀ a ∈ us, a.event.id = 0x2c)
    (ok : decode codec ρ us ms origins = some (ds,rs)) :
    Decoded codec ρ us ms origins ds rs := by
  obtain ⟨init,done⟩ := accepted.mp ok
  have checked := CodeC10PrincipalBatch.checked live init done
  obtain ⟨policies,_,count,len⟩ := lengths ok
  exact ⟨checked,done,len,policies.symm.trans len,count.trans len,
    indexed checked transfers,(CodeC10PrincipalBatch.lengths checked).2.2⟩

theorem missing (bad : us.length ≠ ms.length ∨ us.length ≠ origins.length) :
    decode codec ρ us ms origins = none := by
  cases h : decode codec ρ us ms origins with
  | none => rfl
  | some out =>
    obtain ⟨ds,rs⟩ := out
    obtain ⟨m,o,_⟩ := lengths h
    exact False.elim (bad.elim (fun diff => diff m) (fun diff => diff (m.trans o)))

theorem unchanged (same : Aligned Pair us vs) :
    decode codec ρ us ms origins = decode codec ρ vs ms origins := by
  have windows : us.map Visit.window = vs.map Visit.window := by
    induction same with
    | nil => rfl
    | cons pair _ tail =>
      simp only [List.map_cons,tail]
      exact congrArg (List.cons · _) (congrArg
        (fun e : CodeC10GuestHistory.Occurrence => CodeC10GuestQueue.Window.mk e.id e.regs) pair.2)
  rw [decode,decode,CodeC10PrincipalBatch.paired same,windows]

end SoraSwap.CodeC10DlmmOperands
