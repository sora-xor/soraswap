/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagIsolation
import SoraSwap.CodeC10OwnerEvidence

/-! The accepted C10 header specifies mode zero. Replay the tag effects
of each successful ordinary instruction, including stores by public
services. A service reserved to private mode prevents continuation.
This concerns runtime metadata. Application-level privacy labels and
signer scans in the receipt checker remain independently necessary. -/
namespace SoraSwap.CodeC10TagOrdinary
open CodeC10Region (Region Store)
open CodeC10ScrubState (Image Done)
open CodeC10ScrubRegisters (hasPrivate)
open CodeC10ScrubRangesWalk (walk)
open CodeC10Guest (State Context action reply advance commit current initial setup)
open CodeC10GuestISA (Action Reply)
open CodeC10GuestHistory (Occurrence scan service)
open CodeC10GuestCalls (Invocation)
open CodeC10Policy (Loaded)
open CodeC10TagMemory (join unary)

def mode (f : Loaded) := CodeC10Header.mode (CodeC10Image.header f.file)

def enabled (f : Loaded) := (mode f &&& 1) != 0

def admitted (id : Nat) := id != 0xfd && id != 0xf8

structure Tags where
  registers : Nat → Bool
  labels : List Region

def Clear (x : Tags) :=
  (∀ i, i < 32 → x.registers i = false) ∧ x.labels = []

def tags (s : Image) : Tags := ⟨s.regs.tags,s.labels⟩

def stores (xs : List Region) : List Store → List Region
  | [] => xs
  | w::ws => stores (walk xs w.range false) ws

/-- In ordinary mode a register write updates only the data and a memory
write clears old labels. Host writes here are the public store interface. -/
def effects (x : Tags) (r : Reply) (a : Action) : Option Tags :=
  let xs := stores x.labels r.stores
  match a with
  | .binary _ d l h =>
    let reg := (join false x.registers l h).map (CodeC10TagRegisters.mark x.registers d)
    some ⟨reg.getD x.registers,xs⟩
  | .immediate _ d l _ =>
    let reg := (unary false x.registers l).map (CodeC10TagRegisters.mark x.registers d)
    some ⟨reg.getD x.registers,xs⟩
  | .service id => if admitted id then some ⟨x.registers,xs⟩ else none
  | _ => some ⟨x.registers,xs⟩

def step (c : Context) (s : State) (x : Tags) : Option (State × Tags) := do
  let t ← advance c s
  let a ← action c s
  let r ← reply c s a
  let y ← effects x r a
  let u ← commit c s t a r
  return (u,y)

def run (c : Context) : Nat → State → Tags → Option (State × Tags)
  | 0,s,x => some (s,x)
  | n+1,s,x => do
    let (t,y) ← step c s x
    run c n t y

def execute (j : Invocation) (n : Nat) (x : Tags) := do
  let d ← setup j.ctx j.root j.regs
  run j.ctx n (initial j.ctx j.root j.regs j.mem d) x

def ordinary (vs : List Occurrence) := vs.all (fun e => admitted e.id)

def accepted (j : Invocation) := (j.history.map ordinary) == some true

def History (j : Invocation) :=
  mode j.ctx.image = 0 ∧ (∃ vs, j.history = some vs ∧ ∀ e ∈ vs, e.id ≠ 0xfd ∧ e.id ≠ 0xf8) ∧
    ∀ x, Clear x → ∀ n, n ≤ j.steps → ∃ s,
      CodeC10DeliveryPacket.state j n = some s ∧ execute j n x = some (s,x)

variable {x : Tags} {s t : State} {c : Context} {j : Invocation}
    {vs : List Occurrence} {i n : Nat}

theorem header (f : Loaded) : mode f = 0 := by
  have ok := f.proof.valid
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).2

theorem disabled (f : Loaded) : enabled f = false := by simp [enabled,header]

theorem retired {u v : Image} (done : Done u v) : Clear (tags v) := by
  have off := done.retired.2
  simp only [hasPrivate,List.any_eq_false,List.mem_range] at off
  exact ⟨fun i lt => Bool.eq_false_iff.mpr (off i lt),done.retired.1⟩

theorem unmarked (ws : List Store) : stores [] ws = [] := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have zero : walk [] w.range false = [] := by
      rw [CodeC10ScrubRangesWalk.visits (by simp [CodeC10ScrubRanges.Canonical])]
      simp [CodeC10ScrubRanges.update,CodeC10ScrubRanges.remove]
    rw [stores,zero,ih]

theorem updated (free : Clear x) (a : Action) (r : Reply) :
    effects x r a = if (CodeC10GuestHistory.serviceId a).all admitted then some x else none := by
  have same : stores x.labels r.stores = x.labels := by rw [free.2,unmarked]
  cases x
  cases a <;> simp [effects,CodeC10GuestHistory.serviceId,same,join,unary]
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

theorem next (free : Clear x) (go : CodeC10Guest.step c s = some t)
    (checked : (service c s).all admitted) : step c s x = some (t,x) := by
  simp only [CodeC10Guest.step,bind,Option.bind_eq_some_iff] at go
  obtain ⟨u,adv,a,act,r,res,done⟩ := go
  simp only [service,act,Option.bind_some] at checked
  simp only [step,adv,act,res,updated free,checked,ite_true,done,bind,pure,Option.bind_some]

theorem prefixRun (ok : scan c n i s = some vs) (pass : ordinary vs) (free : Clear x)
    {m : Nat} (short : m ≤ n) :
    ∃ u, CodeC10Guest.run c m s = some u ∧ run c m s x = some (u,x) := by
  induction m generalizing n i s vs with
  | zero => exact ⟨s,rfl,rfl⟩
  | succ m ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨u,ys,act,tail,rfl⟩ := CodeC10GuestHistory.uncons ok
      have pair : (service c s).all admitted ∧ ordinary ys := by
        cases h : service c s <;>
          simp [ordinary,CodeC10GuestHistory.prepend,h,CodeC10GuestHistory.entry] at pass ⊢ <;>
            exact pass
      obtain ⟨z,one,two⟩ := ih tail pair.2 (Nat.le_of_succ_le_succ short)
      refine ⟨z,?_,?_⟩
      · rw [CodeC10Guest.run,act,Option.bind_some,one]
      · simp only [run,next free act pair.1,bind,Option.bind_some,two]

theorem history (ok : accepted j) : History j := by
  simp only [accepted,beq_iff_eq,Option.map_eq_some_iff] at ok
  obtain ⟨vs,all,pass⟩ := ok
  refine ⟨header _,⟨vs,all,?_⟩,?_⟩
  · simpa [ordinary,List.all_eq_true,admitted] using pass
  · intro x free n short
    obtain ⟨d,init,scan⟩ := Option.bind_eq_some_iff.mp all
    obtain ⟨s,go,done⟩ := prefixRun scan pass free short
    exact ⟨s,by simp only [CodeC10DeliveryPacket.state,CodeC10Guest.execute,init,Option.bind_some,go],
      by simp only [execute,init,bind,Option.bind_some,done]⟩

open CodeC10GuestTree (Tree)
open CodeC10ChildTree (Output)
open CodeC10DeliveryOutput (Internal)
open CodeC10OwnerEvidence (Evidence)

def children : Nat → List Tree → Bool
  | _,[] => true
  | 0,_::_ => false
  | n+1,.node k sub::tail =>
    accepted k && children n sub && children n tail

def check (fuel : Nat) (j : Invocation) (out : Output) :=
  accepted j && children fuel out.children

def Traced (j : Invocation) (out : Output) :=
  ∀ k, j = k ∨ Internal k out.children → History k

def Sites (j : Invocation) (out : Output) :=
  ∀ p ∈ out.principals, ∀ site ∈ p.site :: p.callers,
    ∃ k, (j = k ∨ Internal k out.children) ∧ site = CodeC10GuestCalls.place k site.visit ∧
      ∀ x, Clear x → ∃ s, execute k site.visit.cut x = some (s,x) ∧
        site.visit = CodeC10GuestHistory.entry site.visit.cut s site.visit.id

variable {fuel : Nat} {ts : List Tree} {k : Invocation} {out : Output}

theorem internal (go : children fuel ts) (hit : Internal k ts) : accepted k := by
  induction hit generalizing fuel with
  | here =>
    cases fuel with
    | zero => contradiction
    | succ n => exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp go).1).1
  | nested _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp go).1).2
  | later _ ih =>
    cases fuel with
    | zero => contradiction
    | succ n => exact ih (Bool.and_eq_true_iff.mp go).2

theorem traced (ok : check fuel j out) : Traced j out := by
  obtain ⟨root,rest⟩ := Bool.and_eq_true_iff.mp ok
  rintro k (rfl|other)
  · exact history root
  · exact history (internal rest other)

theorem sites {policy : CodeC10OwnerTree.Policy}
    (all : Traced j out) (cert : CodeC10OwnerTree.Certified policy j out)
    (evidence : Evidence policy j out) : Sites j out := by
  intro p seen site hit
  obtain ⟨k,inTree,same,frame,s,_,first,_,event,_⟩ := evidence.2 p seen site hit
  refine ⟨k,inTree,same,?_⟩
  intro x free
  obtain ⟨u,cut,ran⟩ := (all k inTree).2.2 x free _ (Nat.le_of_lt frame.1)
  have pos := CodeC10OwnerMachine.executed (cert k inTree).1.1 first
  rw [CodeC10DeliveryPacket.state,pos] at cut
  cases Option.some.inj cut
  exact ⟨_,ran,event⟩

end SoraSwap.CodeC10TagOrdinary
