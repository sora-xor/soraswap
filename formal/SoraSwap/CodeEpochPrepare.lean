/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochAccounting

/-! Execute each C10 caller's argument setup through its linked jump.
Only live inputs are seeded. The host supplies the stored vault and the
asset fields through their typed reads. Amounts and the conditional
asset in submit_order come from the indicated earlier registers or slots. -/
namespace SoraSwap.CodeEpochPrepare
open CodeEpochBlocks (Program known load)
open CodeEpochMachine
open CodeC10Policy (Loaded)

inductive Route where
  | submit | cancelBid | cancelAsk | bidOut | bidRefund | askOut | askRefund
  deriving Repr, DecidableEq

def all : List Route := [.cancelBid,.cancelAsk,.bidOut,.bidRefund,.askOut,.askRefund,.submit]

def site : Route → Nat
  | .cancelBid => 576
  | .cancelAsk => 661
  | .bidOut => 4189
  | .bidRefund => 4213
  | .askOut => 4960
  | .askRefund => 4984
  | .submit => 5220

def width : Route → Nat
  | .cancelBid | .cancelAsk => 22
  | .submit => 16
  | _ => 23

def frame : Route → Nat
  | .cancelBid | .cancelAsk => 144
  | .submit => 176
  | _ => 304

def field : Route → Nat
  | .cancelBid | .bidRefund | .askOut => 29
  | .cancelAsk | .bidOut | .askRefund => 33
  | .submit => 0

def before (r : Route) : State :=
  let base := 512 - frame r
  ⟨site r - width r,fun i =>
    if i = 31 then .ptr base else
    match r,i with
    | .cancelBid,9 | .cancelAsk,9 | .submit,9 | .bidOut,3 | .bidRefund,2 => .qty
    | .submit,7 => .asset
    | _,_ => .missing,
    fun i => match r with
      | .askOut => if i = base + 80 then .qty else .missing
      | .askRefund => if i = base + 72 then .qty else .missing
      | _ => .missing,
    832,[]⟩

def advance (body : Program) (host : Host) : Nat → State → Option State
  | 0,s => some s
  | n+1,s => do
    let w ← body.fetch s.pc
    advance body host n (← step host s w)

def observe (body : Program) (r : Route) (host : Host) : Option (Nat × List Event) := do
  let after ← advance body host (width r + 1) (before r)
  return (after.pc,after.events.reverse)

def args (r : Route) : List Cell :=
  if r = .submit then [.authority,.field (.lit 28),.asset,.qty]
  else [.field (.lit 28),.authority,.field (.lit (field r)),.qty]

def events (r : Route) : List Event :=
  [.lookup (.lit 28)] ++ (if r = .submit then [] else [.lookup (.lit (field r))]) ++
    [.call (site r) .move (args r)]

def initialized : Host
  | .lookup (.lit 28) | .lookup (.lit 29) | .lookup (.lit 33) => some true
  | _ => none

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem setup (r : Route) :
    observe known r initialized = some (site r + 1,events r) := by
  cases r <;> decide +kernel

theorem replay {body : Program} {s t : State} {n : Nat} {h k : Host}
    (ran : advance body h n s = some t) :
    (∀ v ∈ s.events, v ∈ t.events) ∧
      ((∀ v ∈ t.events, CodeEpochReplay.query v → h v = k v) → advance body k n s = some t) := by
  induction n generalizing s with
  | zero =>
    cases Option.some.inj ran
    exact ⟨fun _ v => v,fun _ => rfl⟩
  | succ n ih =>
    rw [advance] at ran ⊢
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ran ⊢
    obtain ⟨w,fetched,u,first,last⟩ := ran
    obtain ⟨pre,change⟩ := CodeEpochReplay.next (k := k) s w first
    obtain ⟨post,tail⟩ := ih last
    exact ⟨fun v mem => post _ (pre v mem),fun same =>
      ⟨w,fetched,u,change (fun v mem => same v (post v mem)),tail same⟩⟩

theorem actual {x : Loaded} (ok : CodeEpochImage.Checked x) (r : Route) {h : Host}
    (vault : h (.lookup (.lit 28)) = some true)
    (coin : r ≠ .submit → h (.lookup (.lit (field r))) = some true) :
    observe (load x.file) r h = some (site r + 1,events r) := by
  rw [ok.code]
  have ran := setup r
  simp only [observe,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,
    Prod.mk.injEq] at ran ⊢
  obtain ⟨t,go,pc,log⟩ := ran
  refine ⟨t,(replay go).2 ?_,pc,log⟩
  intro v hit asked
  have mem : v ∈ events r := log ▸ List.mem_reverse.mpr hit
  cases r <;> simp [events,field] at mem coin <;>
    grind [initialized,CodeEpochReplay.query]

theorem inventory {x : Loaded} (ok : CodeEpochImage.Checked x) :
    CodeEpochMove.calls (load x.file) = all.map site := by
  rw [CodeEpochMove.callers ok.code]
  rfl

end SoraSwap.CodeEpochPrepare
