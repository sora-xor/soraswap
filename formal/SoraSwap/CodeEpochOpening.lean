/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEpochScan

/-! From the public settlement entry to the loop header, before any
index is consulted. Record the carry, offset and live stack slots.
The selected side total is kept separate from the matched volume. -/
namespace SoraSwap.CodeEpochOpening
open CodeEpochMachine
open CodeEpochBlocks (Program known load)
open CodeEpochReplay (query)
open CodeEpochOrder (stored scalar)
open CodeEpochSettle (Source value beginLog tick volume cross side archiveKey)
open CodeEpochScan (slots sp savedValues)
open CodeC10Policy (Loaded)

structure Snapshot where
  values : List Cell
  log : List Event
  deriving DecidableEq, Repr

def snapshot (s : State) : Snapshot :=
  ⟨[s.reg 31,s.reg 5,s.mem (sp+128)] ++ slots.map (fun i => s.mem (sp+i)),s.events.reverse⟩

def follow (body : Program) (h : Host) : Nat → State → Option Snapshot
  | 0,_ => none
  | n+1,s =>
    if s.pc = 4584 then some (snapshot s) else do
    let w ← body.fetch s.pc
    follow body h n (← step h s w)

def enter (body : Program) (h : Host) := follow body h 600 (initial (.root .settle))

def expected (src : Source) (bid : Bool) : Snapshot :=
  ⟨[.ptr sp,.lit 34,.lit 6,.id,.out 3840,stored 20,value src 68,.out 4509,.out 4536,
    .field (archiveKey 47),.out 3961,value src 69,.out 4523,value src (if bid then 70 else 71)] ++
      savedValues,
    beginLog src ++ [tick src,volume src] ++ cross src ++
      [.lookup (.lit 33),.call 4509 .assetScale [scalar 33],
       .lookup (.lit 29),.call 4523 .assetScale [scalar 29],
       .call 4536 .lot [value src 68,.out 4509,.out 4523],side 4541,.lookup (archiveKey 47)]⟩

variable {h k : Host} {fuel : Nat} {s : State} {body : Program} {out : Snapshot}

theorem stable (ok : follow body h fuel s = some out) :
    (∀ v ∈ s.events, v ∈ out.log) ∧
    ((∀ v ∈ out.log, query v → h v = k v) → follow body k fuel s = some out) := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ fuel ih =>
    rw [follow] at ok ⊢
    by_cases done : s.pc = 4584
    · rw [ite_eq_left done,Option.some.injEq] at ok
      subst out
      simp [done,snapshot]
    · rw [ite_eq_right done] at ok ⊢
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at ok ⊢
      obtain ⟨w,read,u,first,last⟩ := ok
      obtain ⟨pre,change⟩ := CodeEpochReplay.next (k := k) s w first
      obtain ⟨post,tail⟩ := ih last
      exact ⟨fun v hit => post _ (pre v hit),fun same =>
        ⟨w,read,u,change (fun v hit => same v (post v hit)),tail same⟩⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 50000000 in
theorem paths (src : Source) (bid : Bool) :
    enter known (CodeEpochFill.answers src bid true) = some (expected src bid) := by
  cases src <;> cases bid <;> decide +kernel

def Reads (src : Source) (bid : Bool) (h : Host) :=
  ∀ v ∈ (expected src bid).log, query v → CodeEpochFill.answers src bid true v = h v

theorem actual {x : Loaded} (ok : CodeEpochImage.Checked x) {src : Source} {bid : Bool}
    (same : Reads src bid h) : enter (load x.file) h = some (expected src bid) := by
  rw [ok.code]
  exact (stable (paths src bid)).2 same

end SoraSwap.CodeEpochOpening
