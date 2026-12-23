/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EmissionWriter

/-! Decidable membership in the modeled writer's output language.
Rebuild a single page per table, retaining all cells in order. This
test is independent of the issuer's honesty and does not certify the
observations themselves. -/
namespace SoraSwap.EmissionRecovery
open StateRoot (Bytes)
open EmissionInput (Projection Tables Trace aligned supported document)
open EmissionIdentity (Same recoverTrace)
open EmissionWriter (Reserve emit)
open EmissionProgram (program)
open EmissionBuffer (Program runFrom)
open ExportRecord (Record read write)

def single (t : Tables) : Tables :=
  ⟨[t.assets.flatten],[t.definitions.flatten],[t.incarnations.flatten]⟩

def pack (p : Projection) := {p with opening := single p.opening, closing := single p.closing}

def rebuild (r : Record) (ts : List Trace) : Projection :=
  ⟨r.cut.pin,r.cut.parent,r.cut.result,r.transactions.rows.map EmissionIdentity.delivery,r.events,
    ⟨[r.tables.funds],[r.tables.definitions],[r.tables.tokens]⟩,
    ⟨[r.tables.closingFunds],[r.tables.closingDefinitions],[r.tables.closingTokens]⟩,
    r.clock.header,ts,r.entries.zipWith EmissionIdentity.join r.paths⟩

def recover (r : Record) : Option Projection :=
  (r.clock.traces.mapM recoverTrace).map (rebuild r)

/-- Recheck all counts, widths and exact re-encoding, including any
entries a truncating zip could otherwise hide. -/
def check (r : Record) : Bool :=
  (recover r).any fun p => aligned p && EmissionOps.valid (program p) &&
    decide ((write r).length < 2^64 ∧ write (document p) = write r)

def possible (b : Bytes) := ∃ (p : Projection) (limit : Nat) (reserve : Reserve),
  emit p limit reserve = some b

variable {p : Projection} {r : Record} {limit : Nat} {reserve : Reserve} {b : Bytes}

theorem same (p : Projection) : Same p (pack p) := by
  constructor <;> simp [pack,single]

theorem recovered (ok : supported p = true) : recover (document p) = some (pack p) := by
  obtain ⟨seeds,paths⟩ := Bool.and_eq_true_iff.mp ok
  simp only [recover,document,EmissionIdentity.traces _ seeds,Option.map_some,rebuild,
    EmissionIdentity.deliveries,EmissionIdentity.checked _ paths]
  rfl

theorem length_from {out : Bytes} {steps : Program}
    (start : out.length < 2^64) (ok : runFrom limit reserve out steps = some b) :
    b.length < 2^64 := by
  induction steps generalizing out with
  | nil => rwa [← Option.some.inj ok]
  | cons x xs ih =>
    rw [runFrom,Option.bind_eq_some_iff] at ok
    obtain ⟨_,step,rest⟩ := ok
    obtain ⟨allowed,rfl⟩ := EmissionBuffer.write_iff.mp step
    exact ih (by rw [List.length_append]; exact allowed.1) rest

theorem length (ok : emit p limit reserve = some b) : b.length < 2^64 := by
  unfold emit at ok
  split at ok
  · exact length_from (out := []) (by decide) ok
  · contradiction

theorem reconstruction (ok : emit p limit reserve = some b) :
    (read b).bind recover = some (pack p) ∧ emit (pack p) limit reserve = some b := by
  obtain ⟨proj,wire,_⟩ := EmissionWriter.transport ok
  rw [wire,Option.bind_some,← EmissionWriter.repaginated (same p)]
  exact ⟨recovered (EmissionIdentity.success.mp proj).2.1,ok⟩

theorem complete (ok : emit p limit reserve = some (write r)) : check r = true := by
  obtain ⟨recovered,rebuilt⟩ := reconstruction ok
  rw [ExportRecord.roundtrip,Option.bind_some] at recovered
  obtain ⟨a,v,_,bytes⟩ := EmissionWriter.success.mp rebuilt
  simp only [check,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨_,recovered,⟨a,v⟩,length ok,bytes.symm⟩

theorem checked (ok : check r = true) :
    ∃ x, recover r = some x ∧ emit x (write r).length (fun _ _ => true) = some (write r) := by
  simp only [check,Option.any_eq_true,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨x,found,⟨a,v⟩,width,bytes⟩ := ok
  exact ⟨x,found,(EmissionWriter.exact width (fun _ _ _ => rfl)).mpr
    ⟨a,v,bytes.symm,Nat.le_refl _⟩⟩

theorem exact : check r = true ↔ possible (write r) := by
  constructor
  · intro ok
    obtain ⟨x,_,w⟩ := checked ok
    exact ⟨x,_,_,w⟩
  · rintro ⟨_,_,_,ok⟩
    exact complete ok

theorem open_iff :
    (read b).filter check = some r ↔ write r = b ∧ possible b := by
  rw [Option.filter_eq_some_iff,ExportRecord.exact,exact]
  constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩

theorem unique (ok : check r = true) :
    ∃ x, recover r = some x ∧ document x = r ∧
      ∀ y l f, emit y l f = some (write r) → Same x y := by
  obtain ⟨x,found,ran⟩ := checked ok
  have projection := (EmissionWriter.transport ran).2.1
  rw [ExportRecord.roundtrip] at projection
  exact ⟨x,found,(Option.some.inj projection).symm,
    fun _ _ _ h => (EmissionWriter.identical ran h).mp rfl⟩

end SoraSwap.EmissionRecovery
