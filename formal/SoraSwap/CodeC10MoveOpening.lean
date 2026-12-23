/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MoveJournal
import SoraSwap.CodeMoveFootprint
import SoraSwap.CodeMoveConversion

/-!
Check the recovered transfer against the current C10 literal slots,
the typed state decoder and the numeric conversion used for perps.
The caller of the checker cannot supply the numeric conversion.
-/
namespace SoraSwap.CodeC10MoveOpening
open CodeMoveSpec
open CodeC10Moves (Bundle dispatch run)
open CodeC10Policy (Loaded)
open CodeMoveStorage (Field Snapshot read host present ready loaded location)
open CodeMoveJournal (Compatible recorded)
open CodeMoveSnapshot (Supports)
open CodeMoveOpening (keys staged journal)
open CodeMoveConversion (convert integer quantity)
open StatePoint (Store Proof commitment)
open CodeC10MoveJournal (agrees)
open NumericFrame (envelope parse)

variable {n : Nat} {files : List Loaded} {s : Snapshot} {c : Call n}
  {db : Store} {ps : List Proof} {es : List StateJournal.Event}

def index : Field → Nat
  | .cover => 46
  | .options => 40
  | .collateral => 24
  | .vault => 21

theorem selectors {file : CodeC10Image.File} {f : Field}
    (image : CodeC10Special.Verified file f.kind) :
    file.owner = (CodeMoveBlocks.site f.kind).owner ∧
    match f with
    | .vault => CodeC10Literals.mapName file (index f) f.label
    | _ => CodeC10Data.valid file ⟨index f,f.label,if f = .collateral then some 0 else none,
        index f + 1,.asset⟩ := by
  refine ⟨image.owner.trans (by cases f <;> rfl),?_⟩
  have fields := image.reads
  cases f <;> simp only [Field.kind,CodeC10Special.fields,decide_eq_true_eq] at fields
  · exact fields
  · exact fields
  · exact fields.1
  · exact fields.2.1

def typed (s : Snapshot) := {s with convert := convert}

def verify (files : List Loaded) (s : Snapshot) (c : Call n) : Bool :=
  decide (0 < c.quantity) && ready (typed s) c &&
    decide (dispatch files (host (typed s)) c = some [recorded c])

theorem exact_check (ok : Bundle files) :
    verify files s c = true ↔ 0 < c.quantity ∧ Supports (typed s) c := by
  rw [verify,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,and_assoc]
  apply and_congr_right
  intro pos
  rw [agrees ok _ _ pos]
  generalize typed s = q
  cases k : c.kind <;> simp [ready,Compatible,Supports,k,host,Nat.ne_of_gt pos]
  case cover => cases read q .cover "" <;> simp <;> grind
  case options => cases read q .options "" <;> simp <;> grind
  case margin =>
    constructor
    · rintro ⟨_,_,v,a⟩
      exact ⟨v,a⟩
    · rintro ⟨v,a⟩
      have presentA := (loaded a).1
      have loc {f : Field} (p : present q f c.market = true) :
          (location q f c.market).isSome = true := by
        unfold present at p
        cases eq : location q f c.market <;> simp [eq] at p ⊢
      simp [loc v,loc presentA,v,a,presentA]

theorem converted (ok : Bundle files) (pay : verify files s c = true)
    (k : c.kind = .perps) :
    0 < c.whole ∧ c.whole = Int.ofNat (c.quantity / 10^28) ∧
    c.quantity = c.whole.toNat * 10^28 ∧
    CodeMoveConversion.output (envelope (integer c.whole)) = some (envelope (quantity c.whole)) ∧
    parse (envelope (quantity c.whole)) = some (quantity c.whole) ∧
    NumericScalar.value (quantity c.whole) = .quantity c.quantity := by
  have support := ((exact_check ok).mp pay).2
  rw [Supports,k] at support
  obtain ⟨pos,_,cast⟩ := support
  change convert c.whole = some c.quantity at cast
  rw [CodeMoveConversion.exact] at cast
  split at cast
  · rename_i fits
    have amount := (Option.some.inj cast).symm
    refine ⟨pos,?_,amount,?_⟩
    · rw [amount,Nat.mul_div_cancel _ (by decide : 0 < 10^28)]
      exact (Int.toNat_of_nonneg (Int.le_of_lt pos)).symm
    · rw [amount]
      exact CodeMoveConversion.result (CodeMoveConversion.input.mpr ⟨fits.1,rfl⟩) pos
  · contradiction

def check (files : List Loaded) (s : Snapshot) (c : Call n) (root : StateRoot.Word)
    (es : List StateJournal.Event) (ps : List Proof) :=
  verify files s c && StateJournal.accepts root ps (journal s es c)

theorem bound (ok : Bundle files)
    (fits : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db ps)
    (pass : check files s c (commitment db) es ps = true) :
    verify files (staged s db es) c = true ∧
    StateJournal.Valid (StatePoint.read db) (journal s es c) ∧
    (ps.map Proof.path).Nodup ∧
    ∀ p, p ∈ ps.map Proof.path ↔ p ∈ StateJournal.needed (journal s es c) := by
  obtain ⟨pay,reads⟩ := Bool.and_eq_true_iff.mp pass
  obtain ⟨valid,distinct,required⟩ := StateJournal.sound fits reads safe
  have good := (exact_check ok).mp pay
  have support := (CodeMoveOpening.supported (s := typed s) (c := c) (es := es) valid).mpr good.2
  exact ⟨(exact_check ok).mpr ⟨good.1,support⟩,valid,distinct,required⟩

def query (k : Field × String) :=
  (index k.1,match k.1.key k.2 with | some (.name m) => some m | _ => none)

def lookups : CodeEpochMachine.Result ⊕ CodeMoveReceipt.Receipt n → List (Nat × Option String)
  | .inl _ => []
  | .inr r => CodeMoveFootprint.lookups r

set_option maxHeartbeats 2400000 in
theorem order (ok : Bundle files) {h : Host} (yes : outcome h c = .send) :
    (CodeC10MovePrivacy.observe files h c).map lookups = some ((keys c).map query) := by
  rw [CodeC10MovePrivacy.observed ok]
  have sends := send_iff.mp yes
  cases mode : CodeC10Moves.common c.kind with
  | some j =>
    have mem := CodeC10Moves.classified c.kind
    simp [mode] at mem
    rw [Option.map_some,lookups]
    cases k : c.kind <;> try (rw [keys,k]; rfl)
    all_goals simp [CodeC10Special.kinds,k] at mem
  | none =>
    rw [Option.map_some,lookups,CodeC10MovePrivacy.projected,yes]
    cases k : c.kind <;> simp [k] at sends
    all_goals simp only [CodeMoveFootprint.lookups,keys,CodeC10MovePrivacy.before,k]
    all_goals repeat' first | rfl | split
    all_goals simp_all

theorem private_records (ok : Bundle files) {t : Snapshot}
    (eq : CodeMoveFootprint.Same (typed s) (typed t) c) :
    CodeC10MovePrivacy.observe files (host (typed s)) c =
      CodeC10MovePrivacy.observe files (host (typed t)) c ∧
    dispatch files (host (typed s)) c = dispatch files (host (typed t)) c := by
  have reads : CodeMoveLedger.Reads (host (typed s)) (host (typed t)) c := by
    cases k : c.kind <;>
      simp [CodeMoveLedger.Reads,CodeMoveFootprint.Same,k,host] at eq ⊢
    all_goals grind
  simpa using CodeC10MovePrivacy.isolated ok (xs := [c]) (h := host (typed s))
    (g := host (typed t)) (by simpa)

theorem traced (ok : Bundle files)
    (fits : StatePoint.size db < 2^64) (safe : ¬ StateJournal.ConflictAt db ps)
    (pass : check files s c (commitment db) es ps = true) :
    let h := host (typed (staged s db es))
    CodeC10MovePrivacy.observe files h c = CodeC10MovePrivacy.observe files (host (typed s)) c ∧
    (CodeC10MovePrivacy.observe files h c).map lookups = some ((keys c).map query) ∧
    dispatch files h c = some [recorded c] := by
  obtain ⟨paid,valid,_⟩ := bound ok fits safe pass
  have eq := fun f m (hit : (f,m) ∈ keys c) =>
    CodeMoveOpening.same (CodeMoveOpening.agrees valid hit)
  have same : CodeMoveFootprint.Same (typed (staged s db es)) (typed s) c := by
    cases k : c.kind <;> simp only [CodeMoveFootprint.Same,k] <;> try trivial
    case cover => exact (eq .cover "" (by simp [keys,k])).2
    case options => exact (eq .options "" (by simp [keys,k])).2
    case margin =>
      have a := eq .collateral c.market (by simp [keys,k])
      exact ⟨a.1,(eq .vault c.market (by simp [keys,k])).1,a.2⟩
  have sent := of_decide_eq_true (Bool.and_eq_true_iff.mp paid).2
  refine ⟨(private_records ok same).1,order ok ?_,sent⟩
  rw [CodeC10Moves.dispatched ok,CodeMoveDecode.proposal] at sent
  cases a : outcome (host (typed (staged s db es))) c <;> simp_all

end SoraSwap.CodeC10MoveOpening
