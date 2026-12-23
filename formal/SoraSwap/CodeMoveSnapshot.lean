/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveStorage

/-!
Check a recovered helper payment against typed storage. Malformed
keys, unknown asset identifiers and absent required records fail closed.
No validity condition is imposed on an unused state field.
-/
namespace SoraSwap.CodeMoveSnapshot
open CodeMoveSpec
open CodeMoveStorage
open CodeMoveBlocks (site)
open CodeMoveJournal (recorded Compatible)
open CodeMoveImage (Bundle)
open CodePolicy (Loaded)

variable {n : Nat} {files : List Loaded} {s : Snapshot} {c : Call n}

def verify (files : List Loaded) (s : Snapshot) (c : Call n) : Bool :=
  ready s c && decide (CodeMoveBatch.dispatch files (host s) c = some [recorded c])

def Supports (s : Snapshot) (c : Call n) :=
  match c.kind with
  | .cover => c.source ≠ c.destination ∧ read s .cover "" = some c.asset
  | .options => c.source ≠ c.destination ∧ read s .options "" = some c.asset
  | .margin => present s .vault c.market = true ∧ read s .collateral c.market = some c.asset
  | .perps => 0 < c.whole ∧ c.source ≠ c.destination ∧ s.convert c.whole = some c.quantity
  | _ => c.source ≠ c.destination

theorem accepts (ok : Bundle files) (pos : 0 < c.quantity) :
    verify files s c = true ↔ ready s c = true ∧ Compatible (host s) c := by
  rw [verify,Bool.and_eq_true,decide_eq_true_eq,CodeMoveJournal.matches_call ok _ _ pos]

theorem exact_check (ok : Bundle files) (pos : 0 < c.quantity) :
    verify files s c = true ↔ Supports s c := by
  rw [accepts ok pos]
  cases k : c.kind <;> simp [ready,Compatible,Supports,k,host,Nat.ne_of_gt pos]
  case cover => cases read s .cover "" <;> simp <;> grind
  case options => cases read s .options "" <;> simp <;> grind
  case margin =>
    constructor
    · rintro ⟨_,_,v,a⟩
      exact ⟨v,a⟩
    · rintro ⟨v,a⟩
      have presentA := (loaded a).1
      have loc {f : Field} (p : present s f c.market = true) :
          (location s f c.market).isSome = true := by
        unfold present at p
        cases eq : location s f c.market <;> simp [eq] at p ⊢
      simp [loc v,loc presentA,v,a,presentA]

theorem posted (ok : Bundle files) (pos : 0 < c.quantity) (yes : verify files s c = true)
    {auth : Ledger.Admit n} {u v : Ledger.State n}
    (paid : Ledger.step auth u (recorded c) = some v) :
    CodeMoveBatch.run files auth (host s) u [c] = some v := by
  have sent := (CodeMoveJournal.matches_call ok (host s) c pos).mpr ((accepts ok pos).mp yes).2
  simp [CodeMoveBatch.run,CodeMoveBatch.collect,sent,Ledger.run,paid]

/-- A successful margin payment with stable storage uses the exact
collateral record at this market, and also requires the vault key. -/
theorem collateral (ok : Bundle files) (pos : 0 < c.quantity) (yes : verify files s c = true)
    (margin : c.kind = .margin) :
    (∃ p raw, location s .vault c.market = some p ∧ s.db p = some raw) ∧
    ∃ p text xs x,
      location s .collateral c.market = some p ∧
      s.db p = some (StateRecord.pack (StateRecord.Shape.scalar .asset).digest xs) ∧
      xs = [x] ∧ MixedAtom.Verified s.codec.profile s.codec.network (.asset text) x ∧
      s.resolve text = some c.asset := by
  have data := (exact_check ok pos).mp yes
  rw [Supports,margin] at data
  obtain ⟨vault,asset⟩ := data
  obtain ⟨_,slot,p,text,xs,x,declared,path,pack,len,idx,atom,id⟩ := loaded asset
  constructor
  · simpa [present,Option.isSome_iff_exists,Option.bind_eq_some_iff,exists_comm] using vault
  · have schema :
        StateCell.select (site .margin).owner "MarketCollateralAsset" (some (.name c.market)) =
          some ⟨⟨"MarketCollateralAsset",some .name,.scalar .asset⟩,0,"",.asset⟩ := by
      change StateCell.select (site .margin).owner "MarketCollateralAsset" (some (.name "")) = _
      decide +kernel
    have eq := Option.some.inj (declared.symm.trans schema)
    subst slot
    refine ⟨p,text,xs,x,path,pack,?_,atom,id⟩
    change xs.length = 1 at len
    change xs[0]? = some x at idx
    cases xs <;> simp_all

end SoraSwap.CodeMoveSnapshot
