/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterCustody
import SoraSwap.WriterKeyExamples
import SoraSwap.SigningCustodyExamples

/-!
Synthetic descriptor and file evidence for the existing DLMM deposit.
The two subprocess logs model a fresh sequence of descriptors starting
at three for each invocation. No real signing materials or OS logs.
-/
namespace SoraSwap.CustodyExamples
open SigningFiles (Bytes Attempt Writes)
open SigningCustodyExamples (sample permitted once)
open SignerProcess (Matches Ready Realized)
open KeyCustody (Observed Session Staged)
open PermitFunding (people)
open DlmmAuditExamples (accepted delivery policy history)
open KeyContinuityExamples (key decode file stage emittedKey)
open WriterExample (model row)
open FileCustody (Action)
open MultiSigner (events)

def allocate (start : Nat) (value : Bytes) : Attempt 7 :=
  if nonempty : 0 < value.length then once (start + 3) (by omega) value nonempty
  else .opened (start+3) value [] (some (sample 0)) (by
    have eq : value = [] := by simpa using nonempty
    rw [eq]
    exact .ready (permitted (by omega) 0))

def inputs (start : Nat) : List Bytes → List (Attempt 7)
  | [] => []
  | value :: rest => allocate start value :: inputs (start+1) rest

theorem allocated (values : List Bytes) (n : Nat) :
    Ready values (inputs n values) ∧ (SigningFiles.stage (inputs n values)).passed.isSome ∧
    ∀ slot ∈ (SigningFiles.stage (inputs n values)).acquired, n + 3 ≤ slot := by
  induction values generalizing n with
  | nil => exact ⟨⟨.nil,.nil⟩,rfl,by simp [inputs,SigningFiles.stage]⟩
  | cons value rest ih =>
    obtain ⟨⟨aligned,distinct⟩,sent,prior⟩ := ih (n+1)
    have above : n + 3 ∉ (SigningFiles.stage (inputs (n+1) rest)).acquired :=
      fun hit => by have := prior _ hit; omega
    simp only [inputs,allocate]
    split
    all_goals
      refine ⟨⟨.cons rfl aligned,List.nodup_cons.mpr ⟨above,distinct⟩⟩,?_,?_⟩
      · simpa only [once,SigningFiles.stage,Option.isSome_map] using sent
      · exact List.forall_mem_cons.mpr ⟨Nat.le_refl _,fun _ hit => Nat.le_trans (by omega) (prior _ hit)⟩

def session : Session := ⟨7,fun _ => none,inputs 0,inputs 0⟩
def logs : WriterCustody.Sessions people := fun _ _ _ => session

theorem observed {p : SignerTimeline.Population} {j : Nat} (d : BrowserSubmission.Delivery (p.context j)) :
    Observed (p := p) (j := j) d session := by
  constructor
  · exact fun values _ _ _ => ⟨(allocated values 0).1,(allocated values 0).2.1⟩
  · exact fun values _ _ _ => ⟨(allocated values 0).1,(allocated values 0).2.1⟩
  · exact fun _ _ _ _ _ _ => rfl
  · exact fun _ _ _ _ _ _ => rfl

def record : Staged := ⟨9,3,
  [.link,.unlink,.append ⟨9,3⟩ ((KeyContinuity.content key).take 6),
    .acquire ⟨12,4⟩ true,.read ⟨12,4⟩ 0 6,.append ⟨12,4⟩ [17],.chmod 12 420,
    .append ⟨9,3⟩ ((KeyContinuity.content key).drop 6),.close ⟨9,3⟩],
  decode,false,file,file,key,stage key⟩

theorem stored :
    KeyCustody.Evidence people 0 accepted 0 delivery session ∧
    KeyCustody.Stored (people.secret 0) record ∧
    (KeyCustody.ending record).control.links = 1 ∧
    (KeyCustody.ending record).data = KeyContinuity.content key := by
  have h := KeyCustody.signedBy WriterKeyExamples.linked.2.2 (observed (p := people) (j := 0) delivery)
  have protectedFile := h.exportFile record ⟨DlmmKeyExamples.loaded,rfl,emittedKey,rfl⟩
  exact ⟨h,protectedFile,rfl,protectedFile.secret⟩

theorem removed :
    PrivateCleanup.Removed 9
      (FileCustody.run 9 (KeyCustody.ending record) (PrivateCleanup.remove 9 3 true)) := by
  have result := stored.2.1.remove _ KeyContinuityExamples.cleanup.1 rfl rfl stored.2.2.1 3
  have erased := result.2
  rw [FileCustody.run_append] at erased
  exact erased

theorem deposit {entries : List AssetAccess.Entry} {table : List AssetPath.Rule}
    (h : WriterCustody.Checked entries table AssetBindings.all) (hit : table.any WriterExample.present = true) :
    WriterCustody.Evidence logs policy (model entries table) LiquidityPostedExamples.opening history [] row [] := by
  exact h policy WriterExample.word (fun _ => SwapContinuityExamples.before) (fun _ => WriterExample.hub)
    LiquidityPostedExamples.opening history logs (fun _ _ d _ _ => observed d)
    (WriterExample.alignment hit) rfl rfl DlmmKeyExamples.coherent DlmmKeyExamples.checked
    (fun _ => rfl) [] row [] rfl

end SoraSwap.CustodyExamples
