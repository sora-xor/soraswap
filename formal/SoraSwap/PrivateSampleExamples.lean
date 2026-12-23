/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateSamples
import SoraSwap.CustodyExamples

/-! Synthetic records only. Keep actual secret material out of logs. -/
namespace SoraSwap.PrivateSampleExamples
open KeyContinuityExamples (key stage stamp)
open KeyContinuity (content)
open PrivateSamples (Gap Round Log check)
open FileCustody (Action run fresh)
open PrivateStage (Interleaved finished)
open CustodyExamples (record)
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000

def empty : Gap := ⟨[],[],[]⟩
def attempts : List Action :=
  [.acquire ⟨12,4⟩ true,.read ⟨12,4⟩ 0 6,.append ⟨12,4⟩ [17],.chmod 12 420]

def two (last : Gap) : Log :=
  let first := stamp 0 1
  let mid := stamp 6 2
  let done := stamp (content key).length 3
  ⟨first,[⟨empty,⟨first,first,(content key).take 6⟩⟩,
    ⟨⟨attempts,[],[]⟩,⟨mid,mid,(content key).drop 6⟩⟩],last,done,done⟩

theorem checked : check 9 3 key (two empty) = true := by decide +kernel

theorem posted :
    KeyCustody.Stored (PermitFunding.people.secret 0) record ∧
    KeyCustody.ending record = finished 1 (content key) := by
  have h := PrivateSamples.stored (p := PermitFunding.people) (j := 0)
    (d := DlmmAuditExamples.delivery) (a := record) DlmmKeyExamples.loaded rfl rfl rfl checked
  exact ⟨h,PrivateSamples.stable (PrivateSamples.verified checked) rfl⟩

/-- A link can appear and disappear within a gap. The two reads witness
    the state at their own instants only. -/
theorem transient : check 9 3 key (two ⟨[],[.link,.unlink],[]⟩) = true := by decide +kernel

/-- The file is back to a single link at close. The extra link at the
    first or second read still rules out these one-link samples. -/
theorem changed :
    check 9 3 key (two ⟨[.link],[.unlink],[]⟩) = false ∧
    check 9 3 key (two ⟨[],[.link],[.unlink]⟩) = false ∧
    check 9 3 key (two ⟨[],[.unlink],[.link]⟩) = false := by decide +kernel

theorem separate :
    let l := two ⟨[],[.link],[.unlink]⟩
    KeyContinuity.Published 9 key l.file ∧ Interleaved 9 3 l.file.chunks (l.events 9 3) ∧
    check 9 3 key l = false :=
  ⟨KeyContinuityExamples.emittedKey,rfl,changed.2.1⟩

/-- A successful check and close can leave zero or multiple links.
    Access protection still holds. -/
theorem late :
    (let l := two ⟨[],[],[.unlink]⟩
     check 9 3 key l = true ∧ run 9 (fresh 9 3 1) (l.events 9 3) = finished 0 (content key)) ∧
    (let l := two ⟨[],[],[.link]⟩
     check 9 3 key l = true ∧ run 9 (fresh 9 3 1) (l.events 9 3) = finished 2 (content key)) := by
  decide +kernel

theorem denied :
    check 9 3 key (two ⟨[.chmod 9 420],[],[]⟩) = false ∧
    check 9 3 key (two ⟨[],[],[.copy ⟨9,3⟩ ⟨12,4⟩]⟩) = false ∧
    check 9 3 key (two ⟨[],[],[.close ⟨9,3⟩]⟩) = false ∧
    check 9 3 key {two empty with path := stamp 6 2} = false ∧
    check 9 3 (key ++ "0") (two empty) = false := by decide +kernel

end SoraSwap.PrivateSampleExamples
