/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlDispatch
import SoraSwap.CurlJoinedExamples

/-!
The initial capture pass is necessary. The second pass additionally
checks the delivery stream and all writes to each requested filename.
-/
namespace SoraSwap.CurlDispatchExamples
open CurlDispatch CurlJoinedExamples
open CurlDelivery (Delivery deliver)
open CurlBinding.Projection (read descriptor)
open Privacy (Bytes)

def decision (d : Delivery) (out err : Bytes) (payloads : List Bytes) :=
  let capture : CurlRelease.Capture := ⟨(true,out), (true,err), (true,[]), payloads.map (true, ·)⟩
  dispatch d.paths codec creds (read creds.login (some (descriptor creds.login))) capture true true

theorem separated_refused :
    scan [] [] [[97],[45],[98]] = some [[97],[45],[98],[],[]] ∧
    decision separated [] [] [[97],[45],[98]] = none ∧
    (deliver separated (decision separated [] [] [[97],[45],[98]])).2 = [] := by
  exact ⟨skipped_body.1,by decide +kernel,by decide +kernel⟩

theorem reordered_refused :
    scan [98] [] [[97]] = some [[97],[98],[]] ∧
    decision mixed [98] [] [[97]] = none ∧
    (deliver mixed (decision mixed [98] [] [[97]])).2 = [] := by
  exact ⟨reordered.1,by decide +kernel,by decide +kernel⟩

theorem same_path :
    receipt ∈ views separated.paths ∧
    (deliver separated (decision separated [] [] [[111],[45],[107]])).1 = true ∧
    CurlJoined.joined receipt
      (deliver separated (decision separated [] [] [[111],[45],[107]])).2 = [111,107] := by
  exact ⟨filename (name := "receipt") (by decide),by decide +kernel⟩

theorem partial_write :
    (deliver terminal (decision terminal [111,107] [33,63] [])).1 = false ∧
    CurlJoined.joined every (deliver terminal (decision terminal [111,107] [33,63] [])).2 =
      [111,107,33] := by
  decide +kernel

end SoraSwap.CurlDispatchExamples
