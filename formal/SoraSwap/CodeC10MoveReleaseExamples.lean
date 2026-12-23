/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10MoveRelease

/-! Synthetic C10 receipts, identities and byte fragments. No signing,
    storage or network access. The signer tests cover any event for the
    chosen profile. -/
namespace SoraSwap.CodeC10MoveRelease.Examples
open CodeMoveSpec (Call Host)
open CodeC10Intervals (check)
open ClientEcho (Credentials utf8)
open CodeC10Policy (Loaded)

def names : CodePublicFrame.Names 2 :=
  ⟨fun _ => "A",fun i => if i = 0 then "chi" else "ps"⟩

def environment : Host := ⟨7,8,fun _ => true,fun _ => false,fun _ => none,fun _ => none⟩
def opening : Ledger.State 2 := ⟨fun _ => .unlimited,fun _ => 10^28,fun _ _ => 0⟩
def grant : Ledger.Admit 2 := fun _ _ => true
def pay : Call 2 := ⟨.auction,0,1,4,10^28,"unused",3⟩
def skip : Call 2 := {pay with quantity := 0}
def self : Call 2 := {pay with destination := 0}
def margin : Call 2 := {pay with kind := .margin,market := "xy"}
def perps : Call 2 := {pay with kind := .perps}

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem resolved :
    guarded pay (CodeC10Moves.request .auction pay).result = some (projected environment pay) ∧
    (projected environment pay).fields =
      [.positive 2858 (10^28) 34,.item (.account 0),.item (.account 1),.equal 2865 1 0,
       .item (.account 0),.item (.account 1),.item (.asset 4),.item (.quantity (10^28)),
       .item (.scope 0),.item (.write ⟨4,.transfer 0 1 (10^28)⟩)] ∧
    (projected environment skip).fields = [.positive 2858 0 34] ∧
    (projected environment self).final = .aborted 3 36 ∧
    (projected environment margin).fields =
      [.item (.lookup 24 (some "xy")),.item (.lookup 21 (some "xy")),.item (.table 17)] ∧
    (projected environment perps).fields =
      [.item (.account 0),.item (.account 1),.item (.whole 3),.item .convert,
       .item .allocate,.item (.table 25)] := by
  decide +kernel

theorem rendered :
    render names (projected environment pay) =
      utf8 "batch_amm.epoch_auction.move_asset_if_neededpositive28581340chipsequal2865pschichipsA10transferchipsA10return" ∧
    render names (projected environment perps) =
      utf8 "perps.perps_engine.move_asset_if_neededchips3convertallocate25abort251627965731" := by
  decide +kernel

/-- The successful skip is followed by a missing-funds refusal or a
    conversion abort. Neither capture contains the following call. -/
theorem truncated :
    reports grant environment opening [skip,pay,margin] =
      [projected environment skip,projected environment pay] ∧
    reports grant environment opening [skip,perps,pay] =
      [projected environment skip,projected environment perps] ∧
    reports grant environment opening [self,skip] = [projected environment self] := by
  decide +kernel

def people : SignerTimeline.Population :=
  ⟨id,fun i => ⟨List.replicate 32 i.toUInt8,by simp⟩,fun _ => ⟨List.replicate 32 0,by simp⟩,
    fun _ => id,fun _ _ => [],fun _ _ _ => none⟩
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def input (word : String) : Credentials := ⟨none,none,[word]⟩
def signerText (i : Nat) := SigningKeys.encode .secret true (people.secret i)
def permit (event : BrowserSubmission.Event (people.context 2)) (ids : List Nat) :=
  check codecs ⟨none,none,ids.map signerText⟩ (p := people) [.send 2 event] [3] [] [65]

theorem activeIdle (event : BrowserSubmission.Event (people.context 2)) :
    permit event [2,3] = true ∧ permit event [3] = false ∧ permit event [2] = false ∧
    check codecs (input (signerText 2)) (p := people) [.exposeKey 2] [] [] [65] = false := by
  simp only [permit,check,PrivateCoverage.ready,List.all_cons,List.all_nil,PrivateCoverage.covered]
  decide +kernel

def inspect (secret : String) (bytes : String) :=
  check codecs (input secret) (p := people) [] [] [secret] (utf8 bytes)

theorem split :
    inspect "chips" "chi" = true ∧ inspect "chips" "ps" = true ∧
    inspect "chips" "chips" = false ∧ inspect "chips" "chimps" = true ∧
    inspect "Q" "\\u00" = true ∧ inspect "Q" "51" = true ∧
    inspect "Q" "\\u0051" = false := by
  decide +kernel

/-- The literal backslash preceding a second backslash hides the start
    of a Unicode escape from a whole-message-only decoder. -/
theorem inside_escape :
    PrivateCoverage.scan codecs (input "Q") (p := people) [] [] ["Q"]
      [(true,utf8 "\\\\u0051")] = true ∧
    inspect "Q" "\\\\u0051" = false := by
  decide +kernel

/-- Two separately rendered account names give one sensitive word on
    the failed conversion path. The release check rejects that output. -/
theorem blocked_abort {files : List Loaded} (ok : CodeC10Moves.Bundle files) :
    release files grant environment opening [skip,perps,pay] names [] [] codecs
      (input "chips") (p := people) [] [] ["chips"] = none := by
  have capture := exact_output (xs := [skip,perps,pay]) (auth := grant) (s := opening)
    (h := environment) (names := names) (prior := []) (later := []) ok
  rw [CodeC10Moves.realized ok] at capture
  apply blocked (bs := utf8 "chips") capture ?_ .literal (word := "chips") ?_ (by simp)
  · decide +kernel
  · exact ⟨by decide,"chips",.file (by simp [input]),.inl rfl⟩

theorem unavailable :
    release [] grant environment opening [pay] names [] [] codecs
      (input "abc") (p := people) [] [] ["abc"] = none := by
  decide +kernel

end SoraSwap.CodeC10MoveRelease.Examples
