/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Privacy
import NativeC10Example

/-!
Read a synthetic SALE trace across host and native channels. The strings
describe this example's observer. Native events and status come from the
handler transaction on the retained suffix.
-/
namespace SoraSwap.NativeC10PrivacyExample

open NativeC10Privacy
open NativeC10Example (batch mint domains fees handled start retained fresh)
open NativeC10Host.Example (layout)
open NativeProgramExample (opening)
open CodeC10HostQueue (Effect project)
open CodeC10Slices (captured Safe safeOfScan)
open ClientEcho (utf8)
open SigningFiles (Bytes)

def people : SignerTimeline.Population :=
  ⟨id,fun _ => ⟨List.replicate 32 0,by simp⟩,fun _ => ⟨List.replicate 32 0,by simp⟩,
    fun _ => id,fun _ _ => [],fun _ _ _ => none⟩
def codecs : ResponseTokens.Codecs := ⟨id,id,id⟩
def credentials (t : String) : ClientEcho.Credentials := ⟨none,none,[t]⟩

def names : CodePublicFrame.Names 2 :=
  ⟨fun _ => "unit",fun i => if i = 0 then "Payer" else "Vault"⟩

def host (es : List (Effect 2)) : CodeC10HostCapture.Trace 2 :=
  let ops := es.filterMap (fun e => project e.instruction)
  let extras := ops.map fun o => match o.action with
    | .registerOnce => ["SALE","29","1","soraswap.universal"]
    | .transfer .. => [""]
    | _ => []
  ⟨CodeC10Privacy.projected names ops extras,es,es.filterMap fun e => fees.gas e.instruction⟩

def encodeEvent : Iroha.LedgerEvent → Option Bytes
  | .mint dst _ => some (utf8 ("mint" ++ toString dst.account.id))
  | .move _ dst _ => some (utf8 ("move" ++ toString dst.account.id))
  | _ => none

def encodeStatus : Option Iroha.Err → Option Bytes
  | none => some (utf8 "ok")
  | some .policy => some (utf8 "policy")
  | _ => none

def wire : Codec 2 :=
  ⟨⟨fun e => some (utf8 ("@" ++ toString e.origin.authority)),
      fun q => some (utf8 ("q" ++ toString q))⟩,encodeEvent,encodeStatus⟩

def files (xs : List String) := xs.map fun s => (true,utf8 s)
def view := attach layout domains opening (host batch)
def permit (t : String) := approve codecs (credentials t) (p := people) [] [] [t] wire
def receipt : NativeC10Transaction.Record :=
  ⟨none,NativeEffects.trace (NativeDirect.segments NativeProgramExample.rows)⟩

theorem staged :
    CodeC10HostBatch.stage (some fresh) fees start batch = some (retained,(host batch).gas) ∧
    (host batch).rows = CodeC10HostLimits.suffix start retained ∧
    (host batch).packets.length = batch.length := by
  exact ⟨NativeC10Example.staged.1,rfl,rfl⟩

theorem attached : view = ⟨host batch,some receipt⟩ := by
  unfold view attach
  rw [show (host batch).rows = batch from rfl,NativeC10Transaction.settled handled]
  rfl

-- The host supplies the name in the registration frame, the transfer
-- authority and the gas quote. The native result supplies an account
-- digit from the chosen event and the status of the entire transaction.
def lead : List Slice :=
  [⟨.host (.calls .frame),4,4⟩,⟨.host (.queued 2),1,1⟩,⟨.host (.price 2),1,1⟩]
def tailParts (index : Nat) : List Slice := [⟨.event index,4,1⟩,⟨.status,0,2⟩]
def good := lead ++ tailParts 1
def mixed := lead ++ tailParts 2
def reads := files ["SAL","E0","","30o","k"]

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem approved :
    select wire view good = some (utf8 "SALE030ok") ∧
    permit "SALE031" view good reads = true ∧
    permit "SALE031" view good (files ["SALE030ok"]) = true ∧
    permit "SALE031" view good (files ["SALE030"]) = false ∧
    permit "SALE031" view good (reads ++ [(false,[])]) = false := by
  rw [attached]
  decide +kernel

theorem protectedPrefixes :
    select wire view good = some (captured reads) ∧
    (captured reads).length = (good.map Slice.count).sum ∧
    ∀ bs, List.IsPrefix bs (captured reads) → Safe codecs (p := people) [] [] ["SALE031"] bs := by
  obtain ⟨eq,_,scans⟩ := approval.mp approved.2.1
  exact ⟨eq,(lengths eq).1,fun bs cut => safeOfScan (scans bs cut)⟩

theorem crossed :
    permit "SALE031" view lead (files ["SALE03"]) = true ∧
    permit "SALE031" view (tailParts 2) (files ["1ok"]) = true ∧
    select wire view mixed = some (utf8 "SALE031ok") ∧
    permit "SALE031" view mixed (files ["SALE03","1ok"]) = false ∧
    permit "SALE031" view mixed (files ["SA","LE0","31","ok"]) = false ∧
    permit "other" view mixed (files ["SALE03","1ok"]) = true := by
  rw [attached]
  decide +kernel

theorem bounds :
    permit "SALE031" view [⟨.event 2,5,0⟩] [] = true ∧
    select wire view [⟨.event 2,5,1⟩] = none ∧
    select wire view [⟨.event 4,0,0⟩] = none ∧
    permit "SALE031" view [⟨.event 0,0,0⟩] [] = false ∧
    permit "SALE031" view (good ++ [⟨.status,2,1⟩]) reads = false := by
  rw [attached]
  decide +kernel

def secondMint := attach layout domains opening (host (batch ++ [mint]))
def unresolved := attach layout (fun _ => none) opening (host batch)

/-- The fifth effect is retained but exceeds the Once grant. Its gas
quote and the policy rejection are observable. No native events survive
the rollback. A missing domain instead prevents a result altogether. -/
theorem rollback :
    secondMint.outcome = some ⟨some .policy,[]⟩ ∧
    permit "SALE031" secondMint [⟨.host (.price 4),1,1⟩,⟨.status,0,6⟩]
      (files ["3p","olicy"]) = true ∧
    select wire secondMint [⟨.event 1,0,1⟩] = none ∧
    unresolved.outcome = none ∧
    select wire unresolved [⟨.status,0,0⟩] = none := by
  have hit : NativeC10Handlers.calls layout domains (host (batch ++ [mint])).rows =
      some (NativeProgramExample.calls 1 ++ [NativeProgramExample.issue]) := by rfl
  have failed := (NativeC10Transaction.rejected hit NativeProgramExample.exhausted.1).1
  unfold secondMint attach
  rw [failed]
  exact ⟨rfl,by decide +kernel,rfl,rfl,rfl⟩

end SoraSwap.NativeC10PrivacyExample
