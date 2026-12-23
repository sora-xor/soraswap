/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ProfileHistory
import SoraSwap.ProfileLogin

/-! Authorization is separate from the common key and file screen.
The fixed policy uses the operator's single configured Basic pair.
The server policy requires the exact optional input of the requested
environment, with no fallback when a profile is missing. -/
namespace SoraSwap.SettlementPrivacy

open PrincipalPrivacy (Selection screen basic outputs Protected Hidden)
open PrincipalAudit (Inputs)
open ProfileGuard (Registry)
open ProfileHistory (name audit)
open SignerTimeline (Population Event)
open CredentialBinding (Uses)
open ClientEcho (utf8)
open CurlRelease (Reading)
open Privacy (Bytes)

structure Policy extends Selection where
  registry : Option Registry

def fixed (a : Selection) : Policy := ⟨a,none⟩
def server (a : Selection) (r : Registry) : Policy := ⟨a,some r⟩

variable {p : Population} {a : Selection} {policy : Policy} {r : Registry}
    {ins : Inputs p} {es fs : List (Event p)} {e : Event p} {raw : Bytes}
    {k : Nat} {d : BrowserSubmission.Delivery (p.context k)}

def accept (policy : Policy) (ins : Inputs p) (es : List (Event p)) :=
  match policy.registry with
  | none => PrincipalPrivacy.accept policy.toSelection ins es
  | some profiles => screen policy.toSelection ins es &&
    (ProfileLogin.ready profiles && audit profiles ins es)

theorem fixed_exact :
    accept (fixed a) ins es = PrincipalPrivacy.accept a ins es := by
  rfl

theorem server_exact : accept (server a r) ins es = true ↔
    screen a ins es = true ∧ ProfileLogin.ready r = true ∧ audit r ins es = true := by
  simp only [accept,server,Bool.and_eq_true]

theorem append : accept policy ins (es ++ fs) = (accept policy ins es && accept policy ins fs) := by
  unfold accept
  cases policy.registry
  · exact PrincipalPrivacy.append
  · simp only [PrincipalPrivacy.screen_append,ProfileHistory.append]
    grind

theorem screened (ok : accept policy ins es = true) : screen policy.toSelection ins es = true := by
  unfold accept at ok
  split at ok
  · exact (PrincipalPrivacy.accepted.mp ok).1
  · exact (Bool.and_eq_true_iff.mp ok).1

theorem credentials (ok : accept policy ins es = true) :
    CredentialBinding.accept policy.derive es = true :=
  (PrincipalPrivacy.screened.mp (screened ok)).1

theorem publicData (ok : accept policy ins es = true)
    (seen : e ∈ es) (field : raw ∈ outputs ins e) : Protected policy.toSelection es raw :=
  PrincipalPrivacy.protect (screened ok) seen field

theorem privateKeys (ok : accept policy ins es = true)
    (seen : e ∈ es) (field : basic ins e = some raw) :
    ∀ part, List.IsInfix part raw → ∀ view, Reading part view →
      ∀ i, Uses es i ∨ i ∈ policy.idle → Hidden (p.secret i) view :=
  PrincipalPrivacy.basicHidden (screened ok) seen field

theorem submitted (ok : accept (server a r) ins es = true)
    (seen : Event.send k (.browser d) ∈ es) :
    ProfileHistory.Protected r (ins k) d.sent :=
  ProfileHistory.browser (server_exact.mp ok).2.2 seen

def Authorized (r : Registry) (ins : Inputs p) (e : Event p) (raw : Bytes) :=
  ∃ (k : Nat) (evt : BrowserSubmission.Event (p.context k)), ∃ sent selected pair,
    e = .send k evt ∧ evt.project = .call sent ∧
    r.lookup (name sent) = some selected ∧ selected.secret = some sent.call.secret ∧
    selected.basic = some pair ∧ ((ins k).destination sent).basic = some raw ∧
    raw = utf8 (ProfileProxy.joined pair) ∧ ProfileLogin.valid pair = true ∧
    ∀ other, ProfileLogin.valid other = true → raw = utf8 (ProfileProxy.joined other) → other = pair

/-- The private bytes come from the very profile whose key was used. -/
theorem origin (ok : accept (server a r) ins es = true)
    (seen : e ∈ es) (field : basic ins e = some raw) : Authorized r ins e raw := by
  have event := List.all_eq_true.mp (server_exact.mp ok).2.2 e seen
  cases e with
  | send k evt =>
    cases h : evt.project with
    | other => simp [basic,h] at field
    | call sent =>
      simp only [basic,h] at field
      simp only [ProfileHistory.inspect,h] at event
      obtain ⟨b,lookup,key,eq⟩ := ProfileHistory.selected event
      obtain ⟨pair,login,bytes⟩ := Option.map_eq_some_iff.mp (eq.symm.trans field)
      have valid := ProfileLogin.found (server_exact.mp ok).2.1 lookup
      rw [login] at valid
      refine ⟨k,evt,sent,b,pair,rfl,h,lookup,key,login,field,bytes.symm,valid,?_⟩
      intro other ready same
      exact Option.some.inj (ProfileLogin.bytes_injective (a := some other) (b := some pair)
        ready valid (congrArg some (same.symm.trans bytes.symm)))
  | _ => simp [basic] at field

theorem mismatch (seen : Event.send k (.browser d) ∈ es)
    (bad : ((ins k).destination d.sent).basic ≠
      (ProfileGuard.resolve r (name d.sent)).basic.map (fun pair => utf8 (ProfileProxy.joined pair))) :
    accept (server a r) ins es = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have checked : ProfileHistory.check r (ins k) d.sent = true :=
    List.all_eq_true.mp (server_exact.mp ok).2.2 _ seen
  exact bad (ProfileHistory.checked.mp checked).2.1

theorem single_when_configured (auth : accept (server a r) ins es = true)
    (matchesAll : ∀ e ∈ es, ∀ b, basic ins e = some b → PrincipalPrivacy.configured a b = true) :
    accept (fixed a) ins es = true :=
  PrincipalPrivacy.accepted.mpr ⟨(server_exact.mp auth).1,matchesAll⟩

theorem agreement (valid : ProfileLogin.ready r = true) (enrolled : accept (fixed a) ins es = true) :
    accept (server a r) ins es = audit r ins es := by
  have screenedAll : screen a ins es = true := (PrincipalPrivacy.accepted.mp enrolled).1
  change (screen a ins es && (ProfileLogin.ready r && audit r ins es)) = _
  rw [screenedAll,valid,Bool.true_and,Bool.true_and]

/-- Scanning the exact private bytes prevents substituting a key into the
joined Basic value, including keys used only by a later event. -/
theorem confidential (ok : accept (server a r) ins es = true)
    (seen : e ∈ es) (field : basic ins e = some raw) :
    Authorized r ins e raw ∧
    ∀ part, List.IsInfix part raw → ∀ view, Reading part view →
      ∀ i, Uses es i ∨ i ∈ a.idle → Hidden (p.secret i) view :=
  ⟨origin ok seen field,privateKeys ok seen field⟩

/-- An observed optional Basic input and the header built from it both
identify the selected pair uniquely among accepted login formats. -/
def UniqueLogin (r : Registry) (ins : Inputs p) (k : Nat)
    (d : BrowserSubmission.Delivery (p.context k)) :=
    ∃ b, r.lookup (name d.sent) = some b ∧ b.secret = some d.sent.call.secret ∧
      ((ins k).destination d.sent).basic = ProfileLogin.bytes b.basic ∧
      ∀ candidate, candidate.all ProfileLogin.valid = true →
        (((ins k).destination d.sent).basic = ProfileLogin.bytes candidate ∨
          ProfileProxy.authorization (ins k).codecs b.basic =
            ProfileProxy.authorization (ins k).codecs candidate) → b.basic = candidate

theorem uniqueLogin (ok : accept (server a r) ins es = true)
    (seen : Event.send k (.browser d) ∈ es) : UniqueLogin r ins k d := by
  obtain ⟨b,found,key,value⟩ := (submitted ok seen).1
  have valid := ProfileLogin.found (server_exact.mp ok).2.1 found
  refine ⟨b,found,key,value,?_⟩
  intro candidate format equal
  rcases equal with bytes|header
  · exact ProfileLogin.bytes_injective valid format (value.symm.trans bytes)
  · exact ProfileLogin.header_injective valid format header

end SoraSwap.SettlementPrivacy
