/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedScreen
import SoraSwap.CurlDispatch

/-! Add the embedded seed checks to every scan before the first
curl write. A rejected scan yields no entries even on a failed curl.
The order and bytes of all admitted jobs are unchanged. -/
namespace SoraSwap.SeedDispatch
open Privacy (Bytes)
open CurlDelivery (Entry Delivery targets deliver)
open CurlRelease (Capture Reading)
open CurlRelease.Projection (files codecs)
open CurlJoined (select)
open CurlDispatch (views Slice Viewed)
open ClientEcho (Credentials)
open ClientEcho.Projection (selected)
open ResponseTokens (Codecs)
open SeedScreen (clear Screened Hidden)
open SigningBoundary (Seed)

def test (c : Codecs) (k : Credentials) := clear (selected (codecs c) k)

def check (paths : List String) (c : Codecs) (k : Credentials)
    (x : Capture) (out : List Bytes) :=
  let scan := test c k
  scan ((files x).map Prod.snd).flatten &&
    (files x).all (fun f => scan f.2) && out.all scan &&
    (views paths).all (fun keep => scan (select keep ((targets paths).zip out)))

def dispatch (paths : List String) (c : Codecs) (k : Credentials) (fd : Option Bytes)
    (x : Capture) (curlOK fanoutOK : Bool) :=
  (CurlDispatch.dispatch paths c k fd x curlOK fanoutOK).filter (check paths c k x)

variable {paths : List String} {c : Codecs} {k : Credentials} {fd : Option Bytes}
    {x : Capture} {curlOK fanoutOK : Bool} {out : List Bytes} {d : Delivery}
    {token : String} {key : Seed} {raw view : Bytes}

theorem accepted :
    dispatch paths c k fd x curlOK fanoutOK = some out ↔
    CurlDispatch.dispatch paths c k fd x curlOK fanoutOK = some out ∧
    test c k ((files x).map Prod.snd).flatten = true ∧
    (∀ f ∈ files x, test c k f.2 = true) ∧
    (∀ b ∈ out, test c k b = true) ∧
    ∀ keep ∈ views paths, test c k (select keep ((targets paths).zip out)) = true := by
  simp [dispatch,Option.filter_eq_some_iff,check,and_assoc]

theorem rejected (bad : dispatch d.paths c k fd x curlOK fanoutOK = none) :
    deliver d (dispatch d.paths c k fd x curlOK fanoutOK) = (false,[]) := by
  rw [bad]
  rfl

theorem tested (ok : test c k raw = true) (mem : ClientEcho.Seed (codecs c) k token)
    (parsed : SigningKeys.Projection.parse .secret token = some key) : Screened key raw :=
  SeedScreen.checked.mp ok _ (ClientEcho.seeds_iff.mpr mem) key parsed

theorem capture (ok : dispatch paths c k fd x curlOK fanoutOK = some out)
    (mem : ClientEcho.Seed (codecs c) k token)
    (parsed : SigningKeys.Projection.parse .secret token = some key) :
    Screened key ((files x).map Prod.snd).flatten ∧
      (∀ f ∈ files x, Screened key f.2) ∧ ∀ b ∈ out, Screened key b := by
  obtain ⟨_,a,b,z,_⟩ := accepted.mp ok
  exact ⟨tested a mem parsed,fun f h => tested (b f h) mem parsed,fun r h => tested (z r h) mem parsed⟩

theorem emitted (ok : dispatch d.paths c k fd x curlOK fanoutOK = some out)
    (seen : Slice d.paths (deliver d (some out)).2 view)
    (mem : ClientEcho.Seed (codecs c) k token)
    (parsed : SigningKeys.Projection.parse .secret token = some key) : Screened key view := by
  obtain ⟨old,_,_,one,group⟩ := accepted.mp ok
  cases seen with
  | single hit pre =>
    rw [← old] at hit
    obtain ⟨ys,yes,_,payload,there,honest⟩ := CurlDispatch.entry hit
    cases Option.some.inj (yes.symm.trans old)
    exact SeedScreen.initial (tested (one _ there) mem parsed) (pre.trans honest.2.2.2)
  | @group _ keep _ hit choose pre =>
    have cut := CurlJoined.prefix_of_trace
      (CurlDelivery.delivered (d := d) (CurlDispatch.accepted.mp old).2.1) keep
    exact SeedScreen.initial (tested (group _ choose) mem parsed) (pre.trans cut)

theorem viewing (ok : dispatch d.paths c k fd x curlOK fanoutOK = some out)
    (seen : Viewed d.paths (deliver d (some out)).2 view)
    (mem : ClientEcho.Seed (codecs c) k token)
    (parsed : SigningKeys.Projection.parse .secret token = some key) : Hidden key view := by
  obtain ⟨_,_,part,how,sub⟩ := seen
  exact SeedScreen.hidden (SeedScreen.sub (SeedScreen.reading (emitted ok part mem parsed) how) sub)

open SignerTimeline (Population)
open CredentialBinding (Derive Uses)
open PrivateHistory (Observation event)

theorem signers {p : Population} {xs : List (Observation p)} {derive : Derive}
    {idle : List Nat} {text : List String}
    (history : PrivateHistory.passed derive xs = true)
    (account : InlineAccount.check derive k xs = true)
    (extra : PrivateCoverage.ready (p := p) (codecs c) k [] idle text = true)
    (ok : dispatch d.paths c k fd x curlOK fanoutOK = some out)
    (seen : Viewed d.paths (deliver d (some out)).2 view)
    (i : Nat) (use : Uses (xs.map event) i ∨ i ∈ idle) :
    CurlRelease.Hidden (p.secret i) view ∧
    (∀ word, SignerSpelling.Spelling (p.secret i) word → ¬List.IsInfix word view) ∧
    Hidden (p.secret i) view := by
  have stable := history
  rw [PrivateHistory.split_check,Bool.and_eq_true,PrivateHistory.stable_iff] at stable
  have provided := ((InlineAccount.check_iff stable.1).mp account).2
  have covered := PrivateCoverage.ready_iff.mp ((InlineEnrollment.reduction provided history).trans extra)
  obtain ⟨t,sel,parse⟩ := covered.2.1 i use
  have stronger : Hidden (p.secret i) view := viewing ok seen sel parse
  rw [← (accepted.mp ok).1] at seen
  obtain ⟨a,b⟩ := (CurlDispatch.checked_prefix history account extra seen).2.1 i use
  exact ⟨a,b,stronger⟩

end SoraSwap.SeedDispatch
