/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedDispatch
import SoraSwap.SeedIntervals
import SoraSwap.SeedFields

/-! Characterize the strengthened curl check by a fresh scan at each
possible write boundary. The same public field guard is applied to
the console network and its optional signer endpoint. -/
namespace SoraSwap.SeedApproval
open Privacy (Bytes)
open ClientEcho (Credentials)
open ClientEcho.Projection (selected stream)
open ResponseTokens (Codecs)
open CurlRelease (Capture)
open CurlRelease.Projection (files codecs outputs)
open CurlDelivery (targets)
open SeedScreen (clear passed)
open SeedFields (allowed Safe)
open CurlDispatch (views)
open CurlJoined (select)

def guard (c : Codecs) (k : Credentials) (raw : Bytes) :=
  CurlPrefixes.guard c k raw && clear (selected c k) raw

variable {c : Codecs} {k : Credentials} {paths : List String} {fd : Option Bytes}
    {raw : Bytes} {out : List Bytes} {x : Capture} {curlOK fanoutOK : Bool}

theorem prefixes : guard c k raw = true ↔
    ∀ bs, List.IsPrefix bs raw → passed c k [(true,bs)] = true := by
  rw [guard,Bool.and_eq_true,CurlPrefixes.guard_iff,SeedIntervals.prefixes]
  simp only [passed,Bool.and_eq_true,stream,List.append_nil]
  exact ⟨fun h bs pre => ⟨h.1 bs pre,h.2 bs pre⟩,fun h =>
    ⟨fun bs pre => (h bs pre).1,fun bs pre => (h bs pre).2⟩⟩

theorem checked {fs : List (Bool × Bytes)} : passed c k fs = true ↔
    ClientEcho.Projection.passed c k fs = true ∧ clear (selected c k) (fs.map Prod.snd).flatten = true := by
  rw [passed,Bool.and_eq_true]
  apply and_congr_right
  intro ok
  simp only [ClientEcho.Projection.passed,Bool.and_eq_true] at ok
  rw [ClientEcho.bytes_read ok.1.1.1]

theorem exactDispatch :
    SeedDispatch.dispatch paths c k fd x curlOK fanoutOK = some out ↔
    fd = some (CurlBinding.Projection.descriptor k.login) ∧
    passed (codecs c) k (files x) = true ∧
    (∀ f ∈ files x, passed (codecs c) k [f] = true) ∧
    (curlOK = true → fanoutOK = true) ∧ out = outputs x ∧
    (targets paths).length = out.length ∧
    (∀ b ∈ out, guard (codecs c) k b = true) ∧
    ∀ keep ∈ views paths,
      guard (codecs c) k (select keep ((targets paths).zip out)) = true := by
  rw [SeedDispatch.accepted,CurlDispatch.accepted,CurlRelease.released_iff]
  simp only [checked,guard,Bool.and_eq_true,SeedDispatch.test,List.map_cons,List.map_nil,
    List.flatten_cons,List.flatten_nil,List.append_nil]
  constructor
  · rintro ⟨⟨⟨auth,all,one,fan,eq⟩,count,body,group⟩,more,each,single,combined⟩
    exact ⟨auth,⟨all,more⟩,fun f m => ⟨one f m,each f m⟩,fan,eq,count,
      fun b m => ⟨body b m,single b m⟩,fun g m => ⟨group g m,combined g m⟩⟩
  · rintro ⟨auth,⟨all,more⟩,each,fan,eq,count,single,group⟩
    exact ⟨⟨⟨auth,all,fun f m => (each f m).1,fan,eq⟩,count,fun b m => (single b m).1,
      fun g m => (group g m).1⟩,more,fun f m => (each f m).2,fun b m => (single b m).2,
      fun g m => (group g m).2⟩

def endpoint (trim : String → String) (secret network : String) (url : Option String)
    (reserved : Bool) : Option (String × Option String) :=
  if allowed trim secret (url.elim .absent .text) && allowed trim secret (.text network) then
    some (network, if reserved then none else url)
  else none

theorem binding {trim : String → String} {secret network : String} {url : Option String}
    {reserved : Bool} {result : String × Option String} :
    endpoint trim secret network url reserved = some result ↔
    (∀ u, url = some u → Safe trim secret u) ∧ Safe trim secret network ∧
    result = (network, if reserved then none else url) := by
  have cond (flag : Bool) (v : String × Option String) :
      (if flag then some v else none) = some result ↔ flag = true ∧ result = v := by
    cases flag <;> simp [eq_comm]
  rw [endpoint,cond,Bool.and_eq_true,SeedFields.approved,and_assoc]
  apply and_congr_left
  intro _
  cases url with
  | none => simp; rfl
  | some u => simp [SeedFields.approved]

end SoraSwap.SeedApproval
