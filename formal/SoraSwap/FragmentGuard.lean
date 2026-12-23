/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReverseSweep

/-! Executable whole-field check, including the no-backslash and
no-fitting-literal fast paths. -/
namespace SoraSwap.FragmentGuard
open Privacy (Bytes)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)
open ClientEcho.Projection (selected)
open SigningBoundary (Seed der)
open SeedEcho.Projection (base64 lower)
open SeedCompact (compact)
open CurlPrefixes (words)
open OutputEscapes (decode next)

open EscapeRestarts (allStarts)
open SeedApproval (guard)

def fits (c : Codecs) (k : Credentials) (n : Nat) :=
  (words c k).any fun w => decide (w.length ≤ n)

def check (c : Codecs) (k : Credentials) (raw : Bytes) :=
  guard c k raw &&
    (!(raw.contains 92) || !(fits c k raw.length) || (ReverseSweep.run c k raw).isSome)

variable {c : Codecs} {k : Credentials} {key : Seed} {part raw view : Bytes}

theorem short (len : raw.length < 32) : SeedEcho.Safe key raw := by
  have hex (x : Bytes) : (CanonicalRequest.hex x).length = 2 * x.length := by
    induction x with
    | nil => rfl
    | cons b bs ih =>
      unfold CanonicalRequest.hex at *
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,CanonicalRequest.hexPair,
        List.length_nil]
      omega
  have enc (x : Bytes) : (base64 x).length = 4 * ((x.length + 2) / 3) := by
    simp only [base64,List.length_map,String.length_toList,(SignatureEncoding.shape _).1]
  unfold SeedEcho.Safe
  refine ⟨?_,?_,?_,?_⟩ <;> intro sub <;> have h := sub.length_le
  · rw [key.property] at h
    omega
  · rw [List.length_dropLast,enc,key.property] at h
    omega
  · rw [enc,SigningBoundary.der_length] at h
    omega
  · rw [hex,key.property,List.length_map] at h
    omega

theorem noneFit (bound : raw.length ≤ ClientEcho.Projection.maximum)
    (small : fits c k raw.length = false) :
    allStarts (guard c k) raw = true := by
  apply EscapeRestarts.fragments.mpr
  intro xs sub
  have sz := sub.length_le
  have dec := OutputEscapes.decode_size xs
  have no : ∀ w ∈ words c k, raw.length < w.length := by
    simpa [fits] using small
  have few {t key} (mem : ClientEcho.Seed c k t)
      (p : SigningKeys.Projection.parse .secret t = some key) : xs.length < 32 := by
    have h := no key.val (CurlPrefixes.selected_iff.mpr (.inr ⟨t,mem,key,p,rfl⟩))
    rw [key.property] at h
    omega
  apply SeedApproval.checked.mpr
  refine ⟨CurlPrefixes.single.mpr ⟨Nat.le_trans sz bound,?_,?_⟩,?_⟩
  · intro t m
    have h := no _ (CurlPrefixes.selected_iff.mpr (.inl ⟨t,m,rfl⟩))
    constructor <;> intro hit <;> have le := hit.length_le <;> omega
  · intro t m key p
    have h := few m p
    exact ⟨short h,short (by omega)⟩
  · simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
    apply SeedScreen.checked.mpr
    intro t m key p
    have h := few (ClientEcho.seeds_iff.mp m) p
    exact SeedScreen.short (by omega) key

theorem exactCheck :
    check c k raw = true ↔ allStarts (guard c k) raw = true := by
  rw [check,Bool.and_eq_true]
  constructor
  · rintro ⟨full,pass⟩
    have base := (ReverseWindow.passes.mp full).1
    simp only [Bool.or_eq_true,Bool.not_eq_true',Option.isSome_iff_exists] at pass
    rcases pass with (h|h)|⟨q,h⟩
    · have no : 92 ∉ raw := by simpa using h
      rwa [EscapeRestarts.one no]
    · exact noneFit base.1 h
    · exact ((ReverseSweep.complete ⟨Nat.le_refl _,base⟩).1 q h).2
  · intro all
    have full := (Bool.and_eq_true_iff.mp all).1
    have base := (ReverseWindow.passes.mp full).1
    exact ⟨full,Bool.or_eq_true_iff.mpr (.inr (Option.isSome_iff_exists.mpr
      ((ReverseSweep.complete ⟨Nat.le_refl _,base⟩).2 all)))⟩

theorem fragments :
    check c k raw = true ↔
      ∀ bs, List.IsInfix bs raw → SeedScreen.passed c k [(true,bs)] = true := by
  rw [exactCheck,EscapeRestarts.fragments]

open CurlRelease.Projection (codecs)

def Protected (c : Codecs) (k : Credentials) (raw : Bytes) :=
  CurlRelease.Guarded c k raw ∧
    ∀ token, ClientEcho.Seed (codecs c) k token → ∀ sk,
      SigningKeys.Projection.parse .secret token = some sk →
      ∀ bs, CurlRelease.Reading raw bs → SeedScreen.Hidden sk bs

theorem protectedPart (ok : check (codecs c) k raw = true) (inside : List.IsInfix part raw) :
    Protected c k part := by
  have pass := fragments.mp ok _ inside
  refine ⟨?_,?_⟩
  · simpa using (CurlRelease.scan (SeedApproval.checked.mp pass).1).2
  · intro token sel sk p bs read
    have screen : SeedScreen.Screened sk part := by
      simpa using SeedScreen.selectedKey pass sel p
    intro wire msg h spell
    exact SeedScreen.hidden (SeedScreen.reading screen read) h spell

theorem signer {s : String} (bound : SignerWire.Bound s key)
    (ok : check (codecs c) (SignerWire.credentials s) raw = true)
    (inside : List.IsInfix part raw) : SignerWire.Safe c s key part := by
  apply SignerWire.protects bound
  exact (SignerWire.passes bound).mpr
    (SeedApproval.prefixes.mp (EscapeRestarts.narrow (exactCheck.mp ok) inside))

theorem original (ok : check c k raw = true) : guard c k raw = true := by
  exact (Bool.and_eq_true_iff.mp ok).1

end SoraSwap.FragmentGuard
