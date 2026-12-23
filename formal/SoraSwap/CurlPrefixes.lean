/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientEcho
import SoraSwap.OutputCuts

/-!
Apply the cut test to the CLI's exact credential inventory. The only
binary variant that needs extra cuts is the raw seed. Hex digits and
standard Base64 cannot contain the first byte of an escape.
-/
namespace SoraSwap.CurlPrefixes
open Privacy (Bytes)
open ClientEcho (Credentials utf8)
open ClientEcho.Projection (expanded selected passed)
open SeedEcho.Projection (lower base64)
open SigningBoundary (der)
open OutputEscapes (decode)
open ResponseTokens (Codecs)
open OutputCuts (clear scan absent separates)

def words (c : Codecs) (k : Credentials) :=
  let seeds := (selected c k).filterMap (SigningKeys.Projection.parse .secret)
  (expanded c k).map utf8 ++ seeds.map Subtype.val

def guard (c : Codecs) (k : Credentials) (raw : Bytes) :=
  passed c k [(true,raw)] && scan (clear (words c k)) [] raw

variable {c : Codecs} {k : Credentials} {raw part n : Bytes}

private theorem digit (i : Nat) : (SignatureEncoding.digit i).toNat.toUInt8 ≠ 92 := by
  by_cases small : i < 63
  · exact (show ∀ j : Fin 63, (SignatureEncoding.digit j.val).toNat.toUInt8 ≠ 92 by
      decide +kernel) ⟨i,small⟩
  · simp only [SignatureEncoding.digit,ite_eq_right (by omega : ¬ i < 26),
      ite_eq_right (by omega : ¬ i < 52),ite_eq_right (by omega : ¬ i < 62),
      ite_eq_right (by omega : i ≠ 62)]
    decide

theorem encoded (x : Bytes) : 92 ∉ base64 x := by
  unfold base64 SignatureEncoding.encode
  rw [String.toList_ofList]
  have avoid (i : Nat) := Ne.symm (digit i)
  have pad : (92 : UInt8) ≠ '='.toNat.toUInt8 := by decide
  induction x using SignatureEncoding.emit.induct <;>
    simp only [SignatureEncoding.emit,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,
      not_or] at * <;> simp_all

theorem digits (x : Bytes) : 92 ∉ CanonicalRequest.hex x := by
  have no : ∀ i : Fin 16, (92 : UInt8) ≠ CanonicalRequest.digit false i.val := by decide +kernel
  intro mem
  obtain ⟨b,_,hit⟩ := List.mem_flatMap.mp mem
  have n := b.toNat_lt
  simp [CanonicalRequest.hexPair,no ⟨b.toNat / 16,by omega⟩,no ⟨b.toNat % 16,by omega⟩] at hit

theorem selected_iff : n ∈ words c k ↔
    (∃ t, ClientEcho.Covered c k t ∧ utf8 t = n) ∨
    (∃ token, ClientEcho.Seed c k token ∧ ∃ seed,
      SigningKeys.Projection.parse .secret token = some seed ∧ seed.val = n) := by
  simp only [words,List.mem_append,List.mem_map,List.mem_filterMap,
    ClientEcho.seeds_iff,ClientEcho.covered_iff]
  grind

theorem single :
    passed c k [(true,raw)] = true ↔ raw.length ≤ ClientEcho.Projection.maximum ∧
    (∀ t, ClientEcho.Covered c k t →
      ¬ List.IsInfix (utf8 t) raw ∧ ¬ List.IsInfix (utf8 t) (decode raw)) ∧
    (∀ t, ClientEcho.Seed c k t → ∀ key, SigningKeys.Projection.parse .secret t = some key →
      SeedEcho.Safe key raw ∧ SeedEcho.Safe key (decode raw)) := by
  simp [ClientEcho.passed_iff]

theorem initial (ok : guard c k raw = true) (earlier : List.IsPrefix part raw) :
    passed c k [(true,part)] = true := by
  obtain ⟨tail,rfl⟩ := earlier
  rw [guard,Bool.and_eq_true,single] at ok
  obtain ⟨⟨limit,text,keys⟩,boundaries⟩ := ok
  have unchanged {f : UInt8 → UInt8} {word}
      (boundary : ∀ a z, z.head? = some 92 → z.length ≤ 11 →
        clear (words c k) a z = true → separates f word a z)
      (raw : absent f word (part ++ tail)) (decoded : absent f word (decode (part ++ tail))) :
      absent f word part ∧ absent f word (decode part) :=
    ⟨OutputCuts.restrict raw (List.prefix_append _ _).isInfix,
      OutputCuts.prefix_safe boundary [] part tail raw decoded boundaries⟩
  have plain {word} (mem : word ∈ words c k)
      (full : ¬ List.IsInfix word (part ++ tail) ∧ ¬ List.IsInfix word (decode (part ++ tail))) :
      ¬ List.IsInfix word part ∧ ¬ List.IsInfix word (decode part) := by
    simpa only [absent,List.map_id] using unchanged (fun _ _ => OutputCuts.checked mem)
      (by simpa [absent] using full.1) (by simpa [absent] using full.2)
  have alphabet {word : Bytes} (no : 92 ∉ word)
      (full : ¬ List.IsInfix word (part ++ tail)) (decoded : ¬ List.IsInfix word (decode (part ++ tail))) :
      ¬ List.IsInfix word part ∧ ¬ List.IsInfix word (decode part) := by
    simpa only [absent,List.map_id] using
      unchanged (fun _ _ h _ _ => OutputCuts.ordinary (f := id) rfl no h)
        (by simpa [absent] using full) (by simpa [absent] using decoded)
  refine single.mpr ⟨by simp at limit; omega,fun t h => plain
    (selected_iff.mpr (.inl ⟨t,h,rfl⟩)) (text _ h),?_⟩
  intro t ht key parsed
  obtain ⟨⟨a,b,d,e⟩,⟨u,v,w,z⟩⟩ := keys _ ht key parsed
  have raw := plain (selected_iff.mpr (.inr ⟨t,ht,key,parsed,rfl⟩)) ⟨a,u⟩
  have short := alphabet (fun h => encoded key.val (List.dropLast_prefix _ |>.subset h)) b v
  have full := alphabet (encoded (der key)) d w
  have folded := unchanged
    (fun _ _ h _ _ => OutputCuts.ordinary (f := lower) rfl (digits key.val) h) e z
  exact ⟨⟨raw.1,short.1,full.1,folded.1⟩,⟨raw.2,short.2,full.2,folded.2⟩⟩

theorem guard_iff :
    guard c k raw = true ↔ ∀ p, List.IsPrefix p raw → passed c k [(true,p)] = true := by
  refine ⟨fun ok _ h => initial ok h,?_⟩
  intro all
  rw [guard,Bool.and_eq_true]
  refine ⟨all _ ⟨[],List.append_nil _⟩,OutputCuts.sufficient _ _ ?_⟩
  intro p earlier w mem
  obtain ⟨_,texts,seeds⟩ := single.mp (all _ earlier)
  rcases selected_iff.mp mem with ⟨t,h,rfl⟩ | ⟨t,h,key,parsed,rfl⟩
  · exact (texts _ h).2
  · exact (seeds _ h key parsed).2.1

end SoraSwap.CurlPrefixes
