/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerWire
import SoraSwap.EventStream

/-! Bound the history needed to detect a seed in a larger Base64 payload.
Every complete pattern includes a full aligned block. Thus both stages of
the scan can succeed inside the same bounded window. -/
namespace SoraSwap.SeedWindow

open Privacy (Bytes)
open SigningBoundary (Seed)
open SeedEcho.Projection (base64)
open SeedBlocks (blocks)
open SeedFraming (patterns piece)
open SeedCompact (compact)
open EventStream.Projection (suffix)

variable {k : Seed} {w seen line : Bytes}

theorem small (mem : w ∈ patterns k) : w.length ≤ 44 := by
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  simp only [piece,List.length_take]
  split <;> omega

theorem aligned (mem : w ∈ patterns k) :
    ∃ b ∈ blocks k, List.IsInfix b w := by
  obtain ⟨r,hr,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨p,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  let i := if r = 0 then 0 else 3-r
  let pre := List.replicate r p.toUInt8 ++ k.val.take i
  let mid := (k.val.drop i).take 30
  let post := (k.val.drop i).drop 30 ++ [(s * (if r = 0 then 64 else 16)).toUInt8]
  simp at hr
  have ix : i ∈ [0,1,2] := by simp [i]; split <;> omega
  have lo : pre.length = if r = 0 then 0 else 3 := by
    simp only [pre,List.length_append,List.length_replicate,List.length_take,k.property,i]
    split <;> omega
  have long : mid.length = 30 := by
    simp only [mid,List.length_take,List.length_drop,k.property]
    simp at ix
    omega
  have h₁ : pre.length % 3 = 0 := by rw [lo]; split <;> decide
  have h₂ : mid.length % 3 = 0 := by rw [long]
  have shape (x : Bytes) : (base64 x).length = 4 * ((x.length + 2) / 3) := by
    simp only [base64,List.length_map,String.length_toList,(SignatureEncoding.shape _).1]
  have lo' := shape pre
  have sz : (base64 mid).length = 40 := by rw [shape,long]
  have first : r ≤ (base64 pre).length := by split at lo <;> omega
  have bound : ((base64 pre).drop r).length + (base64 mid).length ≤
      (if r = 2 then 44 else 43) := by
    rw [List.length_drop]
    split at lo <;> split <;> omega
  refine ⟨base64 mid,List.mem_map.mpr ⟨i,ix,rfl⟩,?_⟩
  have decomposition : pre ++ (mid ++ post) =
      List.replicate r p.toUInt8 ++ k.val ++
        [(s * (if r = 0 then 64 else 16)).toUInt8] := by
    simp only [pre,mid,post,← List.append_assoc,List.take_append_drop]
    rw [List.append_assoc _ (k.val.take i), List.take_append_drop]
  rw [piece,← decomposition,SeedBlocks.append h₁,SeedBlocks.append h₂,
    List.drop_append_of_le_length first, List.take_append, List.take_of_length_le (by omega),
    List.take_append,List.take_of_length_le (by omega)]
  exact ⟨_,_,List.append_assoc ..⟩

theorem stable (mem : w ∈ patterns k) : compact w = w := by
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
  refine (SeedCompact.unchanged ?_).1
  intro b h
  unfold piece at h
  exact SeedCompact.alphabet _ _ ((List.drop_suffix _ _).subset ((List.take_prefix _ _).subset h))

theorem avoided (ok : SeedScreen.found k seen = false) (mem : w ∈ patterns k) :
    ¬ List.IsInfix w seen := by
  intro inside
  have hit := SeedCompact.inside inside
  rw [stable mem] at hit
  obtain ⟨b,bm,sub⟩ := aligned mem
  exact Bool.noConfusion (ok.symm.trans (SeedScreen.detected.mpr
    ⟨⟨b,bm,sub.trans hit⟩,⟨w,mem,hit⟩⟩))

theorem extend (limit : w.length ≤ 256) (clean : ¬ List.IsInfix w seen)
    (now : ¬ List.IsInfix w (suffix 256 seen ++ line)) :
    ¬ List.IsInfix w (seen ++ line) := by
  intro hit
  rcases List.infix_append_iff.mp hit with h | h | ⟨l,r,rfl,old,new⟩
  · exact clean h
  · exact now (List.infix_append_iff.mpr (.inr (.inl h)))
  · rw [List.length_append] at limit
    exact now (List.infix_append_iff.mpr
      (.inr (.inr ⟨l,r,rfl,EventStream.retained old (by omega),new⟩)))

/-- The same bound works for raw key bytes, private records, and textual
spellings. Larger opaque credentials are outside this cross-line result. -/
inductive Sensitive (k : Seed) : Bytes → Prop where
  | binary : Sensitive k k.val
  | privateDer : Sensitive k (SigningBoundary.der k)
  | encoded : Sensitive k (base64 k.val)
  | stripped : Sensitive k (base64 k.val).dropLast
  | encodedDer : Sensitive k (base64 (SigningBoundary.der k))
  | digits {x} : SeedEcho.Hex x k.val → Sensitive k x
  | embedded {x} : x ∈ patterns k → Sensitive k x

theorem bounds (h : Sensitive k w) : 0 < w.length ∧ w.length ≤ 256 := by
  cases h with
  | binary => rw [k.property]; decide
  | privateDer => rw [SigningBoundary.der_length]; decide
  | encoded =>
    simp only [base64,List.length_map,String.length_toList,(SignatureEncoding.shape _).1,k.property]
    decide
  | stripped => rw [(SeedEcho.padding k).2]; decide
  | encodedDer =>
    simp only [base64,List.length_map,String.length_toList,(SignatureEncoding.shape _).1,
      SigningBoundary.der_length]
    decide
  | digits hex =>
    have size {u v : Bytes} (ok : SeedEcho.Hex u v) : u.length = 2*v.length := by
      induction ok <;> simp only [List.length_nil,List.length_cons] <;> omega
    rw [size hex,k.property]
    decide
  | embedded mem => exact ⟨Nat.lt_of_lt_of_le (by decide) (SeedFraming.width mem),
      Nat.le_trans (small mem) (by decide)⟩

def Clean (k : Seed) (raw : Bytes) : Prop :=
  ∀ word, Sensitive k word → ¬ List.IsInfix word raw

theorem empty (key : Seed) : Clean key [] := by
  exact fun _ h hit => Nat.not_le_of_lt (bounds h).1 hit.length_le

theorem screened {s : String} {c : ResponseTokens.Codecs} (bound : SignerWire.Bound s k)
    (ok : SignerWire.check c (some s) seen = true) : Clean k seen := by
  have safe := ((SignerWire.protects bound ok).2 seen seen (List.prefix_refl _) .literal).2.1
  intro word form
  cases form with
  | binary => exact safe.1
  | privateDer => exact safe.2.1
  | encoded => exact safe.2.2.1
  | stripped => exact safe.2.2.2.1
  | encodedDer => exact safe.2.2.2.2.1
  | digits hex => exact safe.2.2.2.2.2 _ hex
  | embedded mem =>
    obtain ⟨_,_,choice,parsed⟩ := SignerWire.enrolled (c := c) bound
    have scanned := (SignerWire.passes bound).mp ok seen (List.prefix_refl _)
    have screen : SeedScreen.Screened k seen := by
      simpa using SeedScreen.selectedKey scanned choice parsed
    exact avoided screen.1 mem

theorem join (old : Clean k seen) (fresh : Clean k (suffix 256 seen ++ line)) :
    Clean k (seen ++ line) := by
  exact fun w h => extend (bounds h).2 (old w h) (fresh w h)

theorem inside (clean : Clean k seen) (sub : List.IsInfix line seen) : Clean k line := by
  exact fun w h hit => clean w h (hit.trans sub)

theorem hidden (clean : Clean k seen) : CurlRelease.Hidden k seen := by
  exact ⟨clean _ .binary,clean _ .privateDer,clean _ .encoded,clean _ .stripped,
    clean _ .encodedDer,fun _ h => clean _ (.digits h)⟩

theorem enclosing (clean : Clean k (compact seen)) : SeedScreen.Hidden k seen := by
  intro wire raw sub spelling leak
  obtain ⟨word,m,h⟩ := SeedFraming.embedded leak
  have hit := SeedCompact.retained spelling (SeedFraming.unpadded m) h
  exact clean word (.embedded m) (hit.trans (SeedCompact.inside sub))

end SoraSwap.SeedWindow
