/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineKey

/-!
Exact correspondence of the scanner's two regular expressions to the
hex decoder. A key pair contributes only its first 32 bytes to the
seed check. Any public half of the right size is sufficient for redaction.
-/
namespace SoraSwap.InlineSpelling

open InlineKey (normalize bare token)
open SigningKeys (HexChar)
open SigningKeys.Projection (parse)
open SigningBoundary (Seed)

def Word (xs : List Char) : Prop :=
  xs.length = 64 ∧ ∀ c ∈ xs, HexChar c

def pair (xs ys : List Char) := String.ofList ("802640".toList ++ xs ++ ys)

def Marked (s body : String) := s = body ∨ s = "ed25519:" ++ body

def Frame (s t : String) (pub : Option String) : Prop :=
  ∃ xs, Word xs ∧ t = token xs ∧
    ((pub = none ∧ Marked s t) ∨
      ∃ ys, Word ys ∧ pub = some (token ys) ∧ Marked s (pair xs ys))

variable {xs ys : List Char} {s t : String} {pub : Option String}

theorem word_iff : (parse .secret (token xs)).isSome = true ↔ Word xs := by
  rw [Option.isSome_iff_exists,SigningKeys.accepted_iff]
  simp [SigningKeys.Matches,SigningKeys.Projection.tags,token,List.take,List.drop,Word]

theorem spelling (ok : (parse .secret t).isSome = true) :
    Word (t.toList.drop 6) ∧ t = token (t.toList.drop 6) := by
  obtain ⟨tag,size,hex⟩ := (SigningKeys.accepted_iff ..).mp (Option.isSome_iff_exists.mp ok)
  simp only [SigningKeys.Projection.tags,List.mem_singleton] at tag
  have h := congrArg String.toList tag
  rw [String.toList_ofList] at h
  exact ⟨⟨size,hex⟩,by rw [token,← h,List.take_append_drop,String.ofList_toList]⟩

theorem marked : Marked s (bare s) := by
  unfold bare
  split
  · rename_i head
    right
    calc
      s = String.ofList (s.toList.take 8 ++ s.toList.drop 8) := by simp
      _ = _ := by rw [String.ofList_append,head,String.ofList_toList]
  · exact Or.inl rfl

theorem prefixed (s : String) : bare ("ed25519:" ++ s) = s := by
  simp [bare,List.take,List.drop]

theorem unmarked (xs ys : List Char) : bare (pair xs ys) = pair xs ys := by
  unfold bare
  apply ite_eq_right
  intro h
  have eq := congrArg List.head? h
  simp [pair,List.take] at eq

theorem plain (w : Word xs) (m : Marked s (token xs)) :
    InlineKey.split (bare s) = some (token xs,none) := by
  have ok := word_iff.mpr w
  obtain ⟨_,found⟩ := Option.isSome_iff_exists.mp ok
  have eq : bare s = token xs := by
    rcases m with rfl | rfl
    · exact InlineKey.unmarked found
    · exact prefixed _
  simp only [eq,InlineKey.split,ok,↓reduceIte]

theorem joined (w : Word xs) (v : Word ys) (m : Marked s (pair xs ys)) :
    InlineKey.split (bare s) = some (token xs,some (token ys)) := by
  have eq : bare s = pair xs ys := by
    rcases m with rfl | rfl
    · exact unmarked _ _
    · exact prefixed _
  have first : (pair xs ys).toList.take 6 = "802640".toList := by simp [pair,List.take]
  have rest : (pair xs ys).toList.drop 6 = xs ++ ys := by simp [pair,List.drop]
  have last : (pair xs ys).toList.drop 70 = ys := by
    rw [show 70 = 6 + 64 from rfl,← List.drop_drop,rest,← w.1,List.drop_left]
  have wrong : (parse .secret (pair xs ys)).isSome = false := by
    simp [parse,first,SigningKeys.Projection.tags]
  have hd : (xs ++ ys).take 64 = xs := by rw [← w.1,List.take_left]
  simp only [eq,InlineKey.split,wrong,Bool.false_eq_true,↓reduceIte,first,rest,last,hd,
    word_iff.mpr w,word_iff.mpr v,and_self]

theorem split_iff : InlineKey.split (bare s) = some (t,pub) ↔ Frame s t pub := by
  constructor
  · rw [InlineKey.split]
    split
    · rename_i ok
      intro found
      cases found
      obtain ⟨word,h⟩ := spelling ok
      exact ⟨_,word,h,.inl ⟨rfl,marked⟩⟩
    · dsimp only
      split
      · rename_i ok
        intro found
        cases found
        obtain ⟨tag,w,v⟩ := ok
        refine ⟨_,word_iff.mp w,rfl,.inr ⟨_,word_iff.mp v,rfl,?_⟩⟩
        have restore : pair (((bare s).toList.drop 6).take 64) ((bare s).toList.drop 70) = bare s := by
          rw [pair,← tag,List.append_assoc,show 70 = 6 + 64 from rfl,← List.drop_drop,
            List.take_append_drop,List.take_append_drop,String.ofList_toList]
        rw [restore]
        exact marked
      · simp
  · rintro ⟨xs,w,rfl,⟨rfl,m⟩ | ⟨ys,v,rfl,m⟩⟩
    · exact plain w m
    · exact joined w v m

theorem normalize_iff : normalize s = some t ↔ ∃ pub, Frame s t pub := by
  rw [normalize,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨_,p⟩,ok,rfl⟩
    exact ⟨p,split_iff.mp ok⟩
  · rintro ⟨p,ok⟩
    exact ⟨(t,p),split_iff.mpr ok,rfl⟩

theorem parsed (ok : normalize s = some t) : ∃ k : Seed, parse .secret t = some k := by
  obtain ⟨_,_,w,rfl,_⟩ := normalize_iff.mp ok
  exact Option.isSome_iff_exists.mp (word_iff.mpr w)

end SoraSwap.InlineSpelling
