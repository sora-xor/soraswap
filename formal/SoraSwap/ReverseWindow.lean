/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ReverseCuts
import SoraSwap.SeedWindow

/-! The reverse checker retains only a bounded prefix of the decoded
suffix and a separate prefix after whitespace removal and URL folding. -/
namespace SoraSwap.ReverseWindow
open Privacy (Bytes)
open ResponseTokens (Codecs)
open ClientEcho (Credentials)
open ClientEcho.Projection (selected)
open SigningBoundary (Seed der)
open SeedEcho.Projection (base64 lower)
open SeedCompact (compact)
open CurlPrefixes (words)
open OutputEscapes (decode next)

def keys (c : Codecs) (k : Credentials) :=
  (selected c k).filterMap (SigningKeys.Projection.parse .secret)

def literals (c : Codecs) (k : Credentials) (limit : Nat) :=
  ((words c k).filter fun w => w.length ≤ limit) ++
    (keys c k).flatMap fun key => [(base64 key.val).dropLast, base64 (der key)]

def width (c : Codecs) (k : Credentials) (limit : Nat) :=
  EventStream.Projection.width (literals c k limit)

def framed (key : Seed) (packed : Bytes) :=
  ((SeedBlocks.blocks key).any fun b => decide (List.IsInfix b packed)) &&
    ((SeedFraming.patterns key).any fun w => decide (List.IsInfix w packed))

def clear (c : Codecs) (k : Credentials) (limit : Nat) (plain packed : Bytes) :=
  !((literals c k limit).any fun w => decide (List.IsInfix w plain)) &&
    !(keys c k).any fun key =>
      decide (List.IsInfix (CanonicalRequest.hex key.val) (plain.map lower)) || framed key packed

def Clean (c : Codecs) (k : Credentials) (plain : Bytes) :=
  (∀ t, ClientEcho.Covered c k t → ¬ List.IsInfix (ClientEcho.utf8 t) plain) ∧
  (∀ key ∈ keys c k, SeedEcho.Safe key plain ∧ SeedScreen.found key plain = false)

variable {c : Codecs} {k : Credentials} {key : Seed} {n : Nat}
    {a b w plain packed prior : Bytes}

theorem crossing (bound : w.length ≤ n) (earlier : ¬ List.IsInfix w b) :
    ¬ List.IsInfix w (a ++ b.take n) ↔ ¬ List.IsInfix w (a ++ b) := by
  apply not_congr
  constructor
  · intro sub
    refine sub.trans (List.IsPrefix.isInfix ⟨b.drop n,?_⟩)
    rw [List.append_assoc,List.take_append_drop]
  · rw [List.infix_append_iff,List.infix_append_iff]
    rintro (h|h|⟨l,r,eq,pre,post⟩)
    · exact .inl h
    · exact (earlier h).elim
    · refine .inr (.inr ⟨l,r,eq,pre,?_⟩)
      rw [List.prefix_iff_eq_take,List.take_take,Nat.min_eq_left]
      · exact List.prefix_iff_eq_take.mp post
      · rw [eq,List.length_append] at bound
        omega

theorem block : framed key packed = false ↔
    ∀ w ∈ SeedFraming.patterns key, ¬ List.IsInfix w packed := by
  simp only [framed,Bool.eq_false_iff,ne_eq,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro no w mem sub
    obtain ⟨b,bm,inside⟩ := SeedWindow.aligned mem
    exact no ⟨⟨b,bm,inside.trans sub⟩,⟨w,mem,sub⟩⟩
  · rintro no ⟨_,w,mem,sub⟩
    exact no _ mem sub

theorem checked : clear c k n plain packed = true ↔
    (∀ w ∈ literals c k n, ¬ List.IsInfix w plain) ∧
    (∀ key ∈ keys c k, ¬ List.IsInfix (CanonicalRequest.hex key.val) (plain.map lower) ∧
      framed key packed = false) := by
  simp [clear]

theorem hexBound (mem : key ∈ keys c k) : (CanonicalRequest.hex key.val).length ≤ width c k n := by
  have m : base64 (der key) ∈ literals c k n :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨key,mem,by simp⟩)
  have h : ∀ x : Bytes, (CanonicalRequest.hex x).length = 2 * x.length := by
    intro x
    induction x with
    | nil => rfl
    | cons a x ih =>
      unfold CanonicalRequest.hex at *
      simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,CanonicalRequest.hexPair,
        List.length_nil]
      omega
  have s := EventStream.width_ge m
  simp only [base64,List.length_map,String.length_toList,(SignatureEncoding.shape _).1,
    SigningBoundary.der_length] at s
  rw [h,key.property]
  exact s

theorem sufficient (old : clear c k n plain packed = true) :
    clear c k n (a ++ plain.take (width c k n)) (b ++ packed.take 44) = true ↔
      clear c k n (a ++ plain) (b ++ packed) = true := by
  obtain ⟨lits,other⟩ := checked.mp old
  rw [checked,checked]
  refine and_congr (forall_congr' fun w => forall_congr' fun m =>
    crossing (EventStream.width_ge m) (lits _ m)) ?_
  refine forall_congr' fun key => forall_congr' fun m => ?_
  obtain ⟨hex,pack⟩ := other _ m
  rw [List.map_append,List.map_take,List.map_append,block,block]
  exact and_congr (crossing (hexBound m) hex)
    (forall_congr' fun w => forall_congr' fun wm =>
      crossing (SeedWindow.small wm) (block.mp pack _ wm))

theorem full (bound : plain.length ≤ n) :
    clear c k n plain (compact plain) = true ↔ Clean c k plain := by
  rw [checked]
  have mem : ∀ key ∈ keys c k, key.val ∈ words c k :=
    fun key m => List.mem_append_right _ (List.mem_map.mpr ⟨key,m,rfl⟩)
  constructor
  · rintro ⟨lits,other⟩
    have no : ∀ w ∈ words c k, ¬ List.IsInfix w plain :=
      fun w h sub => lits w (List.mem_append_left _
        (List.mem_filter.mpr ⟨h,decide_eq_true (Nat.le_trans sub.length_le bound)⟩)) sub
    refine ⟨fun t h => no _ (CurlPrefixes.selected_iff.mpr (.inl ⟨t,h,rfl⟩)),?_⟩
    intro key m
    have both := other key m
    exact ⟨⟨no _ (mem key m),
      lits _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨key,m,by simp⟩)),
      lits _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨key,m,by simp⟩)),both.1⟩,both.2⟩
  · rintro ⟨text,seeds⟩
    refine ⟨?_,fun key m => ⟨(seeds key m).1.2.2.2,(seeds key m).2⟩⟩
    intro w wm
    rcases List.mem_append.mp wm with m|m
    · rcases List.mem_append.mp (List.mem_filter.mp m).1 with t|s
      · obtain ⟨x,xm,rfl⟩ := List.mem_map.mp t
        exact text _ (ClientEcho.covered_iff.mp xm)
      · obtain ⟨key,km,rfl⟩ := List.mem_map.mp s
        exact (seeds key km).1.1
    · obtain ⟨key,km,h⟩ := List.mem_flatMap.mp m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl
      · exact (seeds key km).1.2.1
      · exact (seeds key km).1.2.2.1

theorem sub (ok : Clean c k plain) (inside : List.IsInfix a plain) : Clean c k a := by
  exact ⟨fun t h hit => ok.1 _ h (hit.trans inside),fun key m =>
    ⟨(ok.2 key m).1.substream inside, SeedScreen.sub (ok.2 key m).2 inside⟩⟩

theorem passes :
    SeedApproval.guard c k a = true ↔
      (a.length ≤ ClientEcho.Projection.maximum ∧ Clean c k a) ∧
      Clean c k (decode a) ∧ OutputCuts.scan (OutputCuts.clear (words c k)) [] a = true := by
  rw [SeedApproval.guard,CurlPrefixes.guard,Bool.and_eq_true,Bool.and_eq_true,
    CurlPrefixes.single,SeedScreen.checked]
  constructor
  · rintro ⟨⟨⟨len,text,seed⟩,ok⟩,extra⟩
    refine ⟨⟨len,(fun t m => (text t m).1),?_⟩,⟨(fun t m => (text t m).2),?_⟩,ok⟩
    · intro key km
      obtain ⟨t,m,p⟩ := List.mem_filterMap.mp km
      exact ⟨(seed t (ClientEcho.seeds_iff.mp m) key p).1,(extra t m key p).1⟩
    · intro key km
      obtain ⟨t,m,p⟩ := List.mem_filterMap.mp km
      exact ⟨(seed t (ClientEcho.seeds_iff.mp m) key p).2,(extra t m key p).2⟩
  · rintro ⟨⟨len,raw⟩,dec,ok⟩
    refine ⟨⟨⟨len,(fun t m => ⟨raw.1 t m,dec.1 t m⟩),?_⟩,ok⟩,?_⟩
    · intro t m key p
      have km : key ∈ keys c k := List.mem_filterMap.mpr ⟨t,ClientEcho.seeds_iff.mpr m,p⟩
      exact ⟨(raw.2 key km).1,(dec.2 key km).1⟩
    · intro t m key p
      have km : key ∈ keys c k := List.mem_filterMap.mpr ⟨t,m,p⟩
      exact ⟨(raw.2 key km).2,(dec.2 key km).2⟩

end SoraSwap.ReverseWindow
