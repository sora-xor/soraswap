/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateCleanup

/-!
Compare two possible key-file exports. The public schedule includes
descriptor numbers, metadata, short-write lengths and read attempts by
other principals. The original and replacement files share the same
effective user, allocation and OS schedule. The replacement is never
constrained to have the same seed.
-/
namespace SoraSwap.StagePrivacy
open FileCustody (Bytes Action outline fresh observe metadata run)
open PrivateStage (localAction plan Interleaved Partial)
open KeyContinuity (Published content Export)
open ClientOutput (Chunk Writes)
open FileIdentity (Stamp)

variable {user writer offset : Nat} {initial : Stamp} {data replacement : Bytes}
  {chunks next : List Chunk} {xs ys : List Action} {a b : String} {out : Export}

def sample (c : Chunk) := (c.fd,c.path,c.bytes.length)

theorem writes (w : Writes user initial offset data chunks) (equal : data.length = replacement.length) :
    ∃ next, Writes user initial offset replacement next ∧ chunks.map sample = next.map sample := by
  induction w generalizing replacement with
  | empty =>
    have eq : replacement = [] := by simpa using equal.symm
    subst replacement
    exact ⟨[],.empty _,rfl⟩
  | @step offset view fd path n rest check pos le _ ih =>
    have fits := show n ≤ replacement.length from equal ▸ le
    obtain ⟨next,done,shape⟩ := ih (replacement := replacement.drop n) (by simp [equal])
    exact ⟨_,.step check pos fits done,by simp [shape,sample,equal]⟩

theorem interrupted (w : Partial user initial offset data chunks) (equal : data.length = replacement.length) :
    ∃ next, Partial user initial offset replacement next ∧ chunks.map sample = next.map sample := by
  induction w generalizing replacement with
  | stop => exact ⟨[],.stop _ _,rfl⟩
  | @wrote offset n view fd path rest check pos le _ ih =>
    have fits := show n ≤ replacement.length from equal ▸ le
    obtain ⟨next,done,shape⟩ := ih (replacement := replacement.drop n) (by simp [equal])
    exact ⟨_,.wrote check pos fits done,by simp [shape,sample,equal]⟩

theorem kind (user : Nat) (e : Action) : localAction user (outline e) = localAction user e := by
  cases e <;> rfl

/-- Replace exactly the local actions without moving any foreign attempt. -/
theorem weave (h : (xs.filter (localAction user)).map outline = ys.map outline) :
    ∃ zs : List Action, zs.filter (localAction user) = ys ∧ xs.map outline = zs.map outline ∧
      xs.filter (fun e => !localAction user e) = zs.filter (fun e => !localAction user e) := by
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    exact ⟨[],rfl,rfl,rfl⟩
  | cons e rest ih =>
    cases own : localAction user e with
    | false =>
      obtain ⟨tail,eq,ok,same⟩ := ih (by simpa [own] using h)
      exact ⟨e :: tail,by simp [own,eq],by simp [ok],by simp [own,same]⟩
    | true =>
      cases ys with
      | nil => simp [own] at h
      | cons f more =>
        simp only [List.filter_cons,own,↓reduceIte,List.map_cons,List.cons.injEq] at h
        have named : localAction user f = true := by rw [← kind user f,← h.1,kind,own]
        obtain ⟨tail,eq,ok,same⟩ := ih h.2
        exact ⟨f :: tail,by simp [named,eq],by simp [h.1,ok],by simp [own,named,same]⟩

def view (user writer : Nat) (xs : List Action) :=
  (observe user (fresh user writer 1) xs,metadata (run user (fresh user writer 1) xs))

theorem replay (trace : Interleaved user writer chunks xs) (shape : chunks.map sample = next.map sample) :
    ∃ ys, Interleaved user writer next ys ∧ view user writer xs = view user writer ys ∧
      xs.filter (fun e => !localAction user e) = ys.filter (fun e => !localAction user e) := by
  have actions : (xs.filter (localAction user)).map outline = (plan user writer next).map outline := by
    rw [trace]
    have copy := congrArg (List.map (fun s : Stamp × Stamp × Nat =>
      Action.append ⟨user,writer⟩ (List.replicate s.2.2 0))) shape
    simpa [plan,List.map_map,Function.comp_def,outline,sample] using copy
  obtain ⟨ys,inter,eq,unchanged⟩ := weave actions
  have pair : Interleaved user writer next ys := inter
  have safe := (PrivateStage.completed trace 1 []).1
  have other := (PrivateStage.completed pair 1 []).1
  have p := FileCustody.created (owner := user) (fd := writer) (links := 1)
  have both := FileCustody.independent p p safe other rfl eq
  exact ⟨ys,pair,Prod.ext both.1 both.2,unchanged⟩

theorem replace (checked : Published user a out) (trace : Interleaved user writer out.chunks xs)
    (equal : (content a).length = (content b).length) :
    ∃ next ys, Published user b {out with chunks := next} ∧ Interleaved user writer next ys ∧
      out.chunks.map sample = next.map sample ∧ view user writer xs = view user writer ys ∧
      xs.filter (fun e => !localAction user e) = ys.filter (fun e => !localAction user e) := by
  obtain ⟨next,done,same⟩ := writes checked.1 equal
  obtain ⟨ys,inter,eq,unchanged⟩ := replay trace same
  exact ⟨next,ys,⟨done,by rw [← equal]; exact checked.2⟩,inter,same,eq,unchanged⟩

theorem final_size (h : Published user a out) (trace : Interleaved user writer out.chunks xs) :
    (view user writer xs).2.2 = (content a).length := by
  obtain ⟨_,⟨count,last⟩,_⟩ := PrivateStage.exported h trace
  simp [view,metadata,last,PrivateStage.finished]

theorem equivalent (h : Published user a out) (trace : Interleaved user writer out.chunks xs) :
    (∃ other : Export, ∃ ys, Published user b other ∧ Interleaved user writer other.chunks ys ∧
      view user writer xs = view user writer ys) ↔ (content a).length = (content b).length := by
  constructor
  · rintro ⟨other,ys,ok,inter,eq⟩
    rw [← final_size h trace,← final_size ok inter,eq]
  · intro equal
    obtain ⟨next,ys,ok,inter,_,same,_⟩ := replace h trace equal
    exact ⟨_,ys,ok,inter,same⟩

/-- Canonical key exports have equal lengths for every seed, including
    the line ending. The observable file trace cannot distinguish them. -/
theorem canonical (k t : SigningBoundary.Seed) (h : Published user (PrivateRecord.text k) out)
    (trace : Interleaved user writer out.chunks xs) :
    ∃ other : Export, ∃ ys, Published user (PrivateRecord.text t) other ∧
      Interleaved user writer other.chunks ys ∧ view user writer xs = view user writer ys := by
  apply (equivalent h trace).mpr
  have width (v : SigningBoundary.Seed) : (content (PrivateRecord.text v)).length = 71 := by
    have eq := PrivateRecord.size v true
    rw [PrivateRecord.wire_eq] at eq
    exact eq
  rw [width,width]

theorem failure (h : Partial user initial offset data chunks)
    (trace : Interleaved user writer chunks xs) (equal : data.length = replacement.length) :
    ∃ next ys, Partial user initial offset replacement next ∧ Interleaved user writer next ys ∧
      chunks.map sample = next.map sample ∧ view user writer xs = view user writer ys := by
  obtain ⟨next,ok,shape⟩ := interrupted h equal
  obtain ⟨ys,inter,same,_⟩ := replay trace shape
  exact ⟨next,ys,ok,inter,shape,same⟩

end SoraSwap.StagePrivacy
