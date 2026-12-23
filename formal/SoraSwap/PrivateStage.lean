/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FileCustody
import SoraSwap.KeyContinuity

/-!
Replay the secret writer on one object. The local stream contains every
successful write on the opened descriptor followed by its close. The
projection admits arbitrary read attempts, changes of link count, and
other users' descriptor operations even between checks and writes.
A write or close here is a completed OS operation. Failed calls that
have no effect contribute no bytes.
-/
namespace SoraSwap.PrivateStage
open FileCustody (Bytes File Handle Action Guard Safe Private fresh read step run)
open ClientOutput (Writes Chunk)
open KeyContinuity (Export Published content written)

variable {owner fd links : Nat} {xs ys l r : List Action} {s : File}
  {chunks : List Chunk} {data : Bytes} {out : Export} {key : String}

/-- Actions which can change the owner's control of the object.
    Namespace effects remain visible but do not grant data access. -/
def localAction (owner : Nat) : Action → Bool
  | .chmod actor _ => actor == owner
  | .acquire h _ | .copy h _ | .close h | .append h _ => h.uid == owner
  | .link | .unlink | .read .. => false

def plan (owner fd : Nat) (chunks : List Chunk) :=
  chunks.map (fun c => Action.append ⟨owner,fd⟩ c.bytes) ++ [.close ⟨owner,fd⟩]

def Interleaved (owner fd : Nat) (chunks : List Chunk) (xs : List Action) :=
  xs.filter (localAction owner) = plan owner fd chunks

def active (owner fd links : Nat) (data : Bytes) : File := {fresh owner fd links with data}
def finished (links : Nat) (data : Bytes) : File := ⟨⟨384,links,[]⟩,data⟩

theorem publication (owner fd : Nat) :
    run owner (fresh owner fd 1) [.link,.unlink] = fresh owner fd 1 :=
  rfl

theorem background {e : Action} (ignored : localAction owner e = false) (p : Private owner s) :
    Guard owner e ∧ ∃ count, step owner s e =
      {s with control := {s.control with links := count}} := by
  cases e with
  | link =>
    by_cases dead : s.control.links = 0 ∧ s.control.handles = []
    · exact ⟨trivial,s.control.links,by simp only [step,FileCustody.Control.advance,ite_eq_left dead]⟩
    · exact ⟨trivial,s.control.links + 1,by simp [step,FileCustody.Control.advance,dead]⟩
  | unlink => exact ⟨trivial,s.control.links - 1,rfl⟩
  | read => exact ⟨trivial,s.control.links,rfl⟩
  | chmod actor mode =>
    have diff : actor ≠ owner := by simpa [localAction] using ignored
    exact ⟨fun same => (diff same).elim,s.control.links,by simp [step,FileCustody.Control.advance,diff]⟩
  | copy h dest =>
    have diff : h.uid ≠ owner := by simpa [localAction] using ignored
    exact ⟨fun same => (diff same).elim,s.control.links,
      by simp [step,FileCustody.Control.advance,(p.foreign diff).1]⟩
  | acquire h group =>
    have diff : h.uid ≠ owner := by simpa [localAction] using ignored
    exact ⟨trivial,s.control.links,(p.foreign diff).2.2.2 group⟩
  | append h payload =>
    have diff : h.uid ≠ owner := by simpa [localAction] using ignored
    exact ⟨trivial,s.control.links,(p.foreign diff).2.2.1 payload⟩
  | close h =>
    have diff : h.uid ≠ owner := by simpa [localAction] using ignored
    have kept : s.control.handles.filter (· != h) = s.control.handles := by
      apply List.filter_eq_self.mpr
      intro other mem
      have neq : other ≠ h := by rintro rfl; exact diff (p.2 _ mem)
      simp [neq]
    exact ⟨trivial,s.control.links,by simp [step,FileCustody.Control.advance,kept]⟩

theorem idle (p : Private owner s) (empty : xs.filter (localAction owner) = []) :
    Safe owner xs ∧ ∃ count, run owner s xs = {s with control := {s.control with links := count}} := by
  induction xs generalizing s with
  | nil => exact ⟨by simp [Safe],s.control.links,rfl⟩
  | cons e rest ih =>
    cases a : localAction owner e with
    | true => simp [a] at empty
    | false =>
      obtain ⟨guard,count,same⟩ := background a p
      obtain ⟨safe,last,result⟩ := ih (p.advance guard) (by simpa [a] using empty)
      refine ⟨List.forall_mem_cons.mpr ⟨guard,safe⟩,last,?_⟩
      rw [show run owner s (e :: rest) = run owner (step owner s e) rest from rfl,result,same]

theorem completed (trace : Interleaved owner fd chunks xs) (links : Nat) (before : Bytes) :
    Safe owner xs ∧ ∃ count, run owner (active owner fd links before) xs =
      finished count (before ++ chunks.flatMap Chunk.bytes) := by
  unfold Interleaved at trace
  induction xs generalizing links before chunks with
  | nil => simp [plan] at trace
  | cons e rest ih =>
    have p : Private owner (active owner fd links before) :=
      FileCustody.created (owner := owner) (fd := fd) (links := links)
    cases a : localAction owner e with
    | false =>
      obtain ⟨guard,count,same⟩ := background a p
      obtain ⟨safe,last,result⟩ := ih (by simpa [a] using trace) count before
      refine ⟨List.forall_mem_cons.mpr ⟨guard,safe⟩,last,?_⟩
      rw [show run owner _ (e :: rest) =
        run owner (step owner (active owner fd links before) e) rest from rfl,same]
      exact result
    | true =>
      cases chunks with
      | nil =>
        simp only [List.filter_cons,a,↓reduceIte,plan,List.map_nil,List.nil_append,List.cons.injEq] at trace
        obtain ⟨rfl,tail⟩ := trace
        have first : step owner (active owner fd links before) (.close ⟨owner,fd⟩) =
            finished links before := by
          simp [step,FileCustody.Control.advance,active,fresh,finished]
        have privateAfter := p.advance (e := .close ⟨owner,fd⟩) trivial
        rw [first] at privateAfter
        obtain ⟨safe,last,result⟩ := idle privateAfter tail
        refine ⟨List.forall_mem_cons.mpr ⟨trivial,safe⟩,last,?_⟩
        rw [show run owner _ (_ :: rest) =
          run owner (step owner (active owner fd links before) (.close ⟨owner,fd⟩)) rest
          from rfl,first,result]
        simp [finished]
      | cons c cs =>
        simp only [List.filter_cons,a,↓reduceIte,plan,List.map_cons,List.cons_append,List.cons.injEq] at trace
        obtain ⟨rfl,tail⟩ := trace
        have first : step owner (active owner fd links before) (.append ⟨owner,fd⟩ c.bytes) =
            active owner fd links (before ++ c.bytes) := by simp [step,active,fresh,FileCustody.Control.advance]
        obtain ⟨safe,last,result⟩ := ih tail links (before ++ c.bytes)
        refine ⟨List.forall_mem_cons.mpr ⟨trivial,safe⟩,last,?_⟩
        rw [show run owner _ (_ :: rest) =
          run owner (step owner (active owner fd links before) (.append ⟨owner,fd⟩ c.bytes)) rest
          from rfl,first,result]
        simp

/-- Holds before every attempt and after the final close, even if
    namespace changes prevent returning the intended pathname. -/
def Protected (owner fd : Nat) (xs : List Action) :=
  ∀ l r, xs = l ++ r →
    let now := run owner (fresh owner fd 1) l
    Private owner now ∧ ∀ h : Handle, h.uid ≠ owner →
      (∀ i n, read now h i n = none) ∧ (∀ bytes, step owner now (.append h bytes) = now) ∧
        ∀ group, step owner now (.acquire h group) = now

theorem protected_trace (trace : Interleaved owner fd chunks xs) : Protected owner fd xs := by
  have safe := (completed trace 1 []).1
  intro l r cut
  have p := FileCustody.created (owner := owner) (fd := fd) (links := 1)
  have before := p.history (FileCustody.Safe.append.mp (cut ▸ safe)).1
  exact ⟨before,fun h other => (before.foreign other).2⟩

theorem closed (trace : Interleaved owner fd chunks xs) :
    ∃ links, run owner (fresh owner fd 1) xs = finished links (chunks.flatMap Chunk.bytes) :=
  (completed trace 1 []).2

theorem exported (ok : Published owner key out) (trace : Interleaved owner fd out.chunks xs) :
    Protected owner fd xs ∧
    (∃ count, run owner (fresh owner fd 1) xs = finished count (content key)) ∧
    ClientOutput.privateOutput owner (content key).length out.initial out.fd out.path := by
  have checked := KeyContinuity.emitted ok
  obtain ⟨count,same⟩ := closed trace
  rw [← checked.1]
  exact ⟨protected_trace trace,⟨count,same⟩,checked.2.1⟩

/-- A failure can leave a prefix behind, including a complete file if
    fsync or the final identity check fails. Each completed write had
    the same guard as on the successful path. -/
inductive Partial (owner : Nat) (opened : FileIdentity.Stamp) : Nat → Bytes → List Chunk → Prop
  | stop (offset view) : Partial owner opened offset view []
  | wrote {offset n : Nat} {view : Bytes} {fd path : FileIdentity.Stamp} {rest : List Chunk}
      (check : ClientOutput.outputCheck owner offset opened fd path) (progress : 0 < n)
      (fits : n ≤ view.length) (more : Partial owner opened (offset + n) (view.drop n) rest) :
      Partial owner opened offset view (⟨fd,path,view.take n⟩ :: rest)

theorem partial_of_success {initial : FileIdentity.Stamp} {offset : Nat}
    (h : Writes owner initial offset data chunks) : Partial owner initial offset data chunks := by
  induction h with
  | empty => exact .stop _ _
  | step check progress fits _ ih => exact .wrote check progress fits ih

theorem Partial.checked {initial : FileIdentity.Stamp} {offset : Nat}
    (h : Partial owner initial offset data chunks) :
    chunks.flatMap Chunk.bytes <+: data ∧
    ∀ before c after, chunks = before ++ c :: after →
      ClientOutput.privateOutput owner (offset + (before.flatMap Chunk.bytes).length) initial c.fd c.path ∧
      0 < c.bytes.length := by
  induction h with
  | stop => exact ⟨List.nil_prefix,by intro before; cases before <;> simp⟩
  | @wrote offset n view fd path rest check progress fits _ ih =>
    obtain ⟨tail,checked⟩ := ih
    obtain ⟨last,eq⟩ := tail
    refine ⟨⟨last,by simp [List.append_assoc,eq]⟩,?_⟩
    intro before c after loc
    cases before with
    | nil =>
      obtain ⟨rfl,_⟩ := List.cons.inj loc
      exact ⟨ClientOutput.checked_path _ _ _ _ _ check,by simpa [Nat.min_eq_left fits] using progress⟩
    | cons first more =>
      obtain ⟨rfl,split⟩ := List.cons.inj loc
      simpa [Nat.add_assoc,Nat.min_eq_left fits] using checked more c after split

theorem interrupted {initial : FileIdentity.Stamp} (h : Partial owner initial 0 data chunks)
    (trace : Interleaved owner fd chunks xs) :
    Protected owner fd xs ∧
    ∃ links part, part <+: data ∧ run owner (fresh owner fd 1) xs = finished links part := by
  obtain ⟨count,same⟩ := closed trace
  exact ⟨protected_trace trace,count,_,h.checked.1,same⟩

end SoraSwap.PrivateStage
