/- SPDX-License-Identifier: Apache-2.0 -/
import C10LifeReader
import SoraSwap.ExportRecord

/-! Compare every exported grant path with the invocation that produced
the corresponding host row. Keep transaction, host and frame positions,
including repeated calls. A caller may be a signer or a contract. -/
namespace ExportPath
open SoraSwap
open StateRoot (Bytes utf8)
open NoritoChecksum (little)
open GrantRecord (Env Tx Result)
open ExportFields (Frame Paths)
open NativeC10Identity (Snapshot)
open NativeC10Authority (path)
open CodeC10HostQueue (Effect Input)
open CodeC10Selectors (Authorization)
open I105.Projection (valid)

section Pairs
variable {α β : Type}

inductive Paired (r : α → β → Prop) : List α → List β → Prop where
  | nil : Paired r [] []
  | cons {x y xs ys} : r x y → Paired r xs ys → Paired r (x :: xs) (y :: ys)

def pairs (test : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | x :: xs, y :: ys => test x y && pairs test xs ys
  | _, _ => false

variable {r : α → β → Prop} {test : α → β → Bool} {xs : List α} {ys zs : List β}

theorem pairs_iff (ok : ∀ x y, test x y = true ↔ r x y) :
    pairs test xs ys = true ↔ Paired r xs ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons => exact ⟨by intro h; contradiction,by intro h; cases h⟩
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨by intro h; contradiction,by intro h; cases h⟩
    | cons y ys =>
      rw [pairs,Bool.and_eq_true,ok,ih]
      exact ⟨fun h => .cons h.1 h.2,by intro h; cases h with | cons a b => exact ⟨a,b⟩⟩

theorem Paired.length (ok : Paired r xs ys) : xs.length = ys.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons,ih]

theorem Paired.lookup {i : Nat} {x : α} (ok : Paired r xs ys) (hit : xs[i]? = some x) :
    ∃ y, ys[i]? = some y ∧ r x y := by
  induction ok generalizing i with
  | nil => simp at hit
  | @cons a b as bs rel _ ih =>
    cases i with
    | zero =>
      have same : a = x := Option.some.inj hit
      exact ⟨b,rfl,same ▸ rel⟩
    | succ j => exact ih (i := j) hit

theorem Paired.last {x : α} (ok : Paired r (xs ++ [x]) ys) :
    ∃ before y, ys = before ++ [y] ∧ Paired r xs before ∧ r x y := by
  induction xs generalizing ys with
  | nil =>
    cases ok with
    | @cons _ b _ _ rel rest =>
      cases rest
      exact ⟨[],b,rfl,.nil,rel⟩
  | cons a as ih =>
    cases ok with
    | @cons _ b _ _ rel rest =>
      obtain ⟨before,y,eq,h,k⟩ := ih rest
      exact ⟨b :: before,y,by rw [eq]; rfl,.cons rel h,k⟩

theorem Paired.unique (one : ∀ {x y z}, r x y → r x z → y = z)
    (first : Paired r xs ys) (second : Paired r xs zs) : ys = zs := by
  induction first generalizing zs with
  | nil => cases second; rfl
  | cons head _ ih =>
    cases second with
    | cons other tail => rw [one head other,ih tail]

end Pairs

variable {n : Nat} {env : Env n} {snap : Snapshot} {f g : Frame}

def permission : Authorization → Option (Option Bytes)
  | .anyone => some none
  | .permission name => some (some (utf8 name))
  | .runtimeLifecycle => none

structure Matches (env : Env n) (snap : Snapshot) (f : Frame) : Prop where
  address : f.address = utf8 snap.address
  subject : f.subject = GrantAddress.account snap.address
  caller : ∃ id, valid id = true ∧ GrantAccount.encode id = f.caller ∧ env.enc.name id = snap.caller
  codeBound : snap.code < 256^32
  code : f.code.val = little 32 snap.code
  revision : f.revision = snap.revision
  entry : f.entry = utf8 snap.entry
  permission : permission snap.auth = some f.permission

def frame (env : Env n) (snap : Snapshot) (f : Frame) :=
  let id := f.caller.drop 8
  valid id && decide (GrantAccount.encode id = f.caller ∧ env.enc.name id = snap.caller ∧
    f.address = utf8 snap.address ∧ f.subject = GrantAddress.account snap.address ∧
    snap.code < 256^32 ∧ f.code.val = little 32 snap.code ∧ f.revision = snap.revision ∧
    f.entry = utf8 snap.entry ∧ permission snap.auth = some f.permission)

theorem frame_iff : frame env snap f = true ↔ Matches env snap f := by
  simp only [frame,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨ok,encoded,name,address,subject,bound,code,revision,entry,auth⟩
    exact ⟨address,subject,⟨_,ok,encoded,name⟩,bound,code,revision,entry,auth⟩
  · intro h
    obtain ⟨id,ok,encoded,name⟩ := h.caller
    have strip : f.caller.drop 8 = id := by rw [← encoded,GrantAccount.strip]
    rw [strip]
    exact ⟨ok,encoded,name,h.address,h.subject,h.codeBound,h.code,h.revision,h.entry,h.permission⟩

theorem Matches.unique (a : Matches env snap f) (b : Matches env snap g) : f = g := by
  obtain ⟨i,vi,fi,ni⟩ := a.caller
  obtain ⟨j,vj,gj,nj⟩ := b.caller
  have caller := fi.symm.trans ((congrArg GrantAccount.encode
    (env.enc.injective vi vj (ni.trans nj.symm))).trans gj)
  have code : f.code = g.code := Subtype.ext (a.code.trans b.code.symm)
  cases f
  cases g
  exact Frame.mk.injEq .. |>.mpr ⟨a.address.trans b.address.symm,a.subject.trans b.subject.symm,
    caller,code,a.revision.trans b.revision.symm,a.entry.trans b.entry.symm,
    Option.some.inj (a.permission.symm.trans b.permission)⟩

def trail (env : Env n) (tx : Tx n) (e : Effect n) (frames : List Frame) :=
  (path tx.invocation e.origin).any fun snaps => pairs (frame env) snaps frames

def Trail (env : Env n) (tx : Tx n) (e : Effect n) (frames : List Frame) :=
  ∃ snaps, path tx.invocation e.origin = some snaps ∧ Paired (Matches env) snaps frames

def columns (env : Env n) (tx : Tx n) (cols : List (List Frame)) :=
  pairs (trail env tx) tx.view.host.rows cols

def Columns (env : Env n) (tx : Tx n) (cols : List (List Frame)) :=
  Paired (Trail env tx) tx.view.host.rows cols

def check (env : Env n) (jobs : List (Tx n)) (paths : Paths) :=
  pairs (columns env) jobs paths

def Aligned (env : Env n) (jobs : List (Tx n)) (paths : Paths) :=
  Paired (Columns env) jobs paths

variable {tx : Tx n} {e : Effect n} {frames : List Frame} {cols : List (List Frame)}
  {jobs : List (Tx n)} {paths other : Paths} {i j : Nat}

theorem trail_iff : trail env tx e frames = true ↔ Trail env tx e frames := by
  unfold trail Trail
  cases path tx.invocation e.origin with
  | none => simp
  | some snaps =>
    have iff : pairs (frame env) snaps frames = true ↔ Paired (Matches env) snaps frames :=
      pairs_iff (fun _ _ => frame_iff)
    constructor
    · intro h; exact ⟨snaps,rfl,iff.mp h⟩
    · rintro ⟨_,seen,h⟩
      cases Option.some.inj seen
      exact iff.mpr h

theorem columns_iff : columns env tx cols = true ↔ Columns env tx cols :=
  pairs_iff (fun _ _ => trail_iff)

theorem exact : check env jobs paths = true ↔ Aligned env jobs paths :=
  pairs_iff (fun _ _ => columns_iff)

theorem unique (a : check env jobs paths = true) (b : check env jobs other = true) :
    paths = other := by
  refine Paired.unique ?_ (exact.mp a) (exact.mp b)
  intro job left right h k
  refine Paired.unique ?_ h k
  rintro host xs ys ⟨snaps,seen,x⟩ ⟨snaps',seen',y⟩
  cases Option.some.inj (seen.symm.trans seen')
  exact Paired.unique (r := Matches env) (fun a b => a.unique b) x y

theorem transaction (ok : check env jobs paths = true) (hit : jobs[i]? = some tx) :
    ∃ cols, paths[i]? = some cols ∧ Columns env tx cols :=
  Paired.lookup (exact.mp ok) hit

theorem position (ok : check env jobs paths = true) (hit : jobs[i]? = some tx)
    (row : tx.view.host.rows[j]? = some e) :
    ∃ cols fs, paths[i]? = some cols ∧ cols[j]? = some fs ∧ Trail env tx e fs := by
  obtain ⟨cs,found,rows⟩ := transaction ok hit
  obtain ⟨fs,seen,aligned⟩ := Paired.lookup rows row
  exact ⟨cs,fs,found,seen,aligned⟩

theorem site {pop : SignerTimeline.Population} {c : PurposeContract.Data pop n}
    {x : MultiSigner.Call n} {left right : List (Ledger.Op n)} {o : Ledger.Op n}
    {h : Input n} {account : Bytes} {s t : NativeProgram.Store} {z : Result n} {p : GrantWriter.Point n}
    (ok : check env jobs paths = true)
    (pinned : GrantReview.Site env c jobs i x left o right h account tx s t z p) :
    ∃ cols fs before f, paths[i]? = some cols ∧ cols[left.length]? = some fs ∧
      fs = before ++ [f] ∧ Paired (Matches env) p.parents before ∧
      Matches env p.leaf f ∧ f.subject = account := by
  have row := pinned.native.writer.effectAt
  rw [List.length_map] at row
  obtain ⟨cs,fs,atJob,atRow,snaps,seen,aligned⟩ := position ok pinned.address row
  rw [pinned.native.writer.trail] at seen
  cases Option.some.inj seen
  obtain ⟨before,f,eq,parents,leaf⟩ := aligned.last
  exact ⟨cs,fs,before,f,atJob,atRow,eq,parents,leaf,leaf.subject.trans pinned.bytes⟩

end ExportPath

open Lean in
run_elab do
  for name in #[
      `ExportPath.pairs_iff,
      `ExportPath.Paired.length,
      `ExportPath.Paired.lookup,
      `ExportPath.Paired.last,
      `ExportPath.Paired.unique,
      `ExportPath.frame_iff,
      `ExportPath.Matches.unique,
      `ExportPath.trail_iff,
      `ExportPath.columns_iff,
      `ExportPath.exact,
      `ExportPath.unique,
      `ExportPath.transaction,
      `ExportPath.position,
      `ExportPath.site] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
