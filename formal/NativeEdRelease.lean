/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEdVerify
import NativeInlineRelease

/-!
Compose signature verification with the existing scanner. Characterize
the final record observation on success and on every refusal, including
without a separate assumption about execution or scanner enrollment.
-/
namespace SoraSwap.NativeEdRelease
open EdPublic (derive)
open PrivateHistory (Observation event)
open InlineEnrollment (Provided)
open InlinePrivacy (Shielded)
open NativePrivateHistory (Linked)
open NativePrivateRelease (Inspection stream)
open NativeInlineRelease (extra scanned)
open NativeEdVerify (output passed)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open CredentialBinding (Uses)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open NativeCredentialPrivacy (history unpack pack)

variable {n : Nat} {p : Population} {entries : List Entry}
  {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)} {a : Inspection}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record}

def release (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) :=
  if passed xs then NativePrivateRelease.release table fs derive d plans s w bs xs a else none

theorem filtered :
    release table fs d plans s w bs xs a =
      if PrivateCoverage.scan a.codecs a.credentials (xs.map event) a.idle a.privateText a.files
      then output table fs d plans s w bs xs else none := by
  unfold release NativePrivateRelease.release output
  split <;> simp_all

theorem denied (bad : scanned a = false) :
    release table fs d plans s w bs xs a = none := by
  rw [filtered,PrivateCoverage.scan,show ClientEcho.Projection.passed _ _ _ = false from bad,
    Bool.and_false]
  rfl

theorem exact_release (inputs : Provided derive a.credentials xs) :
    release table fs d plans s w bs xs a = some os ↔
      output table fs d plans s w bs xs = some os ∧ extra p a = true ∧ scanned a = true := by
  rw [release,NativeEdVerify.output_iff]
  split <;> simp_all only [NativeInlineRelease.exact_release inputs,
    false_and,true_and,reduceCtorEq]

theorem underlying (ok : release table fs d plans s w bs xs a = some os) :
    output table fs d plans s w bs xs = some os := by
  rw [filtered] at ok
  split at ok
  · exact ok
  · contradiction

theorem recovered (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release table fs d plans s w bs xs a = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os :=
  NativePrivateHistory.recovered seen codec (NativeEdVerify.output_iff.mp (underlying ok)).2

theorem disclosure {m : Nat} {q : Population} {tbl : List Rule} {gs : List AssetBinding.Function}
    {c : Settings m} {more : List (Plan m)} {t : Ledger.State m} {u : Store}
    {cs : List (Block q m)} {ys : List (Observation q)} {b : Inspection}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive bs xs) (two : Linked derive cs ys) :
    let x := release table fs d plans s w bs xs a
    let y := release tbl gs c more t u cs ys b
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true → history d s w bs = history c t u cs) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) : Prop where
  released : release table fs d plans s w bs xs a = some os
  signed : NativeEdVerify.Report entries table fs d plans s w bs z os xs
  keys : NativeInlineRelease.Report entries table fs derive d plans s w bs z os xs a
  aliases : ∀ k i, (Uses (MultiSigner.events (steps bs)) i ∨ i ∈ a.idle) →
    p.secret k = p.secret i → Shielded (p.secret k) (stream a)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection), Linked derive bs xs →
    Provided derive a.credentials xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    output table fs d plans s w bs xs = some os → extra p a = true → scanned a = true →
    Report entries table fs d plans s w bs z os xs a

theorem verified (sig : NativeEdVerify.Checked entries table fs)
    (files : NativeInlineRelease.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d plans s w bs z os xs a seen inputs codec initial safe runs ok extras scan
  have payment := sig d plans s w bs z os xs seen codec initial safe runs ok
  have raw := files derive d plans s w bs z os xs a seen inputs codec initial safe runs
    (NativeEdVerify.output_iff.mp ok).2 extras scan
  refine ⟨(exact_release inputs).mpr ⟨ok,extras,scan⟩,payment,raw,?_⟩
  intro k i used h
  rw [h]
  exact raw.signers i used

end SoraSwap.NativeEdRelease
