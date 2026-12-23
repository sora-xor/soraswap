/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCredentials

/-!
Exactly characterize the final result disclosed to a holder of the
approved compact records. The signer verdict, incoming packets, timing
and intermediate states are not part of this observation.
-/
namespace SoraSwap.NativeCredentialPrivacy

open NativeSeries (Settings Block packets review)
open NativeCredentials (run clean)
open NativePortfolio (Plan select)
open CredentialBinding (Derive)
open NativeCompact (Record physical calls)
open NativeSlice (rows orders cut Order)
open NativeProgram (Store)
open AssetPath (Rule)
open SignerTimeline (Population)

structure Visible where
  segments : List NativeEffects.Segment
  groups : List Order
  opening : NativeReadSet.Snapshot

variable {n : Nat} {p : Population} {derive : Derive}
  {d : Settings n} {s : Ledger.State n} {w : Store} {plans : List (Plan n)}
  {table : List Rule} {fs : List AssetBinding.Function}
  {b : Block p n} {bs : List (Block p n)} {o : Record} {os : List Record}

def project (d : Settings n) (s : Ledger.State n) (w : Store) (b : Block p n) : Visible :=
  let x := b.receipt d s w
  ⟨physical x,calls d.layout x,x.opening⟩

def history (d : Settings n) (s : Ledger.State n) (w : Store) :
    List (Block p n) → List Visible
  | [] => []
  | b :: bs => project d s w b :: history d (MultiSigner.ledger s b.steps) b.closing bs

def unpack (o : Record) : Visible := ⟨rows o.groups,orders o.groups,o.opening⟩
def pack (v : Visible) : Record := ⟨cut v.groups v.segments,v.opening⟩

theorem packet (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : review table fs d (b.packet table d s w) = some o) :
    unpack o = project d s w b ∧ pack (project d s w b) = o := by
  rw [Block.packet,NativeSeries.review_iff (cfg := NativeDisclosure.verifier p) codec] at ok
  have accepted := ok.2
  unfold NativeShared.constrained NativeShared.audit NativeContinuity.audit NativeReview.audit at accepted
  dsimp only at accepted
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  split at accepted <;> try contradiction
  have made := (NativeSwapIntent.accepted.mp accepted).2
  obtain ⟨_,rs,cs,reading⟩ := NativeCompact.contents made
  refine ⟨?_,(NativeCompact.accepted.mp made).2⟩
  rw [unpack,rs,cs,reading]
  rfl

theorem reviews (codec : ∀ k, p.fields k = BodyCodec.decode)
    (accepted : (packets table d s w bs).mapM (review table fs d) = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os := by
  induction bs generalizing s w os with
  | nil =>
    cases accepted
    exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    rw [packets,List.mapM_cons] at accepted
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at accepted
    obtain ⟨o,ok,tail,rest,rfl⟩ := accepted
    obtain ⟨left,right⟩ := packet codec ok
    obtain ⟨xs,ys⟩ := ih rest
    simp only [history,List.map_cons,left,right,xs,ys,and_self]

theorem selected (a : Plan n) :
    history (select d a) s w bs = history d s w bs := by
  induction bs generalizing s w with
  | nil => rfl
  | cons b bs ih =>
    rw [history,history,ih]
    rfl

def output (table : List Rule) (fs : List AssetBinding.Function) (derive : Derive)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) :=
  run table fs d plans (clean derive bs) (packets table d s w bs)

theorem accepted (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : output table fs derive d plans s w bs = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os := by
  obtain ⟨nonempty,all,_⟩ := NativePortfolioProof.run_iff.mp (NativeCredentials.run_iff.mp ok).2.2
  obtain ⟨a,listed⟩ := List.exists_mem_of_ne_nil plans nonempty
  have success := all a listed
  rw [NativePortfolio.one,NativeLabelIssuer.run_eq,Option.map_eq_some_iff] at success
  obtain ⟨recs,yes,eq⟩ := success
  cases eq
  rw [← NativePortfolio.packet_eq bs d a s w] at yes
  rw [← selected a]
  exact reviews codec (NativeSeries.audit_iff.mp yes).2.2

/-- Two final observers that can decode and reconstruct each accepted
    record agree exactly on the verdict and the accepted visible data. -/
theorem compare_outputs {x y : Option (List Record)} {a b : List Visible}
    (left : ∀ {os}, x = some os → os.map unpack = a ∧ a.map pack = os)
    (right : ∀ {os}, y = some os → os.map unpack = b ∧ b.map pack = os) :
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true → a = b) := by
  constructor
  · intro eq
    refine ⟨congrArg Option.isSome eq,?_⟩
    intro ok
    obtain ⟨out,hit⟩ := Option.isSome_iff_exists.mp ok
    exact (left hit).1.symm.trans (right (eq.symm.trans hit)).1
  · rintro ⟨same,visible⟩
    cases hx : x with
    | none =>
      rw [hx] at same
      exact (Option.isNone_iff_eq_none.mp (Option.isSome_eq_false_iff.mp same.symm)).symm
    | some out =>
      rw [hx] at same
      obtain ⟨result,hy⟩ := Option.isSome_iff_exists.mp same.symm
      have images := visible (by rw [hx]; rfl)
      have eq := (left hx).2.symm.trans ((congrArg (List.map pack) images).trans (right hy).2)
      rw [hy,eq]

theorem disclosure {m : Nat} {q : Population} {other : Derive}
    {tbl : List Rule} {gs : List AssetBinding.Function} {c : Settings m}
    {more : List (Plan m)} {t : Ledger.State m} {u : Store} {cs : List (Block q m)}
    (left : ∀ k, p.fields k = BodyCodec.decode)
    (right : ∀ k, q.fields k = BodyCodec.decode) :
    let x := output table fs derive d plans s w bs
    let y := output tbl gs other c more t u cs
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true → history d s w bs = history c t u cs) := by
  exact compare_outputs (accepted left) (accepted right)

end SoraSwap.NativeCredentialPrivacy
