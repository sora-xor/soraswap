/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CredentialReceipt
import NativeCredentialExample

/-!
Transport the two-read result through the credential and portfolio checks.
The relation to the actual ordered observations is a proof obligation.
It cannot be reconstructed from the compact public payment record.
-/
namespace SoraSwap.NativeCredentialReceipt

open CredentialReceipt (Aligned Input check)
open CredentialBinding (Derive)
open CredentialReads (Config Reads Source borrow)
open NativeCredentials (run clean Report)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs packets steps)
open NativeProgram (Store)
open NativeCompact (Record)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List Input}

def Observed (derive : Derive) (bs : List (Block p n)) (xs : List Input) :=
  Aligned derive (MultiSigner.events (steps bs)) xs

theorem equivalent (read : Observed derive bs xs) : check xs = clean derive bs := by
  rw [NativeCredentials.clean_eq]
  exact CredentialReceipt.exact_check read

theorem decisions (read : Observed derive bs xs) (d : Settings n) (plans : List (Plan n))
    (ps : List (NativeSeries.Packet n)) :
    run table fs d plans (check xs) ps = run table fs d plans (clean derive bs) ps := by
  rw [equivalent read]

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List Input), Observed derive bs xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    run table fs d plans (check xs) (packets table d s w bs) = some os →
    Report entries table fs derive d plans s w bs z os

theorem verified (full : NativeCredentials.Checked entries table fs) : Checked entries table fs := by
  intro n p derive d plans s w bs z os xs read codec initial safe observed ok
  rw [decisions read] at ok
  exact full derive d plans s w bs z os codec initial safe observed ok

open NativeOwnerDelivery (delivery loader loaded account)
open NativeCredentialExample (fixture)
open NativeSeriesExample (fund)
open SignedExample (sk pk)
open SignerCommitment.Projection (ed)
open PermitFunding (people)

def direct : Config := ⟨some sk,none,pk⟩
def external : Config := ⟨none,some (some sk),pk⟩
def changed : Config := ⟨none,some (some pk),pk⟩

theorem read_ok {a : Config} (ok : borrow derive a = some (ed pk)) :
    Reads derive delivery 369 369 a := by
  refine ⟨⟨loader,.finished 0 [account] "",[],rfl,loaded⟩,?_⟩
  rw [ok]
  change true = SignerCommitment.Projection.binds AccountHeader.blake
    (I105Readings.Projection.decode 369 (Authority.Projection.authority 369 pk)) (some (ed pk))
  rw [Authority.matching]
  rfl

theorem sources :
    (Reads fixture delivery 369 369 direct ∧ Source direct sk) ∧
    (Reads fixture delivery 369 369 external ∧ Source external sk) ∧
    borrow fixture ⟨some sk,some (some sk),pk⟩ = none ∧
    borrow fixture ⟨some sk,some none,pk⟩ = none ∧
    borrow fixture ⟨none,some none,pk⟩ = none ∧
    borrow fixture ⟨none,none,pk⟩ = none ∧
    borrow id direct = none := by
  exact ⟨⟨read_ok rfl,.inl ⟨rfl,rfl⟩⟩,⟨read_ok rfl,.inr ⟨rfl,rfl⟩⟩,rfl,rfl,rfl,rfl,
    by decide +kernel⟩

theorem observed (e k v h z) :
    Observed fixture [fund e k v h z] [.browser pk pk] := by
  change Aligned fixture [SignerTimeline.Event.send (p := people) 0 (.browser delivery)]
    [.browser pk pk]
  exact .cons (.browser (p := people) (k := 0) (d := delivery) (a := external)
    sources.2.1.1 sources.2.1.2) .nil

/-- The synthetic identity derivation accepts the second pair. With a
    different seed the original browser pair fails, despite equal public
    keys. This shows why the cross-read premise cannot be dropped. -/
theorem need_stable (e k v h z) :
    Reads id delivery 369 369 changed ∧ ¬ Source changed sk ∧
    check [.browser pk changed.publicKey] = true ∧
    clean id [fund e k v h z] = false ∧
    ¬ Observed id [fund e k v h z] [.browser pk changed.publicKey] := by
  have fail : clean id [fund e k v h z] = false :=
    Bool.eq_false_iff.mpr fun ok => NativeCredentialExample.pair.2
      ((NativeCredentialExample.exact_key ..).mp ok)
  have ok : check [.browser pk changed.publicKey] = true := by decide +kernel
  refine ⟨read_ok rfl,?_,ok,fail,?_⟩
  · rw [← CredentialReads.select_iff]
    decide +kernel
  · intro aligned
    exact Bool.false_ne_true (fail.symm.trans ((equivalent aligned).symm.trans ok))

end SoraSwap.NativeCredentialReceipt
