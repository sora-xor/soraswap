/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CredentialBinding
import SoraSwap.Authority

/-!
A browser delivery uses a frozen signing configuration. Native intent
verification loads its own configuration. Track the two reads separately.
This projection starts after Ed25519 decoding. The derivation function
and the correspondence between reads and decoded inputs are external.
-/
namespace SoraSwap.CredentialReads

open CredentialBinding (Derive Confirmed matchesPair)
open SigningBoundary (Seed)
open SignedCalls (Context)
open BrowserSubmission (Delivery)
open SignerCommitment (Collision)
open SignerCommitment.Projection (Key ed binds)
open SignerDiagnostics (Flags Run)
open I105Readings.Projection (decode)

/-- An absent file setting differs from a configured file that failed to
    produce a seed. A failed file read cannot enable an inline fallback. -/
structure Config where
  direct : Option Seed
  file : Option (Option Seed)
  publicKey : Seed

def select (a : Config) : Option Seed :=
  match a.direct, a.file with
  | some sk, none => some sk
  | none, some result => result
  | _, _ => none

def Source (a : Config) (sk : Seed) : Prop :=
  (a.direct = some sk ∧ a.file = none) ∨
  (a.direct = none ∧ a.file = some (some sk))

def borrow (derive : Derive) (a : Config) : Option Key :=
  (select a).bind fun sk => if derive sk = a.publicKey then some (ed a.publicKey) else none

variable {a : Config} {derive : Derive} {sk : Seed} {key : Key}
  {c : Context} {d : Delivery c} {chain other : UInt16}

theorem select_iff : select a = some sk ↔ Source a sk := by
  cases a with
  | mk direct file pk => cases direct <;> cases file <;> simp [select,Source]

theorem unique (first : Source a sk) {next : Seed} (second : Source a next) : sk = next :=
  Option.some.inj ((select_iff.mpr first).symm.trans (select_iff.mpr second))

theorem borrow_iff :
    borrow derive a = some key ↔
    ∃ seed, Source a seed ∧ a.publicKey = derive seed ∧ key = ed a.publicKey := by
  simp only [borrow,Option.bind_eq_some_iff,select_iff]
  constructor
  · rintro ⟨seed,src,ok⟩
    split at ok
    · rename_i eq
      exact ⟨seed,src,eq.symm,(Option.some.inj ok).symm⟩
    · contradiction
  · rintro ⟨seed,src,same,rfl⟩
    exact ⟨seed,src,ite_eq_left same.symm⟩

/-- Link both configuration reads to one concrete browser delivery. -/
structure Reads (derive : Derive) (d : Delivery c) (chain other : UInt16) (a : Config) : Prop where
  loader : ∃ (p : Flags) (r : Run) (warnings : List String), p.publicPlaceholder = false ∧
    Authority.Projection.readBinding d.input.pub chain p r =
      .ok (some d.input.prep.raw.scope.account, warnings)
  verifier : d.exchange.keyBound =
    binds AccountHeader.blake (decode other d.exchange.selected) (borrow derive a)

def Clash (c : Context) (a : Config) :=
  Collision AccountHeader.blake (ed c.pk) (ed a.publicKey)

theorem delivered (reads : Reads derive d chain other a) :
    Authority.Exact d chain other (borrow derive a) ∧
    (∃ seed, Source a seed ∧ a.publicKey = derive seed) ∧
    (c.pk = a.publicKey ∨ Clash c a) := by
  obtain ⟨p,r,w,real,ok⟩ := reads.loader
  have full := Authority.from_loader (d := d) real ok reads.verifier
  obtain ⟨k,hit,_,_,same⟩ := full.agreement
  obtain ⟨seed,source,pair,rfl⟩ := borrow_iff.mp hit
  refine ⟨full,⟨seed,source,pair⟩,same.imp_left ?_⟩
  intro eq
  exact Subtype.ext (congrArg Key.payload eq.symm)

/-- A disagreement between the configured public key and the derived
    key identifies a change of seed or a specific commitment collision. -/
theorem mismatch (reads : Reads derive d chain other a)
    (bad : matchesPair derive d.sent.call.secret d.sent.call.pub = false) :
    ∃ seed, Source a seed ∧ a.publicKey = derive seed ∧
      (seed ≠ c.sk ∨ (c.pk ≠ a.publicKey ∧ Clash c a)) := by
  obtain ⟨_,⟨seed,source,pair⟩,same⟩ := delivered reads
  refine ⟨seed,source,pair,?_⟩
  by_cases eq : seed = c.sk
  · subst seed
    have diff : c.pk ≠ a.publicKey := fun h =>
      Bool.false_ne_true (bad.symm.trans ((CredentialBinding.configured d.sent).mpr (h.trans pair)))
    exact .inr ⟨diff,same.resolve_left diff⟩
  · exact .inl eq

theorem stable_iff (reads : Reads derive d chain other a) (stable : Source a c.sk) :
    matchesPair derive d.sent.call.secret d.sent.call.pub = true ↔ c.pk = a.publicKey := by
  obtain ⟨_,⟨seed,source,pair⟩,_⟩ := delivered reads
  rw [CredentialBinding.configured,pair,unique source stable]

theorem public_iff (reads : Reads derive d chain other a) :
    c.pk = a.publicKey ↔ ¬ Clash c a := by
  constructor
  · rintro eq ⟨u,v,left,right,different,_⟩
    rw [eq] at left
    exact different (Option.some.inj (left.symm.trans right))
  · exact (delivered reads).2.2.resolve_right

theorem pair (reads : Reads derive d chain other a) (stable : Source a c.sk)
    (separate : ¬ Clash c a) :
    matchesPair derive d.sent.call.secret d.sent.call.pub = true :=
  (stable_iff reads stable).mpr ((delivered reads).2.2.resolve_right separate)

theorem confirmed (reads : Reads derive d chain other a) (stable : Source a c.sk)
    (separate : ¬ Clash c a) {sig : String} (bound : BrowserSubmission.Bound d sig) :
    Confirmed derive d.sent sig :=
  CredentialBinding.confirmed
    ((CredentialBinding.configured d.sent).mp (pair reads stable separate)) bound.evidence

/-- A sufficient condition for equal decoded seeds across two sampled
    reads. The decoders need only agree on the initial bytes. The history
    spans both reads, including the interval between them. -/
theorem same_seed {first last : FileIdentity.File}
    {xs gap ys : List FileIdentity.File} {left right : SigningFiles.Bytes}
    {browser native : SigningFiles.Bytes → Option Seed}
    (history : FileIdentity.History first (xs ++ gap ++ ys) last)
    (unchanged : first.stamp.ctimeNs = last.stamp.ctimeNs)
    (firstRead : FileIdentity.Reads 0 xs left) (nextRead : FileIdentity.Reads 0 ys right)
    (agree : browser first.bytes = native first.bytes)
    (parsed : browser left = some c.sk)
    (selected : select a = native right) :
    Source a c.sk := by
  have stable := FileIdentity.all_stable history unchanged
  have one := FileIdentity.read_stable first.bytes firstRead fun f h =>
    stable f (by simp [h])
  have two := FileIdentity.read_stable first.bytes nextRead fun f h =>
    stable f (by simp [h])
  rw [List.drop_zero] at one two
  rwa [← select_iff,selected,two,← agree,← one]

end SoraSwap.CredentialReads
