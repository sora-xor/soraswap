/- SPDX-License-Identifier: Apache-2.0 -/
import NativePrivatePayment
import SoraSwap.PrivateCoverage

/-!
An optional offline release rule. Require both the payment proof and
coverage of the actual signers by the CLI scan. Nothing here authenticates
the observations or enables this check in a deployed CLI.
-/
namespace SoraSwap.NativePrivateRelease

open PrivateHistory (Observation event)
open NativePrivateHistory (Linked output)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs steps)
open NativeProgram (Store)
open NativeCompact (Record)
open NativeCredentialPrivacy (unpack pack history)
open CredentialBinding (Derive Uses)
open PrivateCoverage (scan Protected Complete)
open SigningFiles (Bytes)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)

structure Inspection where
  codecs : ResponseTokens.Codecs
  credentials : ClientEcho.Credentials
  idle : List Nat
  privateText : List String
  files : List (Bool × Bytes)

def stream (a : Inspection) := (a.files.map Prod.snd).flatten

def release (table : List Rule) (fs : List AssetBinding.Function) (derive : Derive)
    {p : Population} {n : Nat} (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (xs : List (Observation p)) (a : Inspection) :=
  if scan a.codecs a.credentials (xs.map event) a.idle a.privateText a.files then
    output table fs derive d plans s w bs xs
  else none

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record} {a : Inspection}

theorem release_iff (seen : Linked derive bs xs) :
    release table fs derive d plans s w bs xs a = some os ↔
      scan a.codecs a.credentials (MultiSigner.events (steps bs)) a.idle a.privateText a.files = true ∧
      output table fs derive d plans s w bs xs = some os := by
  rw [release,seen.order]
  split <;> simp_all

theorem permitted (covered : scan a.codecs a.credentials (xs.map event)
    a.idle a.privateText a.files = true) :
    release table fs derive d plans s w bs xs a = output table fs derive d plans s w bs xs := by
  rw [release,covered,ite_eq_left rfl]

theorem denied (absent : scan a.codecs a.credentials (xs.map event)
    a.idle a.privateText a.files = false) :
    release table fs derive d plans s w bs xs a = none := by
  rw [release,absent]; rfl

theorem missing (seen : Linked derive bs xs) {i : Nat}
    (use : Uses (MultiSigner.events (steps bs)) i ∨ i ∈ a.idle)
    (absent : ∀ t, ClientEcho.Seed a.codecs a.credentials t →
      SigningKeys.Projection.parse .secret t ≠ some (p.secret i)) :
    release table fs derive d plans s w bs xs a = none := by
  rw [release,seen.order,PrivateCoverage.missing use absent]; rfl

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection) : Prop where
  payments : NativePrivatePayment.Report entries table fs derive d plans s w bs z os xs
  coverage : Complete a.codecs a.credentials (MultiSigner.events (steps bs)) a.idle a.privateText
  inspected : ClientEcho.Projection.passed a.codecs a.credentials a.files = true
  keys : ∀ i, Uses (MultiSigner.events (steps bs)) i ∨ i ∈ a.idle →
    Protected (p.secret i) (stream a)
  aliases : ∀ k req j delivery, SharedSafety.Released p k req j delivery →
    SignerTimeline.Event.send j (.browser delivery) ∈ MultiSigner.events (steps bs) →
    Protected (p.secret k) (stream a)
  privateData : ∀ t ∈ a.privateText, ∀ u : String, u ≠ "" →
    (u = t ∨ u = a.codecs.jsonEscape t ∨ u = a.codecs.urlQuote t ∨ u = a.codecs.base64 t) →
    ¬ List.IsInfix (ClientEcho.utf8 u) (stream a) ∧
    ¬ List.IsInfix (ClientEcho.utf8 u) (OutputEscapes.decode (stream a))

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) (a : Inspection), Linked derive bs xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    release table fs derive d plans s w bs xs a = some os →
    Report entries table fs derive d plans s w bs z os xs a

theorem verified (full : NativePrivatePayment.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs a seen codec initial safe observed ok
  obtain ⟨scanned,accepted⟩ := (release_iff seen).mp ok
  obtain ⟨complete,inspected⟩ := PrivateCoverage.scan_iff.mp scanned
  refine ⟨full derive d plans s w bs z os xs seen codec initial safe observed accepted,
    complete,inspected,fun _ use => PrivateCoverage.signer scanned use,?_,
    fun _ hit _ nonempty form => PrivateCoverage.sensitive scanned hit nonempty form⟩
  intro k req j delivery same hit
  rw [show p.secret k = p.secret j from same.1]
  exact PrivateCoverage.signer scanned (.inl (.inl ⟨_,hit⟩))

theorem recovered (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : release table fs derive d plans s w bs xs a = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os :=
  NativePrivateHistory.recovered seen codec ((release_iff seen).mp ok).2

theorem disclosure {m : Nat} {q : Population} {other : Derive}
    {tbl : List Rule} {gs : List AssetBinding.Function} {c : Settings m}
    {more : List (Plan m)} {t : Ledger.State m} {u : Store} {cs : List (Block q m)}
    {ys : List (Observation q)} {b : Inspection}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive bs xs) (two : Linked other cs ys) :
    let x := release table fs derive d plans s w bs xs a
    let y := release tbl gs other c more t u cs ys b
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true → history d s w bs = history c t u cs) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

end SoraSwap.NativePrivateRelease
