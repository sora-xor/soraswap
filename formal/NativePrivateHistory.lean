/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateHistory
import SoraSwap.PrivateToken
import NativeCredentialReceipt
import NativeCredentialPrivacy

/-!
Replace the assumed seed agreement in the two-read payment proof with
the local comparison of actual inputs. The complete timeline and the
correspondence of the observed native reads remain assumptions.
-/
namespace SoraSwap.NativePrivateHistory

open SigningFiles (Bytes)
open CredentialBinding (Derive)
open PrivateHistory (Observation Authentic Stable passed stable receipt event)
open NativeCredentials (run clean)
open NativePortfolio (Plan)
open NativeSeries (Block Settings Runs packets steps)
open NativeProgram (Store)
open NativeCompact (Record)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {n : Nat} {p : Population} {derive : Derive}
  {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
  {bs : List (Block p n)} {xs : List (Observation p)}
  {d : Settings n} {plans : List (Plan n)} {s : Ledger.State n}
  {w z : Store} {os : List Record}

structure Linked (derive : Derive) (bs : List (Block p n)) (xs : List (Observation p)) : Prop where
  native : Authentic derive xs
  order : xs.map event = MultiSigner.events (steps bs)

def output (table : List Rule) (fs : List AssetBinding.Function) (derive : Derive)
    (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n) (w : Store)
    (bs : List (Block p n)) (xs : List (Observation p)) :=
  run table fs d plans (passed derive xs) (packets table d s w bs)

theorem verdict (seen : Linked derive bs xs) :
    passed derive xs = (xs.all stable && clean derive bs) := by
  rw [PrivateHistory.exact_check seen.native,seen.order,NativeCredentials.clean_eq]

theorem output_iff (seen : Linked derive bs xs) :
    output table fs derive d plans s w bs xs = some os ↔
      Stable xs ∧ NativeCredentialPrivacy.output table fs derive d plans s w bs = some os := by
  rw [output,verdict seen,← PrivateHistory.stable_iff,NativeCredentialPrivacy.output]
  cases xs.all stable <;> simp [run]

def FileProtection (xs : List (Observation p)) : Prop :=
  ∀ k d a, Observation.browser k d a ∈ xs →
    ∀ raw, a.file = some (some raw) →
      PrivateAdmission.read raw = some (p.secret k) ∧
      ∀ (inputs : List Bytes) (creds : ClientEcho.Credentials)
        (codecs : ResponseTokens.Codecs) (files : List (Bool × Bytes)),
        inputs.mapM PrivateToken.token = some creds.files → raw ∈ inputs →
        ClientEcho.Projection.passed codecs creds files = true →
        let stream := (files.map Prod.snd).flatten
        ¬ List.IsInfix raw stream ∧ ¬ List.IsInfix raw (OutputEscapes.decode stream)

theorem protected_files (same : Stable xs) : FileProtection xs := by
  intro k d a mem raw file
  have read := PrivateSelection.file_read (same k d a mem) file
  refine ⟨read,?_⟩
  intro inputs creds codecs files supplied provided scan
  have safe := PrivateToken.protected_stream supplied provided read scan
  exact ⟨safe.1 raw read,safe.2 raw read⟩

structure Report (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function)
    (derive : Derive) (d : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)) : Prop where
  same : Stable xs
  files : FileProtection xs
  aligned : NativeCredentialReceipt.Observed derive bs (xs.map (receipt derive))
  credentials : NativeCredentials.Report entries table fs derive d plans s w bs z os

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (derive : Derive) (d : Settings n) (plans : List (Plan n))
    (s : Ledger.State n) (w : Store) (bs : List (Block p n)) (z : Store) (os : List Record)
    (xs : List (Observation p)), Linked derive bs xs →
    (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    Runs d s w bs z →
    output table fs derive d plans s w bs xs = some os →
    Report entries table fs derive d plans s w bs z os xs

theorem verified (full : NativeCredentialReceipt.Checked entries table fs) :
    Checked entries table fs := by
  intro n p derive d plans s w bs z os xs seen codec initial safe observed ok
  obtain ⟨same,result⟩ := (output_iff seen).mp ok
  have aligned : NativeCredentialReceipt.Observed derive bs (xs.map (receipt derive)) := by
    rw [NativeCredentialReceipt.Observed,← seen.order]
    exact PrivateHistory.aligned seen.native same
  refine ⟨same,protected_files same,aligned,full derive d plans s w bs z os _ aligned
    codec initial safe observed ?_⟩
  rw [NativeCredentialReceipt.decisions aligned]
  exact result

open NativeCredentialPrivacy (history pack unpack)

theorem recovered (seen : Linked derive bs xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (ok : output table fs derive d plans s w bs xs = some os) :
    os.map unpack = history d s w bs ∧ (history d s w bs).map pack = os :=
  NativeCredentialPrivacy.accepted codec ((output_iff seen).mp ok).2

theorem disclosure {m : Nat} {q : Population} {other : Derive}
    {tbl : List Rule} {gs : List AssetBinding.Function} {c : Settings m}
    {more : List (Plan m)} {t : Ledger.State m} {u : Store} {cs : List (Block q m)}
    {ys : List (Observation q)}
    (left : ∀ k, p.fields k = BodyCodec.decode) (right : ∀ k, q.fields k = BodyCodec.decode)
    (one : Linked derive bs xs) (two : Linked other cs ys) :
    let x := output table fs derive d plans s w bs xs
    let y := output tbl gs other c more t u cs ys
    x = y ↔ x.isSome = y.isSome ∧ (x.isSome = true → history d s w bs = history c t u cs) := by
  exact NativeCredentialPrivacy.compare_outputs (recovered one left) (recovered two right)

end SoraSwap.NativePrivateHistory
