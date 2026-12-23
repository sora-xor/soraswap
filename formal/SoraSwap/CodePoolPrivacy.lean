/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePoolHistory

/-!
Compare two checked images, hosts and fill handles for the same public
trade. Protect an explicit rendering of the authorized asset movements,
physical bin IDs, reserve updates, fees and returned amount. Include
arbitrary preceding and following bytes in the same disclosure check.
-/
namespace SoraSwap.CodePoolPrivacy
open CodePolicy (Loaded)
open CodePoolBundle (Checked)
open CodePoolExecution (Snapshot)
open CodePoolHistory (Payment)
open CodePoolApproval (expected proposal caller enclose)
open CodePoolLedger (prepare Plan)
open CodeBinWalk (Trace)
open CodeQuoteEval (Inputs)
open CodeRoutePublication (Safe)
open CodeRouteAttribution (History Source)
open ClientEcho (Credentials utf8)
open CodePublicFrame (Names render)
open CanonicalRequest (Bytes)
open MultiSigner (events)
open ResponseTokens (Codecs)
open SwapIntent (Venue)
open Privacy (Secrets)

variable {n : Nat} {x y : Loaded} {v : Venue n} {i : Fin n} {e other : Inputs}

theorem independent (left : Checked x) (right : Checked y)
    (a : Snapshot v e i) (b : Snapshot v other i)
    (first second : Trace → Nat) (q m : Nat) (full : Bool) :
    prepare x.file e v first q m full = prepare y.file other v second q m full := by
  rw [CodePoolLedger.prepared left a,CodePoolLedger.prepared right b]

theorem hidden (files : Secrets → Loaded) (env : Secrets → Inputs) (handles : Secrets → Trace → Nat)
    (images : ∀ k, Checked (files k)) (same : ∀ k, Snapshot v (env k) i)
    (q m : Nat) (full : Bool) :
    ∀ k j, prepare (files k).file (env k) v (handles k) q m full =
      prepare (files j).file (env j) v (handles j) q m full :=
  fun k j => independent (images k) (images j) (same k) (same j) _ _ _ _ _

theorem quotes (left : Checked x) (right : Checked y)
    (valid : BinIndex.Valid v.pool.ids v.pool.active v.pool.step)
    (e other : Inputs) (first second : Trace → Nat) (q m : Nat) (d : Int) (full : Bool) :
    CodePoolEval.view x.file e (CodePoolWalk.planner x.file e v.pool first) q d m full =
      CodePoolEval.view y.file other (CodePoolWalk.planner y.file other v.pool second) q d m full := by
  by_cases correct : d = if v.base then 1 else 0
  · rw [correct,CodePoolExecution.quoted left valid,CodePoolExecution.quoted right valid]
  by_cases bad : d ≠ 0 ∧ d ≠ 1
  · rw [CodePoolPublic.invalid left.programs _ _ _ _ _ _ bad,
      CodePoolPublic.invalid right.programs _ _ _ _ _ _ bad]
  obtain ⟨b,h⟩ : ∃ b : Bool, d = if b then 1 else 0 := by
    by_cases zero : d = 0
    · exact ⟨false,zero⟩
    · exact ⟨true,by simp; omega⟩
  have wrong : b ≠ v.pool.cfg.baseInput := by
    intro equal
    apply correct
    rw [h,equal]
    rfl
  rw [h,CodePoolPublic.projected left.programs,CodePoolPublic.projected right.programs]
  simp [CodePoolWalk.planner,wrong]

abbrev Chunks := List (Bool × Bytes)

def bin (base : Bool) (w : SwapExecution.Write) : Chunks :=
  [toString (BinCache.orient base w.key),AssetNumber.magnitude w.base,
    AssetNumber.magnitude w.quoteReserve,AssetNumber.magnitude w.fee].map fun s => (true,utf8 s)

def chunks (names : Names n) (scope : String) (base : Bool) (ops : List (Ledger.Op n))
    (writes : List SwapExecution.Write) (result : Nat) : Chunks :=
  writes.flatMap (bin base) ++
    CodeLogProtection.chunks (ops.map (fun op => render names op [scope])) ++
    [(true,utf8 (AssetNumber.magnitude result))]

variable {p : SignerTimeline.Population} {h : History p n} {s : Source p n}
  {u z : SwapHistory.State n} {names : Names n} {scope : String}
  {prior later : Chunks} {c : Codecs} {creds : Credentials} {idle : List Nat} {texts : List String}

def projected (h : History p n) (s : Source p n) (names : Names n) (scope : String) :=
  let venue := h.pool.snapshot s.approval.ticket
  chunks names scope venue.base s.call.inv.ops
    (SwapExecution.posted venue.pool s.amounts.amount) s.amounts.paid

def output (x : Loaded) (e : Inputs) (handle : Trace → Nat) (h : History p n)
    (s : Source p n) (names : Names n) (scope : String) :=
  let venue := h.pool.snapshot s.approval.ticket
  (proposal x e venue s.route s.amounts handle).map fun a =>
    chunks names scope venue.base (enclose venue s.route s.amounts a) a.writes a.result

def passes (h : History p n) (s : Source p n) (names : Names n) (scope : String)
    (prior later : Chunks) (c : Codecs) (creds : Credentials) (idle : List Nat)
    (texts : List String) :=
  PrivateCoverage.scan c creds (events h.steps) idle texts
    (prior ++ projected h s names scope ++ later)

theorem rendered (paid : Payment x h s u z)
    (snap : Snapshot (h.pool.snapshot s.approval.ticket) e
      (caller (h.pool.snapshot s.approval.ticket) s.route s.amounts))
    (handle : Trace → Nat) (names : Names n) (scope : String) :
    output x e handle h s names scope = some (projected h s names scope) := by
  simp only [output,paid.replay.proposed _ _ snap,Option.map_some,paid.replay.ordered]
  rfl

theorem protectedOutput (paid : Payment x h s u z)
    (snap : Snapshot (h.pool.snapshot s.approval.ticket) e
      (caller (h.pool.snapshot s.approval.ticket) s.route s.amounts))
    (handle : Trace → Nat) (ok : passes h s names scope prior later c creds idle texts = true) :
    ∃ files, output x e handle h s names scope = some files ∧
      let raw := ((prior ++ files ++ later).map Prod.snd).flatten
      Safe p s.approval.ticket.key c texts raw ∧ Safe p s.profile c texts raw ∧
      ∀ i, CredentialBinding.Uses (events h.steps) i ∨ i ∈ idle → Safe p i c texts raw := by
  have all : ∀ i, CredentialBinding.Uses (events h.steps) i ∨ i ∈ idle →
      Safe p i c texts ((prior ++ projected h s names scope ++ later).map Prod.snd).flatten := by
    intro i use
    exact ⟨PrivateCoverage.signer ok use,PrivateCoverage.signer_text ok use,
      fun _ hit _ nonempty form => PrivateCoverage.sensitive ok hit nonempty form⟩
  have signer := all _ (.inl paid.used)
  refine ⟨_,rendered paid snap handle _ _,?_,signer,all⟩
  obtain ⟨key,text,sensitive⟩ := signer
  rw [← paid.signed.same] at key text
  exact ⟨key,text,sensitive⟩

theorem stableKey (paid : Payment x h s u z)
    (snap : Snapshot (h.pool.snapshot s.approval.ticket) e
      (caller (h.pool.snapshot s.approval.ticket) s.route s.amounts))
    (handle : Trace → Nat) (ok : passes h s names scope prior later c creds idle texts = true)
    {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod first second key s.delivery)
    (clock : KeyContinuity.SameClock first second)
    (written : KeyContinuity.Published user key out) (source : creds.privateKey = decode first.raw) :
    ∃ files, output x e handle h s names scope = some files ∧
      let raw := ((prior ++ files ++ later).map Prod.snd).flatten
      SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
        some (p.secret s.approval.ticket.key) ∧
      PrivateRecordPrivacy.TextSafe (p.secret s.approval.ticket.key) raw ∧
      ∀ view ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (KeyContinuity.written out) view ∧
        ¬ List.IsInfix (SigningBoundary.der (p.secret s.approval.ticket.key)) view := by
  exact ⟨_,rendered paid snap handle _ _,WriterKey.protectedOutput paid.signed loaded clock
    written source (PrivateCoverage.scan_iff.mp ok).2⟩

end SoraSwap.CodePoolPrivacy
