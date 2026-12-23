/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBinTranscript
import SoraSwap.CodeBinReceipt

/-!
One disclosure check across the journal, router records, compact bin
queries and decimal replies for a changed record. The checked files
include the boundaries between these representations. The admission
check requires coverage of every active signer and listed private text.
-/
namespace SoraSwap.CodeBinPublication
open CodeBinEval (Host)
open CodeBinTranscript (Row collect readable rebuild)
open CodeBinWalk (Trace)
open CodeBinReceipt (Repriced)
open CodePolicy (Loaded)
open CodeRoutePublication (Safe)
open CodeRouteAttribution (History Source Audited read)
open CodePublicFrame (Names)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open MultiSigner (events journal)
open PostedHistory (posted)
open CanonicalRequest (Bytes)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n} {x : Loaded}
  {hash : CodeTargets.Hash} {dir : CodeTargets.Directory} {id : Int}
  {s : Source p n} {e : Host} {t : Trace} {rs : List Row}

structure Receipt (x : Loaded) (e : Host) (h : History p n) (id : Int)
    (s : Source p n) (t : Trace) (rs : List Row) : Prop where
  paid : Repriced x e h id s t
  calls : collect x.file e (h.pool.snapshot s.approval.ticket).pool h.start.cache.step
    t.visits s.amounts.amount = some rs
  order : rs.map Row.key = t.visits
  exact : rebuild (h.pool.snapshot s.approval.ticket).pool rs s.amounts.amount = t

theorem changed (router : CodeRouteBundle.Checked x hash dir) (image : CodeBinBundle.Checked x.file)
    (ok : Audited h) (sc : CodeBinOffer.Scales e h.pool.terms)
    (different : read x h id ≠ CodeRouteMirror.readRow x.file h.base id) :
    ∃ source tr rows, Receipt x e h id source tr rows := by
  obtain ⟨source,tr,paid⟩ := CodeBinReceipt.changed router image ok sc different
  obtain ⟨rows,calls,order,replayed⟩ := CodeBinTranscript.transcript paid.computed.replayed
  exact ⟨source,tr,rows,paid,calls,order,replayed⟩

theorem unique {s' : Source p n} {t' : Trace} {rs' : List Row}
    (a : Receipt x e h id s t rs) (b : Receipt x e h id s' t' rs') :
    s = s' ∧ t = t' ∧ rs = rs' := by
  obtain ⟨rfl,rfl⟩ := CodeBinReceipt.unique a.paid b.paid
  exact ⟨rfl,rfl,Option.some.inj (a.calls.symm.trans b.calls)⟩

def chunks (rs : List Row) := rs.flatMap fun r =>
  [(true,utf8 r.request),(true,utf8 (AssetNumber.magnitude r.paid))]

def projected (h : History p n) (names : Names n) (scope : String) (rs : List Row) :=
  CodeRoutePublication.chunks names scope ((journal h.start.ledger h.steps).map MultiSigner.Row.op)
    (CodeRoutePublication.projection h.base
      (CodeRoutePosted.rows h.policy h.pool h.height (posted h.start.ledger h.steps))) ++ chunks rs

def output (x : Loaded) (h : History p n) (names : Names n) (scope : String) (rs : List Row) :=
  (CodeRoutePublication.output x names scope h.base h.policy h.pool h.height h.start h.steps).map
    (fun parts => parts ++ chunks rs)

def passes (h : History p n) (names : Names n) (scope : String) (rs : List Row)
    (codecs : Codecs) (creds : Credentials) (idle : List Nat) (texts : List String) :=
  readable rs &&
    PrivateCoverage.scan codecs creds (events h.steps) idle texts (projected h names scope rs)

variable {names : Names n} {scope : String} {codecs : Codecs} {creds : Credentials}
  {idle : List Nat} {texts : List String}

theorem published (image : CodeRouteBundle.Checked x hash dir) (h : History p n)
    (names : Names n) (scope : String) (rs : List Row) :
    output x h names scope rs = some (projected h names scope rs) := by
  rw [output,CodeRoutePublication.output,CodeRoutePublication.captured image]
  rfl

theorem protectedOutput (image : CodeRouteBundle.Checked x hash dir)
    (record : Receipt x e h id s t rs)
    (ok : passes h names scope rs codecs creds idle texts = true) :
    (∀ r ∈ rs, (CodeBinPayload.compact (some r.request)).bind (CodeBinImage.run x.file e) =
      some r.paid) ∧
    ∃ files, output x h names scope rs = some files ∧
      let raw := (files.map Prod.snd).flatten
      Safe p s.approval.ticket.key codecs texts raw ∧ Safe p s.profile codecs texts raw ∧
      ∀ i, CredentialBinding.Uses (events h.steps) i ∨ i ∈ idle → Safe p i codecs texts raw := by
  obtain ⟨valid,pass⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨_,_,release⟩ := record.paid.source.release
  have all : ∀ i, CredentialBinding.Uses (events h.steps) i ∨ i ∈ idle →
      Safe p i codecs texts ((projected h names scope rs).map Prod.snd).flatten := by
    intro i use
    exact ⟨PrivateCoverage.signer pass use,PrivateCoverage.signer_text pass use,
      fun _ hit _ nonempty form => PrivateCoverage.sensitive pass hit nonempty form⟩
  have signer := all _ (.inl release.used)
  refine ⟨CodeBinTranscript.wire record.calls valid,_,published image _ _ _ _,?_,signer,all⟩
  obtain ⟨key,text,sensitive⟩ := signer
  rw [← release.signed.signed.same] at key text
  exact ⟨key,text,sensitive⟩

theorem stableKey (image : CodeRouteBundle.Checked x hash dir)
    (record : Receipt x e h id s t rs)
    (ok : passes h names scope rs codecs creds idle texts = true)
    {decode : Bytes → Option String} {prod : Bool} {first second : KeyContinuity.Reading}
    {key : String} {user : Nat} {out : KeyContinuity.Export}
    (loaded : KeyContinuity.Loaded decode prod first second key s.delivery)
    (clock : KeyContinuity.SameClock first second)
    (written : KeyContinuity.Published user key out) (source : creds.privateKey = decode first.raw) :
    ∃ files, output x h names scope rs = some files ∧
      let raw := (files.map Prod.snd).flatten
      SigningKeys.Projection.parse .secret (ClientEcho.Projection.signerKey key) =
        some (p.secret s.approval.ticket.key) ∧
      PrivateRecordPrivacy.TextSafe (p.secret s.approval.ticket.key) raw ∧
      ∀ view ∈ [raw,OutputEscapes.decode raw],
        ¬ List.IsInfix (KeyContinuity.written out) view ∧
        ¬ List.IsInfix (SigningBoundary.der (p.secret s.approval.ticket.key)) view := by
  obtain ⟨_,_,release⟩ := record.paid.source.release
  exact ⟨_,published image _ _ _ _,WriterKey.protectedOutput release.signed.signed loaded clock
    written source (PrivateCoverage.scan_iff.mp (Bool.and_eq_true_iff.mp ok).2).2⟩

end SoraSwap.CodeBinPublication
