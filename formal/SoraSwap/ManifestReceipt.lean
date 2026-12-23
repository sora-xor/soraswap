/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestCustody
import SoraSwap.FragmentGuard
import SoraSwap.WriterCustody

/-!
Attach the conditional manifest signing result to the precise credential
of a journal row. The browser and publisher need not run together or
submit the same transaction. Matching file evidence is required.
-/
namespace SoraSwap.ManifestReceipt

open ManifestSigning (Tools Job Post submit register prepare Bound)
open ManifestCustody (Session Ready captures stage)
open ManifestFees (Quote)
open KeyContinuity (content written Export)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open SignerTimeline (Population)
open MultiSigner (Step Row events)
open KeyCustody (Staged Matches Stored)
open CurlRelease.Projection (codecs)

structure Output where
  stdout : Bytes
  stderr : Bytes
  -- Additional credentials selected at scan time.
  credentials : ClientEcho.Credentials
  codecs : ResponseTokens.Codecs
  stderrCleanup : Bool
  exitCode : Nat
  keyCleanup : Bool

def combined (o : Output) := o.stdout ++ [10] ++ o.stderr

def checked (o : Output) (secret : String) :=
  FragmentGuard.check (codecs o.codecs) {o.credentials with files := [secret]} (combined o)

def waitForPin (o : Output) (file : Option Bytes) :=
  o.stderrCleanup && ((file.bind PrivateToken.token).any (checked o)) &&
  o.exitCode == 0 && o.keyCleanup

def attempt (s : Session) (xs : List FileCustody.Action) (t : Tools) (j : Job) (q : Quote) :=
  (captures s (stage s xs)).1.bind fun raw => submit t j raw q

def waiting (s : Session) (xs : List FileCustody.Action) (o : Output) :=
  waitForPin o (captures s (stage s xs)).2

variable {s : Session} {key : String} {e : Export} {xs : List FileCustody.Action}
  {t : Tools} {j : Job} {q : Quote} {post : Post} {o : Output} {k : Seed}

theorem wait_iff (ready : Ready s key e xs) :
    waiting s xs o = true ↔ o.stderrCleanup = true ∧
      (∃ secret, PrivateToken.token (written e) = some secret ∧ checked o secret = true) ∧
      o.exitCode = 0 ∧ o.keyCleanup = true := by
  rw [waiting,ManifestCustody.same_bytes ready]
  cases h : PrivateToken.token (written e) <;> simp [waitForPin,h,and_assoc]

theorem post_iff (ready : Ready s key e xs) :
    attempt s xs t j q = some post ↔
      ∃ sk, ManifestKey.read t.derive (written e) = some sk ∧ register t j sk q = some post := by
  rw [attempt,ManifestCustody.same_bytes ready]
  exact ManifestSigning.submitted

def Protected (k : Seed) (o : Output) :=
  PrivateRecordPrivacy.TextSafe k (combined o) ∧
  SeedEcho.Safe k (combined o) ∧ SeedEcho.Safe k (OutputEscapes.decode (combined o)) ∧
  ∀ part, List.IsInfix part (combined o) → ∀ view, CurlRelease.Reading part view →
    PrivateRecordPrivacy.NoSpelling k view ∧ CurlRelease.Hidden k view ∧ SeedScreen.Hidden k view

theorem protected_output (load : ManifestKey.read t.derive (written e) = some k)
    (token : PrivateToken.token (written e) = some key) (scan : checked o key = true) :
    Protected k o := by
  have complete := (SeedApproval.checked.mp
    (FragmentGuard.fragments.mp scan _ (List.infix_refl _))).1
  have h := ManifestScan.covered load token (by simp) complete
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] at h
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro part inside view seen
  obtain ⟨norm,parsed⟩ := ManifestScan.token_exact load token
  have selected : ClientEcho.Seed (codecs o.codecs) {o.credentials with files := [key]}
      (PrivateRecord.text k) :=
    .normalized (List.mem_append_right _ List.mem_cons_self) norm
  obtain ⟨clear,hidden⟩ := FragmentGuard.protectedPart scan inside
  have passed := (SeedApproval.checked.mp (FragmentGuard.fragments.mp scan part inside)).1
  have text : PrivateRecordPrivacy.TextSafe k part := by
    simpa using PrivateRecordPrivacy.staged_text passed selected parsed
  exact ⟨SignerSpelling.reading text seen,(clear.2 view seen).2 _ selected _ parsed,
    hidden _ selected _ parsed view seen⟩

/-- A send attempt precedes the scan and cleanup. A subsequent error
    prevents the visibility wait but does not retract the POST. -/
theorem suppression (ready : Ready s key e xs) (sent : attempt s xs t j q = some post)
    (leak : ∀ k, register t j k q = some post → ¬ Protected k o) :
    waiting s xs o = false := by
  obtain ⟨sk,load,reg⟩ := (post_iff ready).mp sent
  apply Bool.eq_false_iff.mpr
  intro waited
  obtain ⟨_,⟨_,tok,clean⟩,_⟩ := (wait_iff ready).mp waited
  exact leak sk reg (protected_output load tok clean)

structure Linked (t : Tools) (j : Job) (q : Quote) (post : Post) (k : Seed)
    (a : Staged) (o : Output) : Prop where
  literal : ManifestKey.strip a.key = PrivateRecord.text k
  positive : PrivateRecord.Nonzero k
  file : ManifestKey.read t.derive (written a.file) = some k
  sent : register t j k q = some post
  authority : Bound t j.pin k
  quoteRequest : prepare t j k = some post.ask
  exactFees : ManifestFees.Authorized j.pin.authority q
  payload : post.payload = ⟨j.pin,q.intent⟩
  signature : t.txSign k post.payload = some post.signature
  witness : post.witness = t.derive k
  wire : post.body = t.versioned post.payload post.witness post.signature
  scan : PrivateToken.token (written a.file) = some (PrivateRecord.text k)
  guards : Protected k o

def session (a : Staged) (publisher scanner cleaner : Nat) : Session :=
  ⟨a.user,a.writer,publisher,scanner,cleaner⟩

variable {a : Staged} {pubFd scanFd cleanupFd : Nat}

theorem linked (stored : Stored k a)
    (ready : Ready (session a pubFd scanFd cleanupFd) a.key a.file a.events)
    (sent : attempt (session a pubFd scanFd cleanupFd) a.events t j q = some post)
    (ok : waiting (session a pubFd scanFd cleanupFd) a.events o = true) :
    Linked t j q post k a o := by
  obtain ⟨sk,load,reg⟩ := (post_iff ready).mp sent
  have eq : written a.file = content a.key := stored.emitted.symm.trans stored.secret
  obtain ⟨rfl,nz,canonical⟩ := (ManifestKey.agreement stored.selected).mp (eq ▸ load :
    ManifestKey.read t.derive (content a.key) = some sk)
  obtain ⟨valid,bound,ask,payload,_,witness,signed,wire⟩ := ManifestSigning.accepted reg
  obtain ⟨_,⟨token,tok,clean⟩,_⟩ := (wait_iff ready).mp ok
  refine ⟨canonical,nz,load,reg,bound,ask,valid,payload,signed,witness,wire,?_,
    protected_output load tok clean⟩
  have same := ManifestScan.exported (derive := t.derive) (eq ▸ load) (eq ▸ tok) stored.selected
  exact tok.trans (congrArg some same)

/-- This implication is about a shared export of the charged signer's
    key. No claim that every trader or every row uses a publisher. -/
def Related (k : Seed) {p : Population} (who : Nat)
    (d : BrowserSubmission.Delivery (p.context who)) :=
  ∀ (a : Staged) (pubFd scanFd cleanupFd : Nat) (t : Tools) (j : Job) (q : Quote)
    (post : Post) (o : Output),
    Matches (p := p) (j := who) d a → (KeyCustody.ending a).control.links = 1 →
    attempt (session a pubFd scanFd cleanupFd) a.events t j q = some post →
    waiting (session a pubFd scanFd cleanupFd) a.events o = true →
    Linked t j q post k a o

theorem evidence {p : Population} {user who : Nat} {req : CanonicalRequest.Accepted}
    {d : BrowserSubmission.Delivery (p.context who)} {signers : KeyCustody.Session}
    (h : KeyCustody.Evidence p user req who d signers) :
    Related (p := p) (p.secret user) who d := by
  intro a pub scan cleanup _ _ _ _ _ m one sent ok
  exact linked (h.exportFile a m) ⟨m.published,m.actions,one⟩ sent ok

theorem journal {n : Nat} {p : Population} {logs : WriterCustody.Sessions p}
    {d : PostedHistory.Policy n} {m : WriterAmounts.Model n} {state : Ledger.State n}
    {history : List (Step p n)} {before after : List (Row n)} {row : Row n}
    (h : WriterCustody.Evidence logs d m state history before row after) :
    ∃ l x r left right u v last approval req who delivery pre tail,
      WriterReceipt.Receipt d state history before row after l x r left right u v last approval req ∧
      WriterKey.Signed (p := p) d.users approval.ticket.key req (WriterBody.input approval.ticket)
        who delivery ∧
      events l = pre ++ .send who (.browser delivery) :: tail ∧
      KeyCustody.Evidence p approval.ticket.key req who delivery (logs pre who delivery) ∧
      Related (p := p) (p.secret approval.ticket.key) who delivery := by
  obtain ⟨l,x,r,left,right,u,v,last,approval,req,_,_,_,_,who,delivery,receipt,_,_,_,_,_,_,
    signed,_,pre,tail,atEvent,keys⟩ := h
  exact ⟨l,x,r,left,right,u,v,last,approval,req,who,delivery,pre,tail,receipt,signed,atEvent,
    keys,evidence keys⟩

end SoraSwap.ManifestReceipt
