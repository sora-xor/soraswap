/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.BridgeResume
import SoraSwap.FirstCustody
import SoraSwap.SettlementPrivacy

/-!
After installing the refreshed ledger, identify the browser delivery and
signer session for an arbitrary committed bridge row. The posting audit
and the signing proof must select the same approval and the same ledger
step. The ordered event history, policy inputs, signing observations and
credential directory are supplied by the reviewer.
-/
namespace SoraSwap.BridgeResumeCustody
open MultiSigner (Row Step events journal)
open SignerTimeline (Population Event)
open BridgePosted (Manager State At Applied)
open BridgeResume (resume Preserved)
open BridgeRetirement (Book)
open PostedHistory (Policy posted scan)
open WriterCustody (Audited Sessions)
open PrincipalPrivacy (Protected Hidden)
open FirstCustody (First)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {s z : State n}
  {t : Book n} {view : Ledger.State n} {xs : List (Step p n)}
  {before after : List (Row n)} {row : Row n} {logs : Sessions p}
  {policy : SettlementPrivacy.Policy} {ins : PrincipalAudit.Inputs p}
  {entries : List AssetAccess.Entry}

def Screened (policy : SettlementPrivacy.Policy) (ins : PrincipalAudit.Inputs p)
    (xs : List (Step p n)) (j : Nat) (delivery : BrowserSubmission.Delivery (p.context j)) :=
    (∀ raw ∈ PrincipalPrivacy.visible (ins j) delivery.sent,
      Protected policy.toSelection (events xs) raw) ∧
    (∀ raw, ((ins j).destination delivery.sent).basic = some raw →
      ∀ part, List.IsInfix part raw → ∀ decoded, CurlRelease.Reading part decoded →
      ∀ i, CredentialBinding.Uses (events xs) i ∨ i ∈ policy.idle → Hidden (p.secret i) decoded)

/-- Attach the screen to the actual first send used by a committed row.
    Public fields and private Basic inputs have different policies. -/
theorem screened {k j : Nat} {req : CanonicalRequest.Accepted}
    {delivery : BrowserSubmission.Delivery (p.context j)} {pre post : List (Event p)}
    (h : First (events xs) k req pre j delivery post)
    (ok : SettlementPrivacy.accept policy ins (events xs) = true) :
    Screened policy ins xs j delivery := by
  have member : Event.send j (.browser delivery) ∈ events xs := by rw [h.split]; simp
  exact ⟨fun _ visible => SettlementPrivacy.publicData ok member visible,
    fun _ basic => SettlementPrivacy.privateKeys ok member basic⟩

def Evidence (c : Manager n) (d : Policy n) (logs : Sessions p)
    (policy : SettlementPrivacy.Policy) (ins : PrincipalAudit.Inputs p)
    (s : State n) (t : Book n) (view : Ledger.State n) (xs : List (Step p n))
    (before : List (Row n)) (row : Row n) (after : List (Row n)) :=
  ∃ l x r, ∃ (u v : State n), ∃ a req route actor action,
    WriterReceipt.Receipt d view xs before row after l x r [] [] u.ledger v.ledger v.ledger a req ∧
    Applied d c u x v a route actor action ∧
    At c (resume s t view) u (MultiSigner.ledger view l) ∧
    Preserved c t u ∧ Preserved c t v ∧
    SharedSafety.Secure xs l r v.ledger a.ticket.key req ∧
    FirstCustody.Evidence logs d xs l r a.ticket req ∧
    ∀ pre j delivery post, First (events xs) a.ticket.key req pre j delivery post →
      KeyCustody.Evidence p a.ticket.key req j delivery (logs pre j delivery) ∧
      Screened policy ins xs j delivery

theorem atRow (abi : AssetABI.Complete entries AssetSignatures.all)
    (initial : BridgeRestart.Ready c.registry c.locals (BridgeRestart.install t view))
    (scanOk : scan (BridgePosted.step d c) (resume s t view) (posted view xs) = some z)
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users view xs (WriterAudit.permits d) = true)
    (codec : ∀ k, p.fields k = BodyCodec.decode)
    (observed : Audited logs (events xs))
    (privacy : SettlementPrivacy.accept policy ins (events xs) = true)
    (split : journal view xs = before ++ row :: after) :
    Evidence c d logs policy ins s t view xs before row after := by
  obtain ⟨l,x,r,left,right,w,y,final,a,req,rc,secure,j,delivery,early,signed⟩ :=
    WriterKey.atRow directory accepted codec split
  have audit := (BridgeResume.verified initial scanOk).1
  obtain ⟨u,v,other,route,actor,action,prior,_,_,entry,exit,app,_⟩ :=
    audit.each l x r final rc.history rc.completed (by simp [rc.inside])
  have same := (PostedHistory.lookup_iff.mpr app.approved).symm.trans
    (PostedHistory.lookup_iff.mpr rc.approved)
  cases Option.some.inj same
  obtain ⟨_,_,_,_,issued⟩ := rc.approved
  have fields := WriterDisclosure.verified abi issued.valid rc.request (codec j) signed
  have custody := FirstCustody.attach observed rc early signed fields
  have pre := BridgeResume.preserved (BridgeResume.start initial) prior
  have post := BridgeResume.advance pre app
  obtain ⟨_,_,one,_⟩ := app.posted
  have size := congrArg List.length (rc.inside.symm.trans one)
  simp at size
  have lnil : left = [] := List.length_eq_zero_iff.mp (by omega)
  have rnil : right = [] := List.length_eq_zero_iff.mp (by omega)
  subst left right
  have openingEq := Option.some.inj rc.first
  have closingEq := Option.some.inj rc.last
  subst w final
  have entryLedger : u.ledger = MultiSigner.ledger view l := entry.ledger
  rw [← entryLedger,← exit.ledger] at rc
  rw [← exit.ledger] at secure
  refine ⟨l,x,r,u,v,_,req,route,actor,action,rc,app,entry,pre,post,secure,custody,?_⟩
  intro cut i actual tail first
  obtain ⟨_,_,_,_,_,_,_,_,_,_,kept,unique⟩ := custody
  obtain ⟨rfl,rfl,eq,_,_⟩ := unique _ _ _ _ first
  cases eq_of_heq eq
  exact ⟨kept,screened first privacy⟩

end SoraSwap.BridgeResumeCustody
