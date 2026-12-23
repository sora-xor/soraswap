/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyCustody

/-!
Attach each approved operation to the file and subprocess evidence
of its earliest browser release, indexed by the exact event prefix.
Repeated deliveries of the same request may have different OS traces.
-/
namespace SoraSwap.WriterCustody
open MultiSigner (Step Row events journal)
open SignerTimeline (Population)
open AssetIntent (Ticket)
open AssetPath (Rule Site)
open WriterAmounts (Model Explained)
open WriterAudit (permits)
open AssetSignatures (all)
open PostedHistory (Policy)

abbrev Sessions (p : Population) :=
  List (SignerTimeline.Event p) → (j : Nat) → BrowserSubmission.Delivery (p.context j) → KeyCustody.Session

def Audited {p : Population} (logs : Sessions p) (es : List (SignerTimeline.Event p)) :=
  ∀ pre j delivery post, es = pre ++ .send j (.browser delivery) :: post →
    KeyCustody.Observed (p := p) (j := j) delivery (logs pre j delivery)

def Evidence {n : Nat} {p : Population} (logs : Sessions p) (d : Policy n) (m : Model n)
    (s : Ledger.State n) (xs : List (Step p n)) (before : List (Row n)) (row : Row n)
    (after : List (Row n)) : Prop :=
  ∃ l x r left right u v t a req vs line site b j delivery,
    WriterReceipt.Receipt d s xs before row after l x r left right u v t a req ∧
    ApprovalSites.Checked m.table m.functions m.word d.network d.users all d.resolve
      d.approvals a.ticket.key req.val a vs x.inv.ops ∧
    ApprovalSites.Line m.functions m.word d.resolve (d.users a.ticket.key).account a vs
      left.length line site b row.op ∧
    b.root = row.entry.name ∧ Explained d m a req b x.inv.ops left.length row.op ∧
    SharedSafety.Secure xs l r t a.ticket.key req ∧
    SharedSafety.Earliest l a.ticket.key req j delivery ∧
    WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
    WriterDisclosure.Fields p a.ticket j delivery ∧
    ∃ pre post, events l = pre ++ .send j (.browser delivery) :: post ∧
      KeyCustody.Evidence p a.ticket.key req j delivery (logs pre j delivery)

def Checked (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (d : Policy n) (word : Ticket → List Site)
    (pool : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (s : Ledger.State n) (xs : List (Step p n)) (logs : Sessions p),
    Audited logs (events xs) →
    d.approvals.all (AssetAlignment.review d.network d.users all d.resolve table fs word) = true →
    d.approvals.all (SwapIntent.review d.network d.users all d.resolve pool) = true →
    d.approvals.all (N3xIntent.review d.network d.users all d.resolve hub) = true →
    SharedSafety.Coherent (events xs) →
    SharedSafety.accept d.users s xs (permits d) = true →
    (∀ k, p.fields k = BodyCodec.decode) →
    ∀ before row after, journal s xs = before ++ row :: after →
      Evidence logs d ⟨entries,table,fs,word,pool,hub⟩ s xs before row after

theorem attach {n : Nat} {p : Population} {logs : Sessions p}
    {d : Policy n} {m : Model n} {s : Ledger.State n} {xs : List (Step p n)}
    {before after : List (Row n)} {row : Row n}
    (ready : Audited logs (events xs)) (h : WriterCertified.Evidence d m s xs before row after) :
    Evidence logs d m s xs before row after := by
  obtain ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,j,delivery,receipt,rep,source,root,amount,
    secure,early,signed,exposed⟩ := h
  obtain ⟨pre,post,whereAt,_⟩ := early.2
  have seen := ready pre j delivery (post ++ events r) (by
    rw [receipt.history,events,List.filterMap_append]
    change events l ++ events r = _
    rw [whereAt,List.append_assoc,List.cons_append])
  exact ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,j,delivery,receipt,rep,source,root,amount,
    secure,early,signed,exposed,pre,post,whereAt,KeyCustody.signedBy signed seen⟩

theorem verified {entries : List AssetAccess.Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (proof : WriterCertified.Checked entries table fs) : Checked entries table fs := by
  intro n p d word pool hub s xs logs ready aligned swaps hubs directory ok codec before row after split
  exact attach ready (proof d word pool hub s xs aligned swaps hubs directory ok codec before row after split)

end SoraSwap.WriterCustody
