/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.WriterAmounts
import SoraSwap.WriterDisclosure

/-! The source explanation, signing evidence and accounting must all
    refer to a single occurrence, including its exact request and state. -/
namespace SoraSwap.WriterCertified
open MultiSigner (Step Row events journal)
open SignerTimeline (Population)
open AssetIntent (Ticket)
open AssetPath (Rule Site)
open WriterAmounts (Model Explained)
open WriterAudit (permits)
open AssetSignatures (all)
open PostedHistory (Policy)

def Evidence {n : Nat} {p : Population} (d : Policy n) (m : Model n)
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
    WriterDisclosure.Fields p a.ticket j delivery

def Checked (entries : List AssetAccess.Entry) (table : List Rule) (fs : List AssetBinding.Function) :=
  ∀ {n : Nat} {p : Population} (d : Policy n) (word : Ticket → List Site)
    (pool : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (s : Ledger.State n) (xs : List (Step p n)),
    d.approvals.all (AssetAlignment.review d.network d.users all d.resolve table fs word) = true →
    d.approvals.all (SwapIntent.review d.network d.users all d.resolve pool) = true →
    d.approvals.all (N3xIntent.review d.network d.users all d.resolve hub) = true →
    SharedSafety.Coherent (events xs) →
    SharedSafety.accept d.users s xs (permits d) = true →
    (∀ k, p.fields k = BodyCodec.decode) →
    ∀ before row after, journal s xs = before ++ row :: after →
      Evidence d ⟨entries,table,fs,word,pool,hub⟩ s xs before row after

theorem verified {entries : List AssetAccess.Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (abi : AssetABI.Complete entries all)
    (proof : WriterAmounts.Checked entries table fs) : Checked entries table fs := by
  intro n p d word pool hub s xs aligned swaps hubs directory ok codec before row after split
  obtain ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,receipt,rep,source,root,amount⟩ :=
    proof d word pool hub s xs aligned swaps hubs (Bool.and_eq_true_iff.mp ok).2 codec before row after split
  obtain ⟨secure,j,delivery,early,signed⟩ := WriterKey.secure directory ok codec receipt
  obtain ⟨_,_,_,_,issued⟩ := receipt.approved
  have exposed := WriterDisclosure.verified abi issued.valid receipt.request (codec j) signed
  exact ⟨l,x,r,left,right,u,v,t,a,req,vs,line,site,b,j,delivery,receipt,rep,source,root,amount,
    secure,early,signed,exposed⟩

end SoraSwap.WriterCertified
