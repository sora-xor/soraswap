/- SPDX-License-Identifier: Apache-2.0 -/
import NativeIntent
import SoraSwap.AssetBinding
import SoraSwap.AssetDisclosure

/-!
Recover one candidate source binding for each linked physical occurrence.
The same credential, request and delivery give the complete classified
argument tree. The source bindings identify syntax. Runtime values need separate proofs.
-/
namespace SoraSwap.NativeBinding
open Iroha (AccountId LedgerEvent)
open NativeScale (Layout)
open NativePhysicalTrace (relevant)
open NativeOwnerRules (Encoding)
open MultiSigner (Directory Step invocations)
open SignerTimeline (Population)
open AssetAccess (Entry)
open AssetPath (Rule)
open AssetInstruction (Resolution Describes)
open AssetPermit (Approval Issued)
open AssetSignatures (all)
open CanonicalRequest (Bytes)

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (book : List (Approval n)) (s : Ledger.State n) (xs : List (Step p n))
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool)
    (m : Layout n) (pre : List LedgerEvent) (e : LedgerEvent) (post : List LedgerEvent),
    NativeIntent.Linked entries table all network users ρ book s xs chain enc protect m pre e post →
    ∃ a x b first o last final k req, ∃ (approval : Approval n), ∃ (left : List (AssetInstruction.Instruction n)) (line : AssetInstruction.Instruction n)
      (right : List (AssetInstruction.Instruction n)),
      ∃ (d : BrowserSubmission.Delivery (p.context k)) (sig : String),
      xs = a ++ .invoke x :: b ∧ x.inv.ops = first ++ o :: last ∧
      Ledger.run x.inv.auth (MultiSigner.ledger s a) x.inv.ops = some final ∧
      AssetBinding.Located table fs approval.ticket.signature x.inv first o last ∧
      m.event o = e ∧
      pre.filter relevant = NativeScale.events m (AssetHistory.journal s (invocations a)) ++
        first.map m.event ∧
      post.filter relevant = last.map m.event ++
        NativeScale.events m (AssetHistory.journal final (invocations b)) ∧
      x.tag = some (k,req) ∧ Issued network users all ρ book k req.val x.inv.ops approval ∧
      approval.lines = left ++ line :: right ∧ left.length = first.length ∧
      right.length = last.length ∧ Describes ρ (users k).account approval.input line o ∧
      .send k (.browser d) ∈ MultiSigner.events a ∧ req.val = d.sent.req ∧
      BrowserSubmission.Bound d sig ∧
      (∀ i, ¬ SignerTimeline.Before (MultiSigner.events xs) i (.key k)) ∧
      ∀ depth, 2 ≤ depth →
        AssetDisclosure.Checked String.toLower depth approval.ticket ∧
        NestedDisclosure.onWire String.toLower depth d.wire =
          NestedDisclosure.entries (AssetDisclosure.classified approval.ticket.args) ∧
        Privacy.SafeRequest (NestedDisclosure.onWire String.toLower depth d.wire)

theorem verified {entries : List Entry} {table : List Rule} {fs : List AssetBinding.Function}
    (abi : AssetABI.Complete entries all) (cert : AssetBinding.Complete table all fs) :
    Checked entries table fs := by
  intro n p network users ρ book s xs chain enc protect m pre e post h
  obtain ⟨a,x,b,first,o,last,final,k,req,approval,left,line,right,d,sig,split,seq,ran,_,site,_,
    here,before,after,tag,_,issued,_,root,lines,start,finish,meaning,sent,request,bound,
    _,_,_,_,_,hidden,_⟩ := h
  refine ⟨a,x,b,first,o,last,final,k,req,approval,left,line,right,d,sig,split,seq,ran,
    cert.locate issued.valid.declared root site,here,before,after,tag,issued,lines,start,finish,
    meaning,sent,request,bound,hidden,?_⟩
  intro depth enough
  have result := AssetDisclosure.checked abi issued.valid AssetDisclosure.ascii_lower depth enough
  have tree := result.exactTree
  have safe := result.clean
  rw [AssetIntent.Ticket.fields,issued.record.2.2,request] at tree safe
  exact ⟨result,tree,safe⟩

end SoraSwap.NativeBinding
