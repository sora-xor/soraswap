/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ApprovalMeaning
import SoraSwap.OperandEvidence
import SoraSwap.AssetAlignment

/-!
A line, a source site and an executed operation share the same ordinal.
The site word is checked against the chosen route. Repeated occurrences
of an identical instruction still have separate list positions.
-/
namespace SoraSwap.ApprovalSites
open AssetInstruction (Instruction Resolution Describes issue Decoded)
open AssetPermit (Approval Issued)
open AssetIntent (Ticket)
open AssetValues (Values)
open AssetBinding (Binding)
open AssetPath (Site Rule)
open AssetOperands (fields Link)
open ApprovalMeaning (Interpreted)
open MultiSigner (Directory)
open CanonicalRequest (Bytes Request)

variable {n : Nat} {ρ : Resolution n} {actor : String}
  {fs : List AssetBinding.Function} {word : Ticket → List Site} {a : Approval n}
  {vs : Values} {i : Nat} {line : Instruction n} {site : Site} {b : Binding}
  {op : Ledger.Op n} {table : List Rule} {ops first last : List (Ledger.Op n)}
  {network : Bytes} {users : Directory} {sigs : List AssetABI.Signature}
  {entries : List AssetAccess.Entry} {k : Nat} {req : Request} {book : List (Approval n)}

structure Line (fs : List AssetBinding.Function) (word : Ticket → List Site)
    (ρ : Resolution n) (actor : String) (a : Approval n) (vs : Values) (i : Nat)
    (line : Instruction n) (site : Site) (b : Binding) (op : Ledger.Op n) : Prop where
  instruction : a.lines[i]? = some line
  position : (word a.ticket)[i]? = some site
  binding : AssetBinding.bind fs site = some b
  chain : ∃ f ∈ fs, ∃ labels, f.name = a.ticket.signature.root ∧ f.params = a.ticket.signature.keys ∧
    site.stack.reverse = a.ticket.signature.root :: labels ∧
    AssetBinding.Chain fs site.ordinal site.kind f labels b.calls b.write
  description : Describes ρ actor a.input line op
  compiled : issue ρ actor vs line = some op
  source : OperandEvidence.Provenance ρ a.ticket vs b op
  principals : AssetPrincipal.Bound ρ a.ticket b i op
  amount : AmountBinding.Bound ρ a.ticket b i op

theorem Line.root (atLine : Line fs word ρ actor a vs i line site b op) :
    b.root = a.ticket.signature.root := by
  obtain ⟨_,_,_,_,_,stack,_⟩ := atLine.chain
  exact AssetBinding.root_name stack atLine.binding

theorem Line.unique {other : Instruction n} {s : Site} {c : Binding} {q : Ledger.Op n}
    {ys : Values} (left : Line fs word ρ actor a vs i line site b op)
    (right : Line fs word ρ actor a ys i other s c q) :
    vs = ys ∧ line = other ∧ site = s ∧ b = c ∧ op = q := by
  have same := Option.some.inj (left.source.decoded.symm.trans right.source.decoded)
  have text := Option.some.inj (left.instruction.symm.trans right.instruction)
  have place := Option.some.inj (left.position.symm.trans right.position)
  subst ys other s
  exact ⟨rfl,rfl,rfl,Option.some.inj (left.binding.symm.trans right.binding),
    Option.some.inj (left.compiled.symm.trans right.compiled)⟩

theorem Line.agree {j : Nat} {other : Instruction n} {s : Site} {c : Binding} {q : Ledger.Op n}
    {slot target key : String} {v w : AssetOperands.Operand n}
    (left : Line fs word ρ actor a vs i line site b op)
    (right : Line fs word ρ actor a vs j other s c q)
    (one : (slot,v) ∈ fields op) (path : Link a.ticket.signature b slot key)
    (two : (target,w) ∈ fields q) (path' : Link a.ticket.signature c target key) : v = w :=
  OperandEvidence.agree left.source right.source one path two path'

/-- Any bound authority slot in the selected line denotes the same
    account as the request, even for a fixed instruction operand. -/
theorem Line.authority {slot : String}
    (atLine : Line fs word ρ actor a vs i line site b op)
    (selected : a.ticket.fields "authority" = some actor)
    (decl : (slot,.account) ∈ AssetOperands.slots b.write.kind)
    (root : AssetOperands.FromAuthority b slot) :
    ∃ index, (slot,.account index) ∈ fields op ∧ ρ.account actor = some index ∧
      AssetInstruction.Account.get ρ actor vs .authority = some index := by
  obtain ⟨index,mem,hit⟩ := atLine.source.matched.slot selected decl root
  exact ⟨index,mem,hit,hit⟩

theorem Line.sameAuthority {j : Nat} {other : Instruction n} {s : Site} {c : Binding} {q : Ledger.Op n}
    {slot target : String} {x y : Fin n}
    (left : Line fs word ρ actor a vs i line site b op)
    (right : Line fs word ρ actor a vs j other s c q)
    (selected : a.ticket.fields "authority" = some actor)
    (one : (slot,.account x) ∈ fields op) (path : AssetOperands.FromAuthority b slot)
    (two : (target,.account y) ∈ fields q) (path' : AssetOperands.FromAuthority c target) :
    x = y := by
  have first := left.source.matched.resolved selected one path
  have last := right.source.matched.resolved selected two path'
  exact Option.some.inj (first.symm.trans last)

theorem index {α : Type} {xs l r : List α} {x : α}
    (split : xs = l ++ x :: r) (pos : l.length = i) : xs[i]? = some x := by
  subst i
  rw [split,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  rfl

structure Checked (table : List Rule) (fs : List AssetBinding.Function) (word : Ticket → List Site)
    (network : Bytes) (users : Directory) (sigs : List AssetABI.Signature)
    (ρ : Resolution n) (book : List (Approval n)) (k : Nat) (req : Request)
    (a : Approval n) (vs : Values) (ops : List (Ledger.Op n)) : Prop where
  issued : Issued network users sigs ρ book k req ops a
  meaning : Interpreted network users sigs ρ k req a vs ops
  path : ∃ r ∈ table, r.entry.name = a.ticket.signature.root ∧
    AssetPath.Runs r.entry.name r.body (word a.ticket)
  length : (word a.ticket).length = ops.length
  conserved : a.ticket.signature.root = AmountConsistency.root →
    AmountConsistency.Conserved fs ρ a.ticket (word a.ticket) ops
  cycles : a.ticket.signature.root = AmountRoute.root →
    AmountRoute.Cycles (AmountRoute.labels fs (word a.ticket)) ops
  sites : ∀ first op last, ops = first ++ op :: last →
    ∃ line site b, Line fs word ρ (users k).account a vs first.length line site b op

theorem checked (abi : AssetABI.Complete entries sigs)
    (cert : AssetBinding.Complete table sigs fs)
    (pass : book.all (AssetAlignment.review network users sigs ρ table fs word) = true)
    (ok : Issued network users sigs ρ book k req ops a) :
    ∃ vs, Checked table fs word network users sigs ρ book k req a vs ops := by
  obtain ⟨vs,meaning⟩ := ((ApprovalMeaning.issued abi).mp ok).2
  obtain ⟨path,aligned⟩ := AssetAlignment.checked pass ok
  have unique := (abi.safe _ ok.valid.declared).1
  obtain ⟨prior,consistent⟩ := Bool.and_eq_true_iff.mp aligned
  obtain ⟨paired,routed⟩ := Bool.and_eq_true_iff.mp prior
  refine ⟨vs,ok,meaning,path,AssetAlignment.sizes paired,
    fun root => AmountConsistency.conserved root consistent,?_,?_⟩
  · intro root
    exact AmountRoute.cycles (by simpa only [AmountRoute.accepts,root,ite_true] using routed)
  intro first op last seq
  obtain ⟨pre,line,post,cut,position,_,description⟩ := ok.locate seq
  obtain ⟨_,_,_,_,l,s,r,b,f,labels,split,atSite,_,bind,mem,name,params,stack,chain,matched,principals,amount⟩ :=
    AssetAlignment.locate cert pass ok seq
  exact ⟨line,s,b,index cut position,index split atSite,bind,⟨f,mem,labels,name,params,stack,chain⟩,
    description,(InstructionMeaning.exact meaning.decoded unique).mpr description,
    OperandEvidence.sourced meaning.decoded unique matched,principals,amount⟩

theorem Checked.fixed (abi : AssetABI.Complete entries sigs)
    (left : Checked table fs word network users sigs ρ book k req a vs ops)
    {u : Approval n} {ys : Values} {more : List (Ledger.Op n)}
    (right : Checked table fs word network users sigs ρ book k req u ys more) :
    a = u ∧ vs = ys ∧ ops = more := by
  obtain ⟨mem,key,request⟩ := right.issued.record
  obtain rfl := left.issued.unique mem key request
  exact ⟨rfl,ApprovalMeaning.unique abi left.meaning right.meaning⟩

end SoraSwap.ApprovalSites
