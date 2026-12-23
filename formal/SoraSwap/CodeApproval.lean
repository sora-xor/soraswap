/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReadback
import SoraSwap.CodeOrigins

/-!
An issued approval with a checked path determines one source expression
list at each ledger position. Locate that same write in the compiled
inventory and connect its interpreted host arguments to the checked
account, asset and quantity readers.
-/
namespace SoraSwap.CodeApproval
open AssetBinding (Binding Chain Write Call Function schema)
open AssetBindings (all)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetOperands (Operand fields writer)
open AssetPath (Rule Site)
open CodeCatalog (Card)
open CodePolicy (Loaded)
open CodeReadback (Aligned Separate read)
open CodeTargets (Hash Directory)
open CodeDelivery (expected Preserves Reads Opening Sale observe)

variable {n i : Nat} {f : Function} {calls : List Call} {w : Write} {labels : List String}
  {op : AssetAccess.Op} {s : Site} {b : Binding} {t : Ticket} {ρ : Resolution n}
  {files : List Loaded} {bundle : List AssetAccess.Entry} {hash : Hash} {dir : Directory}
  {o : Ledger.Op n} {x : Loaded} {c : Card} {α β : Type}

theorem terminal (chain : Chain all i op f labels calls w) (mem : f ∈ all) :
    ∃ g ∈ all, g.name = writer f.name calls ∧ g.writes[i]? = some w ∧ w.kind = op ∧
      AssetBinding.fits (schema op) w.args = true := by
  induction chain with
  | direct found kind args => exact ⟨_,mem,rfl,found,kind,args⟩
  | step _ inside name _ _ ih =>
    obtain ⟨g,listed,final,rest⟩ := ih inside
    rw [name] at final
    exact ⟨g,listed,final,rest⟩

structure Selected (x : Loaded) (c : Card) (t : Ticket) (s : Site) (b : Binding)
    (ρ : Resolution n) (i : Nat) (o : Ledger.Op n) : Prop where
  site : CodeOrigins.Bound x c
  matched : Aligned ρ t b i o
  function : c.name = writer t.signature.root b.calls
  ordinal : c.ordinal = s.ordinal
  write : c.write = b.write
  operation : c.op = s.kind
  ledger : c.op = AssetTrace.kind o.action
  args : b.write.args.map Prod.fst = schema (AssetTrace.kind o.action)

def Traced (files : List Loaded) (ρ : Resolution n) (t : Ticket) (ss : List Site)
    (first : List (Ledger.Op n)) (o : Ledger.Op n) (last : List (Ledger.Op n)) :=
  ∃ before s after b, ss = before ++ s :: after ∧ before.length = first.length ∧
    after.length = last.length ∧ AssetBinding.bind all s = some b ∧
    ∃ x ∈ files, ∃ c, Selected x c t s b ρ first.length o

variable {network : CanonicalRequest.Bytes} {users : MultiSigner.Directory}
  {sigs : List AssetABI.Signature} {table : List Rule} {word : Ticket → List Site}
  {book : List (AssetPermit.Approval n)} {a : AssetPermit.Approval n}
  {k : Nat} {req : CanonicalRequest.Request} {first ops last : List (Ledger.Op n)}

theorem locate (checked : CodeOrigins.Result files bundle hash dir)
    (cert : AssetBinding.Complete table sigs all)
    (pass : book.all (AssetAlignment.review network users sigs ρ table all word) = true)
    (issued : AssetPermit.Issued network users sigs ρ book k req ops a)
    (seq : ops = first ++ o :: last) : Traced files ρ a.ticket (word a.ticket) first o last := by
  obtain ⟨_,_,_,_,l,site,u,bind,entry,_,cut,left,right,hit,mem,name,_,_,chain,matchOp,who,q⟩ :=
    AssetAlignment.locate cert pass issued seq
  obtain ⟨g,inside,target,atIndex,kind,fit⟩ := terminal chain mem
  obtain ⟨image,loaded,card,bound,writerEq,pos,document⟩ := checked.source _ inside _ _ atIndex
  have declared : card.op = bind.write.kind := congrArg Write.kind document
  have args := of_decide_eq_true (Bool.and_eq_true_iff.mp fit).1
  rw [name] at target
  rw [← kind,matchOp.kind] at args
  exact ⟨l,site,u,bind,cut,left,right,hit,image,loaded,card,bound,⟨matchOp,who,q⟩,
    writerEq.trans target,pos,document,declared.trans kind,declared.trans matchOp.kind,args⟩

theorem unique {y : Loaded} {d : Card}
    (left : Selected x c t s b ρ i o) (right : Selected y d t s b ρ i o) : c = d :=
  CodeOrigins.ordinal (CodeEntry.member.mp left.site.member).1
    (CodeEntry.member.mp right.site.member).1 (left.function.trans right.function.symm)
    (left.ordinal.trans right.ordinal.symm)

theorem zipped (names terms : List String) (extra : List β)
    (source : String → β) (size : names.length = terms.length) :
    names.zip (terms.map source ++ extra) =
      (names.zip terms).map (fun p => (p.1, source p.2)) := by
  induction names generalizing terms with
  | nil => simp
  | cons hd tail ih =>
    cases terms with
    | nil => simp at size
    | cons expr rest =>
      simp only [List.length_cons,Nat.succ.injEq] at size
      simp [ih rest size]

theorem member {slot : String} {v : Operand n} (mem : (slot,v) ∈ fields o) :
    slot ∈ schema (AssetTrace.kind o.action) := by
  rcases o with ⟨_,action⟩
  cases action <;> simp [fields,schema,AssetTrace.kind] at mem ⊢ <;> grind

theorem argument {slot : String} {v : Operand n}
    (ok : Selected x c t s b ρ i o) (mem : (slot,v) ∈ fields o)
    (zero : β) (source : String → β) :
    ∃ expr, (slot,expr) ∈ b.write.args ∧
      (slot,source expr) ∈ (schema (AssetTrace.kind o.action)).zip (expected c zero source) := by
  have named := member mem
  rw [← ok.args] at named
  obtain ⟨⟨_,expr⟩,seen,rfl⟩ := List.mem_map.mp named
  refine ⟨expr,seen,?_⟩
  have len := List.all_eq_true.mp CodeCatalog.sizes.2.2 c
    (CodeEntry.member.mp ok.site.member).1
  rw [← ok.ledger,expected,zipped _ _ _ _ (eq_of_beq len).symm]
  rw [← ok.write] at seen
  exact List.mem_map.mpr ⟨_,seen,rfl⟩

def Consistent (ρ : Resolution n) (t : Ticket) (b : Binding) (i : Nat) (asset : Ledger.Asset)
    (source : String → β) (decode : β → Option (Operand n)) :=
  ∀ pair ∈ b.write.args, ∀ v, read ρ t b i asset pair.1 = some v →
    decode (source pair.2) = some v

def Fields (t : Ticket) (b : Binding) (o : Ledger.Op n) (frame : List β)
    (source : String → β) (decode : β → Option (Operand n)) :=
  ∀ slot v, (slot,v) ∈ fields o →
    ∃ expr, (slot,expr) ∈ b.write.args ∧
      (slot,source expr) ∈ (schema (AssetTrace.kind o.action)).zip frame ∧
      (decode (source expr) = some v ∨
        (Separate t b slot ∧ v = .quantity (LedgerScale.amount o.action)))

theorem delivered (ok : Selected x c t s b ρ i o)
    {machine : CodeSelection.Algebra α} {host : CodePublish.Primitives α}
    {view : α → β} {source : String → β} {decode : β → Option (Operand n)}
    (env : Reads x.file machine view source) (prior : Opening c machine view source)
    (sale : Sale c host view source) (keep : Preserves c machine host view)
    (interpret : Consistent ρ t b i o.asset source decode) :
    ∃ frame, observe x.file c machine host view = some frame ∧
      Fields t b o frame source decode := by
  refine ⟨_,CodeDelivery.delivered ok.site.delivery env prior sale keep,?_⟩
  intro slot v mem
  obtain ⟨expr,seen,passed⟩ := argument ok mem (view machine.zero) source
  refine ⟨expr,seen,passed,?_⟩
  rcases CodeReadback.resolved ok.matched mem with found | other
  · exact .inl (interpret _ seen _ found)
  · exact .inr other

end SoraSwap.CodeApproval
