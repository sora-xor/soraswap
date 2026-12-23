/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceDirectory
import SoraSwap.AssetRuleIdentity

/-!
A successful prediction has a unique typed interpretation and a statically
admissible operation sequence even before comparing with any approvals.
This does not establish a signature, grant, host state or execution.
-/
namespace SoraSwap.SourceValidity
open AssetAccess (Entry Reach admit)
open AssetPath (Rule Site Runs kinds Allowed Certified)
open AssetIntent (Ticket Valid)
open AssetAlignment (align alignFrom Located)
open AssetSignatures (all)
open SourceBatch (Inputs predict path quote)
open AssetBinding (Function Complete)
open WriterBody (restore)

variable {n : Nat} {env : Inputs n} {k : Nat} {q : CanonicalRequest.Request}
  {ops : List (Ledger.Op n)} {t : Ticket} {r : Rule}

structure Parsed (env : Inputs n) (k : Nat) (q : CanonicalRequest.Request)
    (ops : List (Ledger.Op n)) (t : Ticket) (r : Rule) : Prop where
  restored : restore env.users k q = some t
  valid : Valid env.network env.users all t
  found : r ∈ env.model.table
  name : r.entry.name = t.signature.root
  runs : Runs r.entry.name r.body (env.model.word t)
  priced : quote env.model env.users env.resolve env.tick t = some ops
  aligned : align env.model.functions env.resolve t (env.model.word t) ops = true

theorem iff_parsed :
    predict env k q = some ops ↔ ∃ t r, Parsed env k q ops t r := by
  constructor
  · intro ok
    obtain ⟨t,read,rest⟩ := Option.bind_eq_some_iff.mp ok
    split at rest
    · rename_i checks
      obtain ⟨valid,found⟩ := Bool.and_eq_true_iff.mp checks
      obtain ⟨r,mem,hit⟩ := List.any_eq_true.mp found
      obtain ⟨name,runs⟩ := Bool.and_eq_true_iff.mp hit
      obtain ⟨out,price,flag⟩ := Option.bind_eq_some_iff.mp rest
      split at flag
      · rename_i aligned
        cases flag
        exact ⟨t,r,read,AssetIntent.check_iff.mp valid,mem,of_decide_eq_true name,
          (AssetPath.exact_sites ..).mp runs,price,aligned⟩
      contradiction
    contradiction
  rintro ⟨t,r,h⟩
  have pass : path env.model t = true := List.any_eq_true.mpr
    ⟨r,h.found,Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.name,(AssetPath.exact_sites ..).mpr h.runs⟩⟩
  simp [predict,h.restored,AssetIntent.check_iff.mpr h.valid,pass,h.priced,h.aligned]

theorem Parsed.locate (h : Parsed env k q ops t r)
    (cert : Complete env.model.table all env.model.functions)
    {first last : List (Ledger.Op n)} {o : Ledger.Op n} (seq : ops = first ++ o :: last) :
    Located env.model.table env.model.functions env.resolve env.model.word t first o last := by
  have start := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.aligned).1).1
  obtain ⟨l,s,u,cut,idx,finish,b,atSite,bound⟩ := AssetAlignment.aligned start seq
  have seen := h.runs.sites s (by rw [cut]; simp)
  obtain ⟨other,f,labels,atBinding,mem,name,params,stack,chain⟩ :=
    cert.site h.found seen h.valid.declared h.name.symm
  cases Option.some.inj (atBinding.symm.trans atSite)
  exact ⟨r,h.found,h.name,h.runs,l,s,u,b,f,labels,cut,idx,finish,atSite,mem,name,params,stack,chain,bound⟩

theorem Parsed.kinds (h : Parsed env k q ops t r)
    (cert : Complete env.model.table all env.model.functions) :
    (env.model.word t).map Site.kind = AssetPath.kinds ops := by
  suffices ∀ (ss : List Site) (items : List (Ledger.Op n)) (i : Nat),
      (∀ s ∈ ss, s ∈ r.body.sites [r.entry.name]) →
      alignFrom env.model.functions env.resolve t i ss items = true →
      ss.map Site.kind = AssetPath.kinds items from
    this _ _ 0 h.runs.sites (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h.aligned).1).1
  intro ss
  induction ss with
  | nil =>
    intro items i _ aligned
    cases items <;> first | rfl | contradiction
  | cons s ss ih =>
    intro items i sub aligned
    cases items with
    | nil => contradiction
    | cons o rest =>
      obtain ⟨b,f,labels,found,_,_,_,_,chain⟩ :=
        cert.site h.found (sub s List.mem_cons_self) h.valid.declared h.name.symm
      simp only [alignFrom,found,Option.any_some,Bool.and_eq_true] at aligned
      have eq := chain.write.1.symm.trans (AssetOperands.checked aligned.1.1.1).kind
      have tail := ih rest (i+1) (fun _ hit => sub _ (List.mem_cons_of_mem _ hit)) aligned.2
      simp only [AssetPath.kinds,List.map_cons,eq] at tail ⊢
      rw [tail]

structure Result (env : Inputs n) (k : Nat) (q : CanonicalRequest.Request)
    (ops : List (Ledger.Op n)) (t : Ticket) (r : Rule) : Prop where
  parsed : Parsed env k q ops t r
  identity : t.key = k ∧ t.request = q
  unique : ∀ u, Valid env.network env.users all u → u.key = k → u.request = q → u = t
  payload : AssetPayload.encode t.args = t.fields "payload" ∧ (t.args.map Prod.fst).Nodup
  publicEntry : r.entry ∈ env.model.entries
  onlyRule : ∀ u ∈ env.model.table, u.entry.name = t.signature.root → u = r
  order : (env.model.word t).map Site.kind = kinds ops
  allowed : Allowed r.entry (kinds ops)
  admits : ∀ o ∈ ops, admit r.entry (AssetTrace.kind o.action) = true
  locations : ∀ left o right, ops = left ++ o :: right →
    Located env.model.table env.model.functions env.resolve env.model.word t left o right

def Checked (entries : List Entry) (table : List Rule) (fs : List Function) :=
  ∀ {n : Nat} (env : Inputs n), env.model.entries = entries → env.model.table = table →
    env.model.functions = fs → ∀ k q ops, predict env k q = some ops → ∃ t r, Result env k q ops t r

theorem verified {entries : List Entry} {table : List Rule} {fs : List Function}
    (abi : AssetABI.Complete entries all) (bindings : Complete table all fs)
    (routes : Certified entries table) (unique : AssetRuleIdentity.Unique table)
    (access : ∀ e ∈ entries, ∀ op, Reach e.plan op → admit e op = true) :
    Checked entries table fs := by
  intro n env entriesEq tableEq fsEq k q ops ok
  subst entries table fs
  obtain ⟨t,r,h⟩ := iff_parsed.mp ok
  obtain ⟨key,req,_⟩ := SourceDirectory.recovered h.restored
  have payload := h.valid.payload abi
  have mem : r.entry ∈ env.model.entries := by
    rw [← routes.inventory]; exact List.mem_map_of_mem h.found
  have order := h.kinds bindings
  have allowed := r.allowed (List.all_eq_true.mp routes.checks _ h.found) h.runs
  rw [order] at allowed
  refine ⟨t,r,h,⟨key,req⟩,?_,⟨payload.1,payload.2.2.1⟩,mem,?_,order,allowed,?_,
    fun _ _ _ => h.locate bindings⟩
  · intro u valid key' req'
    exact valid.unique abi h.valid (key'.trans key.symm) (req'.trans req.symm)
  · intro u seen same
    exact AssetABI.unique (key := AssetRuleIdentity.name) unique seen h.found (same.trans h.name.symm)
  intro o hit
  exact access _ mem _ (allowed.mapped _ (List.mem_map_of_mem (f := fun op => AssetTrace.kind op.action) hit))

end SoraSwap.SourceValidity
