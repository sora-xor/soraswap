/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPathAudit
import SoraSwap.AssetABI

/-!
The stack of a write site records the target and the zero-based ordinal
among writer calls in each caller. Resolve those edges from the public
root to the direct write. Preserve the compiler input expressions, even
when different arguments eventually produce the same operation.
-/
namespace SoraSwap.AssetBinding
open AssetPath (Rule Site)
open AssetAccess (Op)
open AssetABI (Signature)

abbrev Arguments := List (String × String)

structure Write where
  kind : Op
  args : Arguments
  deriving DecidableEq

structure Call where
  target : String
  args : Arguments
  deriving DecidableEq

structure Function where
  name : String
  params : List String
  writes : List Write
  calls : List Call
  deriving DecidableEq

def schema : Op → List String
  | .transfer => ["source","destination","asset_definition","amount"]
  | .mint | .burn => ["account","asset_definition","amount"]
  | .register => ["asset_definition","name","spec","mintable","owning_domain"]

def fits (params : List String) (args : Arguments) : Bool :=
  decide (args.map Prod.fst = params) && args.all fun a => decide (a.2 ≠ "")

def Call.label (c : Call) (i : Nat) := c.target ++ "#" ++ toString i

def get (fs : List Function) (name : String) :=
  fs.find? fun f => decide (f.name = name)

def edge (f : Function) (label : String) :=
  f.calls.zipIdx.find? fun (c,i) => decide (c.label i = label)

structure Binding where
  calls : List Call
  write : Write
  root : String
  deriving DecidableEq

def follow (fs : List Function) (ordinal : Nat) (kind : Op) (f : Function) :
    List String → Option Binding
  | [] => do
    let w ← f.writes[ordinal]?
    if w.kind = kind ∧ fits (schema kind) w.args then return ⟨[],w,f.name⟩ else none
  | label :: rest => do
    let (c,_) ← edge f label
    let g ← get fs c.target
    if fits g.params c.args then
      let b ← follow fs ordinal kind g rest
      return ⟨c :: b.calls,b.write,f.name⟩
    else none

def bind (fs : List Function) (s : Site) : Option Binding :=
  match s.stack.reverse with
  | [] => none
  | root :: labels => do
    let f ← get fs root
    follow fs s.ordinal s.kind f labels

def covered (fs : List Function) (r : Rule) : Bool :=
  let sites := r.body.sites [r.entry.name]
  decide sites.Nodup && sites.all fun s => (bind fs s).isSome

def inventory (table : List Rule) (sigs : List Signature) (fs : List Function) : Bool :=
  decide (fs.map Function.name).Nodup &&
  fs.all (fun f => decide f.params.Nodup) &&
  sigs.all (fun s => ((get fs s.root).map Function.params == some s.keys)) &&
  table.all (covered fs)

variable {fs : List Function} {f : Function} {s : Site} {b : Binding}
  {cs : List Call} {ls : List String} {w : Write} {i : Nat} {op : Op}
  {table : List Rule} {sigs : List Signature}

theorem root_name {root : String} (stack : s.stack.reverse = root :: ls)
    (hit : bind fs s = some b) : b.root = root := by
  rw [bind,stack] at hit
  obtain ⟨start,found,ran⟩ := Option.bind_eq_some_iff.mp hit
  have seen := List.find?_some found
  have name : start.name = root := of_decide_eq_true seen
  cases ls with
  | nil =>
    rw [follow] at ran
    obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp ran
    split at ret
    · cases ret; exact name
    · contradiction
  | cons label ls =>
    rw [follow] at ran
    obtain ⟨⟨_,_⟩,_,next⟩ := Option.bind_eq_some_iff.mp ran
    obtain ⟨_,_,rest⟩ := Option.bind_eq_some_iff.mp next
    split at rest
    · obtain ⟨_,_,ret⟩ := Option.bind_eq_some_iff.mp rest
      cases ret
      exact name
    · contradiction

/-- Every step uses a particular call in its caller's source, with
    all formal arguments of the named callee in their declaration order. -/
inductive Chain (fs : List Function) (i : Nat) (op : Op) :
    Function → List String → List Call → Write → Prop where
  | direct {f : Function} {w : Write} : f.writes[i]? = some w → w.kind = op → fits (schema op) w.args →
      Chain fs i op f [] [] w
  | step {f g : Function} {c : Call} {j : Nat} {ls : List String} {cs : List Call} {w : Write} : f.calls[j]? = some c → g ∈ fs → g.name = c.target →
      fits g.params c.args → Chain fs i op g ls cs w →
      Chain fs i op f (c.label j :: ls) (c :: cs) w

theorem chain (h : follow fs i op f ls = some b) :
    Chain fs i op f ls b.calls b.write := by
  induction ls generalizing f b with
  | nil =>
    rw [follow] at h
    obtain ⟨v,atIndex,rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest
    · rename_i ok
      cases rest
      exact .direct atIndex ok.1 ok.2
    · contradiction
  | cons label ls ih =>
    rw [follow] at h
    obtain ⟨⟨c,j⟩,origin,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g,found,rest⟩ := Option.bind_eq_some_iff.mp rest
    split at rest
    · rename_i ok
      obtain ⟨u,next,eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      have name : c.label j = label := by
        have yes := List.find?_some origin
        exact of_decide_eq_true yes
      have pos : f.calls[j]? = some c := by
        obtain ⟨_,lt,read⟩ := List.mem_zipIdx (List.mem_of_find?_eq_some origin)
        exact List.getElem?_eq_some_iff.mpr ⟨by omega,read.symm⟩
      rw [← name]
      exact .step pos (List.mem_of_find?_eq_some found)
        (by have yes := List.find?_some found; exact of_decide_eq_true yes) ok (ih next)
    · contradiction

structure Complete (table : List Rule) (sigs : List Signature) (fs : List Function) : Prop where
  names : (fs.map Function.name).Nodup
  unique : ∀ f ∈ fs, f.params.Nodup
  signatures : ∀ sig ∈ sigs, ∃ f ∈ fs, f.name = sig.root ∧ f.params = sig.keys
  sites : ∀ r ∈ table, (r.body.sites [r.entry.name]).Nodup ∧
    ∀ site ∈ r.body.sites [r.entry.name], ∃ b, bind fs site = some b

theorem checked (ok : inventory table sigs fs = true) : Complete table sigs fs := by
  simp only [inventory,covered,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,
    beq_iff_eq,Option.isSome_iff_exists] at ok
  obtain ⟨⟨⟨names,unique⟩,sigs⟩,sites⟩ := ok
  refine ⟨names,unique,?_,sites⟩
  intro sig mem
  obtain ⟨f,found,keys⟩ := Option.map_eq_some_iff.mp (sigs sig mem)
  exact ⟨f,List.mem_of_find?_eq_some found,by have yes := List.find?_some found; exact of_decide_eq_true yes,keys⟩


theorem suffix {body : AssetPath.Code} {stack : List String} (mem : s ∈ body.sites stack) :
    ∃ extra, s.stack.reverse = stack.reverse ++ extra := by
  induction body generalizing stack <;> simp only [AssetPath.Code.sites] at mem
  case write =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨[],by simp⟩
  case seq a b ia ib => exact (List.mem_append.mp mem).elim ia ib
  case choice a b ia ib => exact (List.mem_append.mp mem).elim ia ib
  case call target body ih =>
    obtain ⟨extra,h⟩ := ih mem
    exact ⟨target :: extra,by rw [h]; simp⟩
  case loop _ _ ih => exact ih mem
  case upto _ _ ih => exact ih mem
  all_goals contradiction

theorem Chain.write (h : Chain fs i op f ls cs w) :
    w.kind = op ∧ fits (schema op) w.args = true := by
  induction h with
  | direct _ same fits => exact ⟨same,fits⟩
  | step _ _ _ _ _ ih => exact ih

theorem Complete.site {r : Rule} {sig : Signature}
    (cert : Complete table sigs fs) (mem : r ∈ table)
    (seen : s ∈ r.body.sites [r.entry.name]) (declared : sig ∈ sigs) (root : sig.root = r.entry.name) :
    ∃ b f labels, bind fs s = some b ∧ f ∈ fs ∧ f.name = sig.root ∧ f.params = sig.keys ∧
      s.stack.reverse = sig.root :: labels ∧ Chain fs s.ordinal s.kind f labels b.calls b.write := by
  obtain ⟨b,found⟩ := (cert.sites _ mem).2 _ seen
  obtain ⟨labels,stack⟩ := suffix seen
  change s.stack.reverse = r.entry.name :: labels at stack
  rw [← root] at stack
  have h := found
  rw [bind,stack] at h
  obtain ⟨f,look,run⟩ := Option.bind_eq_some_iff.mp h
  have present := List.mem_of_find?_eq_some look
  have name : f.name = sig.root := by
    have yes := List.find?_some look
    exact of_decide_eq_true yes
  obtain ⟨g,memG,nameG,params⟩ := cert.signatures _ declared
  have eq := AssetABI.unique cert.names present memG (name.trans nameG.symm)
  exact ⟨b,f,labels,found,present,name,eq.symm ▸ params,stack,chain run⟩

variable {n : Nat} {x : AssetTrace.Invocation n} {first last : List (Ledger.Op n)} {o : Ledger.Op n}

/-- The position is fixed by ledger order. Guards may still admit
    different candidate sites of the same kind. A particular candidate
    selects one list of actual arguments and one direct write. -/
def Located (table : List Rule) (fs : List Function) (sig : Signature)
    (x : AssetTrace.Invocation n) (first : List (Ledger.Op n)) (o : Ledger.Op n)
    (last : List (Ledger.Op n)) : Prop :=
  ∃ r ∈ table, r.entry = x.entry ∧ ∃ left s right b f labels,
    AssetPath.Runs x.entry.name r.body (left ++ s :: right) ∧
    left.map Site.kind = AssetPath.kinds first ∧ right.map Site.kind = AssetPath.kinds last ∧
    left.length = first.length ∧ right.length = last.length ∧
    (r.body.sites [r.entry.name]).Nodup ∧ s ∈ r.body.sites [r.entry.name] ∧
    bind fs s = some b ∧ f ∈ fs ∧ f.name = sig.root ∧ f.params = sig.keys ∧
    s.stack.reverse = sig.root :: labels ∧ Chain fs s.ordinal s.kind f labels b.calls b.write ∧
    b.write.kind = AssetTrace.kind o.action ∧ fits (schema b.write.kind) b.write.args

theorem Complete.locate {sig : Signature} (cert : Complete table sigs fs)
    (declared : sig ∈ sigs) (root : sig.root = x.entry.name)
    (site : AssetPath.AtSite table x first o last) : Located table fs sig x first o last := by
  obtain ⟨r,mem,entry,left,s,right,path,seen,kind,l,rhs,start,finish⟩ := site
  rw [← entry] at seen root
  obtain ⟨b,f,ls,bind,source,name,params,stack,steps⟩ := cert.site mem seen declared root
  exact ⟨r,mem,entry,left,s,right,b,f,ls,path,l,rhs,start,finish,(cert.sites _ mem).1,seen,bind,
    source,name,params,stack,steps,steps.write.1.trans kind,by rw [steps.write.1]; exact steps.write.2⟩

end SoraSwap.AssetBinding
