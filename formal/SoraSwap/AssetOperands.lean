/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetFrame

/-!
Follow unmodified parameter names through every intervening writer call.
Check root authority reads, their scoped aliases and private helper reads
separately. Both checks enforce equality with the observed instruction.
-/
namespace SoraSwap.AssetOperands
open AssetBinding (Binding Call)
open AssetABI (Signature Kind)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPath (Site Rule)
open AssetAccess (Op)

def reference (sig : Signature) (b : Binding) (slot : String) : Option String := do
  let text ← b.write.args.lookup slot
  let k ← trace b.calls text
  if k ∈ sig.keys then some k else none

def Link (sig : Signature) (b : Binding) (slot k : String) : Prop :=
  k ∈ sig.keys ∧ ∃ text, b.write.args.lookup slot = some text ∧ Forwarded b.calls text k

/-- The account expression can be a direct authority read, an audited
    local alias of that read, or a fresh read inside a private helper. -/
inductive Role where
  | direct | alias | helper
  deriving DecidableEq

def identify (f : String) (top : Bool) (name : String) : Option Role :=
  if name = "context::authority()" then some (if top then .direct else .helper)
  else if (f,name) ∈ AssetBindings.aliases then some .alias else none

/-- Stop at the first expression which is not forwarded from the caller.
    Interpret it only in the scope in which it was evaluated. -/
def accountOrigin (f : String) (top : Bool) : List Call → String → Option Role
  | [], text => identify f top text
  | c :: cs, text =>
    match trace (c :: cs) text with
    | some k => identify f top k
    | none => accountOrigin c.target false cs text

inductive Read : String → Bool → List Call → String → Role → Prop where
  | here {f top cs text k role} : Forwarded cs text k → identify f top k = some role →
      Read f top cs text role
  | inner {f top c cs text role} : trace (c :: cs) text = none →
      Read c.target false cs text role → Read f top (c :: cs) text role

theorem accountOrigin_iff {f text : String} {top : Bool} {cs : List Call} {role : Role} :
    accountOrigin f top cs text = some role ↔ Read f top cs text role := by
  induction cs generalizing f top with
  | nil =>
    constructor
    · intro h; exact .here (.direct text) h
    · intro h
      cases h with
      | here forwarded hit => cases forwarded; exact hit
  | cons c cs ih =>
    rw [accountOrigin]
    constructor
    · split
      · rename_i k eq
        exact .here (trace_iff.mp eq)
      · rename_i eq
        exact fun h => .inner eq (ih.mp h)
    · intro h
      cases h with
      | here forwarded hit => rw [trace_iff.mpr forwarded]; exact hit
      | inner miss inner => rw [miss]; exact ih.mpr inner

/-- The projection forbids importing a private writer. Require every
    intermediate call to be private to exclude nested execution contexts. -/
def roleAt (b : Binding) (slot : String) : Option Role :=
  if b.calls.all (fun c => decide (c.target ∈ AssetBindings.privateWriters)) then
    (b.write.args.lookup slot).bind (accountOrigin b.root true b.calls)
  else none

def rootAuthority (b : Binding) (slot : String) : Bool := (roleAt b slot).isSome

def FromAuthority (b : Binding) (slot : String) : Prop :=
  (∀ c ∈ b.calls, c.target ∈ AssetBindings.privateWriters) ∧
    ∃ text role, b.write.args.lookup slot = some text ∧ Read b.root true b.calls text role

theorem rootAuthority_iff {b : Binding} {slot : String} :
    rootAuthority b slot = true ↔ FromAuthority b slot := by
  simp only [rootAuthority,roleAt,FromAuthority,List.all_eq_true,decide_eq_true_eq]
  split
  · rename_i ok
    rw [and_iff_right ok,Option.isSome_iff_exists]
    simp only [Option.bind_eq_some_iff,accountOrigin_iff]
    exact ⟨fun ⟨r,t,here,yes⟩ => ⟨t,r,here,yes⟩,fun ⟨t,r,here,yes⟩ => ⟨r,t,here,yes⟩⟩
  · rename_i no
    simp [no]

theorem imported {b : Binding} {c : Call} (hit : c ∈ b.calls)
    (boundary : c.target ∉ AssetBindings.privateWriters) (slot : String) : roleAt b slot = none := by
  unfold roleAt
  split
  · rename_i localOnly
    exact False.elim (boundary (of_decide_eq_true (List.all_eq_true.mp localOnly _ hit)))
  · rfl

/-- The read belongs to one particular stack frame. Only the suffix
    below that frame forwards the selected name to the actual write. -/
theorem Read.locate {f text : String} {top : Bool} {cs : List Call} {role : Role}
    (read : Read f top cs text role) :
    ∃ before after name, cs = before ++ after ∧ Forwarded after text name ∧
      (name = "context::authority()" ∨ (writer f before,name) ∈ AssetBindings.aliases) := by
  induction read with
  | here path known =>
    refine ⟨[],_,_,rfl,path,?_⟩
    unfold identify at known
    split at known
    · exact .inl ‹_›
    · split at known
      · exact .inr ‹_›
      · contradiction
  | @inner f top c cs text role _ _ ih =>
    obtain ⟨before,after,name,eq,path,ok⟩ := ih
    exact ⟨c :: before,after,name,by rw [eq]; rfl,path,ok⟩

theorem FromAuthority.witness {b : Binding} {slot : String}
    (root : FromAuthority b slot) :
    ∃ text before after name, b.write.args.lookup slot = some text ∧
      b.calls = before ++ after ∧ Forwarded after text name ∧
      (name = "context::authority()" ∨ (writer b.root before,name) ∈ AssetBindings.aliases) := by
  obtain ⟨_,text,_,hit,read⟩ := root
  obtain ⟨before,after,name,path⟩ := read.locate
  exact ⟨text,before,after,name,hit,path⟩

theorem reference_iff {sig : Signature} {b : Binding} {slot k : String} :
    reference sig b slot = some k ↔ Link sig b slot k := by
  unfold reference
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,trace_iff]
  constructor
  · rintro ⟨text,seen,name,path,found⟩
    split at found
    · rename_i ok
      cases found
      exact ⟨ok,text,seen,path⟩
    · contradiction
  · rintro ⟨mem,text,seen,path⟩
    exact ⟨text,seen,k,path,ite_eq_left mem⟩

def slots : Op → List (String × Kind)
  | .transfer => [("asset_definition",.asset),("source",.account),
      ("destination",.account),("amount",.quantity)]
  | .mint | .burn => [("asset_definition",.asset),("account",.account),("amount",.quantity)]
  | .register => [("asset_definition",.asset)]

def refs (sig : Signature) (b : Binding) : List AssetABI.Param :=
  (slots b.write.kind).filterMap fun x => (reference sig b x.1).map (⟨·,x.2⟩)

theorem mem_refs {sig : Signature} {b : Binding} {slot k : String} {kind : Kind}
    (field : (slot,kind) ∈ slots b.write.kind) (path : Link sig b slot k) :
    (⟨k,kind⟩ : AssetABI.Param) ∈ refs sig b :=
  List.mem_filterMap.mpr ⟨_,field,Option.map_eq_some_iff.mpr ⟨_,reference_iff.mpr path,rfl⟩⟩

variable {n : Nat}

inductive Operand (n : Nat)
  | asset (a : Ledger.Asset)
  | account (i : Fin n)
  | quantity (units : Nat)
  deriving DecidableEq

def Operand.kind : Operand n → Kind
  | .asset _ => .asset
  | .account _ => .account
  | .quantity _ => .quantity

def Operand.agrees (ρ : Resolution n) (text : String) : Operand n → Bool
  | .asset a => decide (ρ.asset text = some a)
  | .account i => decide (ρ.account text = some i)
  | .quantity q => decide (AssetNumber.quantity text = some q)

def Operand.means (ρ : Resolution n) (text : String) : Operand n → Prop
  | .asset a => ρ.asset text = some a
  | .account i => ρ.account text = some i
  | .quantity q => AssetNumber.quantity text = some q ∧ AssetNumber.magnitude q = text

def fields (o : Ledger.Op n) : List (String × Operand n) :=
  ("asset_definition",.asset o.asset) :: (match o.action with
  | .transfer i j q => [("source",.account i),("destination",.account j),("amount",.quantity q)]
  | .mint i q | .burn i q => [("account",.account i),("amount",.quantity q)]
  | .registerOnce => [])

theorem schema (o : Ledger.Op n) :
    (fields o).map (fun x => (x.1,x.2.kind)) = slots (AssetTrace.kind o.action) := by
  cases o with | mk a action => cases action <;> rfl

/-- Recheck the actual operation, independently of which account
    constructors were chosen in the approval's instruction template. -/
def accountCheck (ρ : Resolution n) (t : Ticket) (b : Binding) (o : Ledger.Op n) : Bool :=
  (fields o).all fun x =>
    if rootAuthority b x.1 then
      match x.2 with
      | .account i => decide ((t.fields "authority").bind ρ.account = some i)
      | _ => false
    else true

def AccountBound (ρ : Resolution n) (t : Ticket) (b : Binding) (o : Ledger.Op n) : Prop :=
  ∀ slot v, (slot,v) ∈ fields o → FromAuthority b slot →
    ∃ i, v = .account i ∧ (t.fields "authority").bind ρ.account = some i

theorem accountCheck_iff {ρ : Resolution n} {t : Ticket} {b : Binding} {o : Ledger.Op n} :
    accountCheck ρ t b o = true ↔ AccountBound ρ t b o := by
  rw [accountCheck,List.all_eq_true]
  constructor
  · intro ok slot v mem root
    have test := ok _ mem
    simp only [rootAuthority_iff.mpr root,↓reduceIte] at test
    cases v with
    | account i => exact ⟨i,rfl,of_decide_eq_true test⟩
    | _ => contradiction
  · rintro ok ⟨slot,v⟩ mem
    dsimp only
    split
    · rename_i yes
      obtain ⟨i,rfl,hit⟩ := ok slot v mem (rootAuthority_iff.mp yes)
      exact decide_eq_true hit
    · rfl

def check (ρ : Resolution n) (t : Ticket) (b : Binding) (o : Ledger.Op n) : Bool :=
  decide (b.write.kind = AssetTrace.kind o.action) && accountCheck ρ t b o && (fields o).all fun x =>
    match reference t.signature b x.1 with
    | none => true
    | some k => decide ((⟨k,x.2.kind⟩ : AssetABI.Param) ∈ t.signature.params) &&
        ((t.args.lookup k).any fun text => x.2.agrees ρ text)

structure Matched (ρ : Resolution n) (t : Ticket) (b : Binding) (o : Ledger.Op n) : Prop where
  kind : b.write.kind = AssetTrace.kind o.action
  authority : AccountBound ρ t b o
  parameters : ∀ (slot : String) (v : Operand n), (slot,v) ∈ fields o →
      ∀ k, Link t.signature b slot k →
      (⟨k,v.kind⟩ : AssetABI.Param) ∈ t.signature.params ∧
        ∃ text, t.args.lookup k = some text ∧ v.means ρ text

theorem checked {ρ : Resolution n} {t : Ticket} {b : Binding} {o : Ledger.Op n}
    (ok : check ρ t b o = true) : Matched ρ t b o := by
  obtain ⟨both,all⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨kind,auth⟩ := Bool.and_eq_true_iff.mp both
  refine ⟨of_decide_eq_true kind,accountCheck_iff.mp auth,?_⟩
  intro slot v mem k path
  have hit := List.all_eq_true.mp all _ mem
  simp only [reference_iff.mpr path,Bool.and_eq_true,decide_eq_true_eq,
    Option.any_eq_true] at hit
  obtain ⟨decl,text,read,eq⟩ := hit
  refine ⟨decl,text,read,?_⟩
  cases v with
  | account | asset => simpa only [Operand.agrees,decide_eq_true_eq,Operand.means] using eq
  | quantity q =>
    have same : AssetNumber.quantity text = some q := of_decide_eq_true eq
    obtain ⟨_,_,_,_,_,_,exactText⟩ := AssetNumber.quantity_exact same
    exact ⟨same,exactText⟩

theorem Matched.resolved {ρ : Resolution n} {t : Ticket} {b : Binding} {o : Ledger.Op n}
    {actor slot : String} {i : Fin n} (ok : Matched ρ t b o)
    (account : t.fields "authority" = some actor)
    (mem : (slot,.account i) ∈ fields o) (root : FromAuthority b slot) :
    ρ.account actor = some i := by
  obtain ⟨j,eq,hit⟩ := ok.authority _ _ mem root
  cases eq
  rw [account] at hit
  exact hit

/-- The field need not be supplied separately. It exists at the named
    slot of the checked operation and is uniquely identified by the
    signed account under the supplied resolution. -/
theorem Matched.slot {ρ : Resolution n} {t : Ticket} {b : Binding} {o : Ledger.Op n}
    {actor slot : String} (ok : Matched ρ t b o) (account : t.fields "authority" = some actor)
    (decl : (slot,.account) ∈ slots b.write.kind) (root : FromAuthority b slot) :
    ∃ i, (slot,.account i) ∈ fields o ∧ ρ.account actor = some i := by
  rw [ok.kind,← schema] at decl
  obtain ⟨⟨s,v⟩,mem,eq⟩ := List.mem_map.mp decl
  obtain ⟨rfl,_⟩ := Prod.mk.inj eq
  obtain ⟨i,rfl,hit⟩ := ok.authority _ _ mem root
  rw [account] at hit
  exact ⟨i,mem,hit⟩

theorem reject_account {ρ : Resolution n} {t : Ticket} {b : Binding} {o : Ledger.Op n}
    {slot : String} {i : Fin n} (mem : (slot,.account i) ∈ fields o) (root : FromAuthority b slot)
    (wrong : (t.fields "authority").bind ρ.account ≠ some i) : check ρ t b o = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  obtain ⟨j,eq,hit⟩ := (checked pass).authority _ _ mem root
  cases eq
  exact wrong hit

end SoraSwap.AssetOperands
