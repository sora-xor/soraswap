/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeValueReceipt
import SoraSwap.CodeEvents

/-!
A host can recover the ledger operation given the public address and
asset dictionaries and a well-interpreted frame. Registration also
reveals metadata and the domain. Transfers reveal a scope. Spelling of
accounts and asset IDs can carry additional information unless canonical.
-/
namespace SoraSwap.CodePublicFrame
open CodeCatalog (Card)
open CodePolicy (Loaded number)
open CodeDelivery (observe)
open AssetInstruction (Resolution)
open AssetOperands (Operand fields)
open AssetBinding (schema)
open AssetTrace (kind)
open Ledger (Op)

abbrev Packet := AssetAccess.Op × Option (List String)
variable {n : Nat}

def width : AssetAccess.Op → Nat
  | .mint | .burn => 3
  | .register | .transfer => 5

/-- No storage, credentials or signed message bytes are needed. -/
structure Reader (n : Nat) where
  asset : String → Option Ledger.Asset
  account : String → Option (Fin n)

def reader (ρ : Resolution n) : Reader n := ⟨ρ.asset,ρ.account⟩

def recover (r : Reader n) : Packet → Option (Op n)
  | (.register,some [asset,_,_,_,_]) => do
    return ⟨← r.asset asset,.registerOnce⟩
  | (.transfer,some [src,dst,asset,amount,_]) => do
    return ⟨← r.asset asset,.transfer (← r.account src) (← r.account dst) (← AssetNumber.quantity amount)⟩
  | (.mint,some [dst,asset,amount]) => do
    return ⟨← r.asset asset,.mint (← r.account dst) (← AssetNumber.quantity amount)⟩
  | (.burn,some [src,asset,amount]) => do
    return ⟨← r.asset asset,.burn (← r.account src) (← AssetNumber.quantity amount)⟩
  | _ => none

def extra : Packet → List String
  | (.register,some (_::metadata)) => metadata
  | (.transfer,some [_,_,_,_,scope]) => [scope]
  | _ => []

def Matches (ρ : Resolution n) (o : Op n) (p : Packet) :=
  p.1 = kind o.action ∧ ∃ frame, p.2 = some frame ∧ frame.length = width p.1 ∧
    ∀ slot v, (slot,v) ∈ fields o →
      ∃ raw, (slot,raw) ∈ (schema p.1).zip frame ∧ v.means ρ raw

structure Names (n : Nat) where
  asset : Ledger.Asset → String
  account : Fin n → String

def render (names : Names n) (o : Op n) (more : List String) : Packet :=
  let asset := names.asset o.asset
  (kind o.action,some (match o.action with
    | .registerOnce => asset :: more
    | .transfer src dst q =>
      [names.account src,names.account dst,asset,AssetNumber.magnitude q] ++ more
    | .mint i q | .burn i q => [names.account i,asset,AssetNumber.magnitude q]))

/-- Only require canonical identities in the fields actually used.
    The quantity representation is already part of Operand.means. -/
def Canonical (ρ : Resolution n) (names : Names n) (o : Op n) (p : Packet) :=
  ∀ slot v, (slot,v) ∈ fields o → ∀ raw, (slot,raw) ∈ (schema p.1).zip (p.2.getD []) →
    v.means ρ raw → match v with
    | .asset id => names.asset id = raw
    | .account id => names.account id = raw
    | .quantity _ => True

variable {o z : Op n} {p q : Packet} {ρ : Resolution n} {names : Names n}
  {x : Loaded} {c : Card} {α : Type} {a : CodeSelection.Algebra α}
  {host : CodePublish.Primitives α} {view : α → String} {frame : List String}

theorem size (ok : CodeOrigins.Bound x c) (seen : observe x.file c a host view = some frame) :
    frame.length = width c.op := by
  obtain ⟨state,ran,_,_⟩ := CodeDelivery.exact ok.delivery a host
  rw [observe,ran,Option.map_some,Option.some.injEq] at seen
  rw [← seen,List.length_map]
  cases c.op <;> rfl

theorem three {l : List String} (h : l.length = 3) : ∃ a b c, l = [a,b,c] := by
  match l with
  | [a,b,c] => exact ⟨a,b,c,rfl⟩
  | [] | [_] | [_,_] | _::_::_::_::_ => simp at h

theorem five {l : List String} (h : l.length = 5) : ∃ a b c d e, l = [a,b,c,d,e] := by
  match l with
  | [a,b,c,d,e] => exact ⟨a,b,c,d,e,rfl⟩
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_ => simp at h

theorem read (h : Matches ρ o p) :
    recover (reader ρ) p = some o ∧
    ∀ labels, Canonical ρ labels o p → render labels o (extra p) = p := by
  rcases p with ⟨op,observed⟩
  rcases h with ⟨rfl,words,rfl,len,meaning⟩
  rcases o with ⟨asset,action⟩
  have token := meaning _ _ List.mem_cons_self
  cases action with
  | registerOnce =>
    obtain ⟨a,b,c,d,e,rfl⟩ := five len
    have eq : ρ.asset a = some asset := by simpa [kind,schema,Operand.means] using token
    refine ⟨by simp [recover,reader,eq,kind],?_⟩
    intro labels canonical
    have id := canonical _ _ List.mem_cons_self a (by simp [kind,schema]) eq
    simp [render,extra,kind,show labels.asset asset = a from id]
  | transfer src dst amount =>
    obtain ⟨a,b,c,d,e,rfl⟩ := five len
    have id : ρ.asset c = some asset := by simpa [kind,schema,Operand.means] using token
    have fromId : ρ.account a = some src := by
      simpa [kind,schema,Operand.means] using meaning "source" (.account src) (by simp [fields])
    have toId : ρ.account b = some dst := by
      simpa [kind,schema,Operand.means] using meaning "destination" (.account dst) (by simp [fields])
    have quantity : AssetNumber.quantity d = some amount ∧ AssetNumber.magnitude amount = d := by
      simpa [kind,schema,Operand.means] using meaning "amount" (.quantity amount) (by simp [fields])
    refine ⟨by simp [recover,reader,id,fromId,toId,quantity.1,kind],?_⟩
    intro labels canonical
    have tokenName : labels.asset asset = c :=
      canonical _ _ List.mem_cons_self c (by simp [kind,schema]) id
    have srcName : labels.account src = a :=
      canonical "source" (.account src) (by simp [fields]) a (by simp [kind,schema]) fromId
    have dstName : labels.account dst = b :=
      canonical "destination" (.account dst) (by simp [fields]) b (by simp [kind,schema]) toId
    simp [render,extra,kind,tokenName,srcName,dstName,quantity.2]
  | mint who amount | burn who amount =>
    obtain ⟨a,b,c,rfl⟩ := three len
    have id : ρ.asset b = some asset := by simpa [kind,schema,Operand.means] using token
    have account : ρ.account a = some who := by
      simpa [kind,schema,Operand.means] using meaning "account" (.account who) (by simp [fields])
    have quantity : AssetNumber.quantity c = some amount ∧ AssetNumber.magnitude amount = c := by
      simpa [kind,schema,Operand.means] using meaning "amount" (.quantity amount) (by simp [fields])
    refine ⟨by simp [recover,reader,id,account,quantity.1,kind],?_⟩
    intro labels canonical
    have tokenName : labels.asset asset = b :=
      canonical _ _ List.mem_cons_self b (by simp [kind,schema]) id
    have whoName : labels.account who = a :=
      canonical "account" (.account who) (by simp [fields]) a (by simp [kind,schema]) account
    simp [render,kind,tokenName,whoName,quantity.2]

theorem exact {σ : Resolution n} (left : Matches ρ o p) (right : Matches σ z q)
    (same : reader ρ = reader σ)
    (first : Canonical ρ names o p) (second : Canonical σ names z q) :
    p = q ↔ o = z ∧ extra p = extra q := by
  obtain ⟨a,b⟩ := read left
  obtain ⟨c,d⟩ := read right
  constructor
  · intro eq
    rw [same,eq] at a
    exact ⟨Option.some.inj (a.symm.trans c),congrArg extra eq⟩
  · rintro ⟨eq,more⟩
    exact (b names first).symm.trans (by rw [eq,more,d names second])

variable {j : CodeRecipes.Job} {g : CodeRecipes.Goal} {found : Nat → Bool} {meaning : CodeResolved.Dependency → String}
    {t : AssetIntent.Ticket} {i : Nat} {site : AssetPath.Site} {b : AssetBinding.Binding}
    {f : SourceScope.Defaults n} {env : SourceBatch.Inputs n} {files : List Loaded}

theorem traced (users : CodeUser.All files) (mem : x ∈ files)
    (w : CodeJournal.Witness env t i x c site b o) (live : i < (env.model.word t).length)
    (e : CodeVisible.Execution x c j found g a host view meaning)
    (input : ∀ ds, CodeResolved.dependencies j g c = some ds →
      CodeValueReceipt.Linked env t i b j c ds meaning f) :
    Matches env.resolve o (c.op,observe x.file c a host view) := by
  obtain ⟨output,seen,fields⟩ := CodeValueReceipt.delivered users mem w live e input
  exact ⟨w.selected.ledger,output,seen,size w.selected.site seen,fields⟩

/-- General version for all sites, including sale registration. The
    caller supplies the source interpretation on the scoped reads. -/
theorem fromTicket {source : String → String}
    (w : CodeJournal.Witness env t i x c site b o) (live : i < (env.model.word t).length)
    (reads : CodeDelivery.Reads x.file a view source) (prior : CodeDelivery.Opening c a view source)
    (sale : CodeDelivery.Sale c host view source) (keep : CodeDelivery.Preserves c a host view)
    (agree : ∀ pair ∈ b.write.args, ∀ value,
      CodeJournal.read (CodeScoped.isolate env t f) t i b pair.1 = some value →
      value.means env.resolve (source pair.2)) :
    Matches env.resolve o (c.op,observe x.file c a host view) := by
  have seen := CodeDelivery.delivered w.selected.site.delivery reads prior sale keep
  refine ⟨w.selected.ledger,_,seen,size w.selected.site seen,?_⟩
  intro name value present
  obtain ⟨expr,used,atSlot⟩ := CodeApproval.argument w.selected present (view a.zero) source
  have eq := (CodeScoped.same f live b name).symm.trans (CodeJournal.values w present)
  exact ⟨_,by change (_,_) ∈ (schema c.op).zip _; rw [w.selected.ledger]; exact atSlot,
    agree _ used _ eq⟩

end SoraSwap.CodePublicFrame
