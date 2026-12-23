/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantitySource

/-! Registration installs a fresh incarnation in a separate World table.
Select the actual registration-time header independently. Never substitute
a finalized header or use the display alias as an asset identifier. -/
namespace SoraSwap.QuantityLifecycle
open StateRoot (Bytes Word utf8 domain hash)
open KeyedImage (Extract Represents)
open KeyedReceipt (Cut)
open KeyedAssets (Registry outside)
open KeyedWorld (World)
open QuantitySource (Entry Plan)
open QuantityFact (monetary)
open Ledger (Asset Op)

structure Tables where
  initial : Extract
  final : Extract

def codec := KeyedImage.bare (utf8 "world.axt_asset_incarnations")

variable {n : Nat}

def newKeys (r : Registry n) (js : AssetHistory.Journal n) :=
  js.filterMap fun row => if monetary row.2 then none else some (r.definition row.2.asset)

def check (cut : Cut) (r : Registry n) (js : AssetHistory.Journal n) (b : Tables) :=
  KeyedImage.check cut.pin.schema cut.parent codec b.initial &&
  KeyedImage.check cut.pin.schema cut.result codec b.final &&
  outside b.initial b.final (newKeys r js)

def Safe (cut : Cut) (u v : World) (b : Tables) :=
  KeyedPages.Safe cut.pin.schema u b.initial.pages ∧ KeyedPages.Safe cut.pin.schema v b.final.pages

structure Verified (r : Registry n) (js : AssetHistory.Journal n) (b : Tables)
    (u v : World) : Prop where
  initial : Represents codec u b.initial.image
  final : Represents codec v b.final.image
  preserved : ∀ k, k ∉ newKeys r js → b.initial.image k = b.final.image k

def aid (key : Bytes) : Bytes := (List.range 16).map fun i => key.getD (2*i+1) 0

def definition (id : Bytes) := id.flatMap fun b => [1,b]

def frame (network id header identity : Bytes) (ordinal : Nat) :=
  domain "iroha:axt:asset-incarnation:v1" ++ network ++ id ++ header ++ identity ++
    SeedHash.encode 8 ordinal

def derive (network id header identity : Bytes) (ordinal : Nat) :=
  [(32 : UInt8)] ++ (StateRoot.hash (frame network id header identity ordinal)).val

def fresh (network : Bytes) (p : Plan) (e : Entry) (b : Tables) (key : Bytes) (k : Nat) :=
  match p.registrationHeader,p.lifecycleOrdinals[k]? with
  | some h,some ordinal =>
    decide (network.length = 32 ∧ e.identity.length = 32 ∧ ordinal < 256^8 ∧
      definition (aid key) = key ∧ b.initial.image key = none ∧
      b.final.image key = some (derive network (aid key) h.val e.identity ordinal))
  | _,_ => false

def Installed (network : Bytes) (p : Plan) (e : Entry) (b : Tables) (key : Bytes) (k : Nat) :=
  ∃ (h : Word) (ordinal : Nat), p.registrationHeader = some h ∧
    p.lifecycleOrdinals[k]? = some ordinal ∧ network.length = 32 ∧ e.identity.length = 32 ∧
    ordinal < 256^8 ∧ definition (aid key) = key ∧ b.initial.image key = none ∧
    b.final.image key = some (derive network (aid key) h.val e.identity ordinal)

variable {cut : Cut} {u v : World} {r : Registry n} {js : AssetHistory.Journal n} {b : Tables}

theorem checked (anchors : KeyedReceipt.Anchored cut u v)
    (safe : Safe cut u v b) (ok : check cut r js b = true) :
    Verified r js b u v := by
  simp only [check,anchors.1,anchors.2,Bool.and_eq_true] at ok
  exact ⟨KeyedImage.checked (KeyedImage.plain _) safe.1 ok.1.1,
    KeyedImage.checked (KeyedImage.plain _) safe.2 ok.1.2,KeyedAssets.unchanged ok.2⟩

theorem installed {network key : Bytes} {p : Plan} {e : Entry} {k : Nat}
    (ok : fresh network p e b key k = true) : Installed network p e b key k := by
  unfold fresh at ok
  split at ok <;> try contradiction
  exact ⟨_,_,by assumption,by assumption,of_decide_eq_true ok⟩

theorem existing (ok : Verified r js b u v) {key token : Bytes}
    (live : b.final.image key = some token) (old : key ∉ newKeys r js) :
    KeyedImage.encode codec (key,token) ∈ KeyedWorld.rows u ∧
    KeyedImage.encode codec (key,token) ∈ KeyedWorld.rows v := by
  exact ⟨((ok.initial.1 key token).mp ((ok.preserved key old).trans live)).2,
    ((ok.final.1 key token).mp live).2⟩

/-- The installed value identifies one registering execution and one
lifecycle position, conditional only on binding for these two frames. -/
theorem unique {network key : Bytes} {p q : Plan} {e f : Entry} {i j : Nat}
    (a : Installed network p e b key i) (z : Installed network q f b key j)
    (bound : ∀ h g m n, p.registrationHeader = some h → q.registrationHeader = some g →
      p.lifecycleOrdinals[i]? = some m → q.lifecycleOrdinals[j]? = some n →
      let x := frame network (aid key) h.val e.identity m
      let y := frame network (aid key) g.val f.identity n
      StateRoot.hash x = StateRoot.hash y → x = y) :
    e.identity = f.identity ∧ p.lifecycleOrdinals[i]? = q.lifecycleOrdinals[j]? := by
  obtain ⟨h,m,ph,pm,_,eh,bm,_,_,left⟩ := a
  obtain ⟨g,n,qg,qn,_,fh,bn,_,_,right⟩ := z
  have eq := Option.some.inj (left.symm.trans right)
  have same := bound h g m n ph qg pm qn (Subtype.ext (List.append_cancel_left eq))
  unfold frame at same
  obtain ⟨head,tail⟩ := List.append_inj same (by simp [h.property,g.property,eh,fh])
  have ids := (List.append_inj head (by simp [h.property,g.property])).2
  have ord := congrArg SeedHash.decode tail
  rw [SeedHash.decode_encode bm,SeedHash.decode_encode bn] at ord
  exact ⟨ids,by rw [pm,qn,ord]⟩

end SoraSwap.QuantityLifecycle
