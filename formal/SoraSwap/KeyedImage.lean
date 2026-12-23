/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedPages
import SoraSwap.CompactField
import SoraSwap.StateJournal

/-! Interpret complete certified tables as point images. The StatePath
key and Vec<u8> value each use their own bare Norito length encoding. -/
namespace SoraSwap.KeyedImage
open KeyedWorld (Row World rows root)
open KeyedPages (Page Safe originals)
open StateRoot (Bytes Word utf8)
open StateJournal (Image)
open NoritoChecksum (little)

structure Codec where
  table : Bytes
  key : Bytes → Bytes
  value : Bytes → Bytes
  good : Bytes → Bool

def Codec.Faithful (c : Codec) :=
  (∀ x y, c.good x = true → c.good y = true → c.key x = c.key y → x = y) ∧
  (∀ x y, c.value x = c.value y → x = y)

def bare (table : Bytes) : Codec := ⟨table,id,id,fun _ => true⟩

def path (k : Bytes) :=
  if k.length < 16384 then CompactField.pack k else [128,128,1] ++ k

def vector (v : Bytes) := little 8 v.length ++ v

def storage : Codec :=
  ⟨utf8 "world.smart_contract_state",path,vector,fun k => decide (0 < k.length ∧ k.length ≤ 16384)⟩

def balances := bare (utf8 "world.assets")
def definitions := bare (utf8 "world.asset_definitions")

theorem plain (t : Bytes) : (bare t).Faithful :=
  ⟨fun _ _ _ _ h => h,fun _ _ h => h⟩

theorem vector_inj (x y : Bytes) (eq : vector x = vector y) : x = y :=
  (List.append_inj eq (by simp [little,SeedHash.encode_length])).2

theorem faithful : storage.Faithful := by
  refine ⟨?_,vector_inj⟩
  intro x y _ _ eq
  change path x = path y at eq
  unfold path at eq
  split at eq <;> split at eq
  · exact CompactField.injective (by assumption) (by assumption) eq
  · have h := congrArg List.length eq
    rw [List.length_append] at h
    have := CompactField.short x
    simp only [List.length_cons,List.length_nil] at h
    omega
  · have h := congrArg List.length eq
    rw [List.length_append] at h
    have := CompactField.short y
    simp only [List.length_cons,List.length_nil] at h
    omega
  · exact List.append_cancel_left eq

abbrev Cell := Bytes × Bytes

def encode (c : Codec) (x : Cell) : Row := ⟨⟨c.table,c.key x.1⟩,c.value x.2⟩

structure Extract where
  pages : List Page
  cells : List Cell

def Extract.image (e : Extract) : Image :=
  fun k => (e.cells.find? fun kv => decide (kv.1 = k)).map Prod.snd

def check (schema expected : Word) (c : Codec) (e : Extract) :=
  KeyedPages.check schema expected c.table [] e.pages &&
  e.cells.all (fun kv => c.good kv.1) &&
  decide (e.cells.map (encode c) = originals e.pages)

def Represents (c : Codec) (db : World) (s : Image) :=
  (∀ k v, s k = some v ↔ c.good k = true ∧ encode c (k,v) ∈ rows db) ∧
  (∀ row ∈ rows db, row.pos.table = c.table →
    ∃ k v, s k = some v ∧ row = encode c (k,v))

variable {c : Codec} {schema : Word} {db : World} {e : Extract} {k v : Bytes}

theorem found (hit : e.image k = some v) : (k,v) ∈ e.cells := by
  obtain ⟨⟨p,w⟩,atRow,rfl⟩ := Option.map_eq_some_iff.mp hit
  have matched := List.find?_some atRow
  have eq : p = k := of_decide_eq_true matched
  subst p
  exact List.mem_of_find?_eq_some atRow

theorem checked (codec : c.Faithful) (safe : Safe schema db e.pages)
    (pass : check schema (root schema db) c e = true) : Represents c db e.image := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at pass
  obtain ⟨⟨pages,valid⟩,all⟩ := pass
  have atRow (r : Row) : r ∈ e.cells.map (encode c) ↔ r ∈ rows db ∧ r.pos.table = c.table := by
    rw [all]; exact KeyedPages.complete safe pages r
  have stored (x : Cell) (mem : x ∈ e.cells) : encode c x ∈ rows db :=
    ((atRow _).mp (List.mem_map_of_mem mem)).1
  have seen (x : Cell) (mem : x ∈ e.cells) : e.image x.1 = some x.2 := by
    have present : (e.cells.find? fun y => decide (y.1 = x.1)).isSome = true :=
      List.find?_isSome.mpr ⟨x,mem,by simp⟩
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp present
    have matched := List.find?_some hy
    have key : y.1 = x.1 := of_decide_eq_true matched
    have same := KeyedPages.unique safe.1 (stored y (List.mem_of_find?_eq_some hy))
      (stored x mem) (by simp [encode,key])
    have eq := codec.2 y.2 x.2 (congrArg Row.data same)
    simp only [Extract.image,hy,Option.map_some,eq]
  constructor
  · intro k v
    constructor
    · intro hit
      exact ⟨valid _ (found hit),stored _ (found hit)⟩
    · rintro ⟨good,mem⟩
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp ((atRow _).mpr ⟨mem,rfl⟩)
      have key := codec.1 x.1 k (valid x hx) good (congrArg (fun y => y.pos.key) eq)
      have val := codec.2 x.2 v (congrArg Row.data eq)
      rw [← key,← val]
      exact seen x hx
  · intro row mem table
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((atRow row).mpr ⟨mem,table⟩)
    exact ⟨_,_,seen x hx,rfl⟩

end SoraSwap.KeyedImage
