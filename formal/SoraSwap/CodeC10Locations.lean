/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Exposure

/-!
A richer observer sees each direct write's image owner and word address
along with its structured packet. Relate that metadata to the issued
writer and source ordinal at the same position in the signed journal.
The source predicate below does not inspect a machine event.
-/
namespace SoraSwap.CodeC10Locations
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Exposure (Run Checked ops domains Literals)
open CodeC10Events (Event Valid observed)
open CodeC10Catalog (book)
open CodeCatalog (Card)
open CodePublicFrame (Names reader)
open MultiSigner (Step journal)
open SignerTimeline (Population)

def Origin {n : Nat} {p : Population} (s : Ledger.State n) (xs : List (Step p n))
    (d : PostedHistory.Policy n) (m : WriterAmounts.Model n) (i : Nat) (key : String × Nat) :=
  ∃ before row after, journal s xs = before ++ row :: after ∧ before.length = i ∧
    ∃ l call r left right u v final a req,
      WriterReceipt.Receipt d s xs before row after l call r left right u v final a req ∧
      ∃ site b, (m.word a.ticket)[left.length]? = some site ∧
        AssetBinding.bind AssetBindings.all site = some b ∧
        key = (AssetOperands.writer a.ticket.signature.root b.calls,site.ordinal)

def location {α : Type} (e : Event α String) := (e.image.file.owner,e.card.pc)
def observation {α : Type} (e : Event α String) := (location e,observed e)

variable {n : Nat} {α β : Type} {files : List Loaded} {bundle : List AssetAccess.Entry}
  {table : Table} {names : Names n} {lit : Literals} {r : Run n α} {s : Run n β}
  {i : Nat} {key : String × Nat} {e : Event α String} {a : Card}

theorem source (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) :
    Origin r.s r.xs r.d r.m i key ↔ ∃ x, r.calls[i]? = some x ∧ x.card.key = key := by
  constructor
  · rintro ⟨before,row,after,split,rfl,l,call,tail,left,right,u,v,final,approval,req,
      receipt,site,b,hit,bound,rfl⟩
    have live : before.length < r.calls.length := by rw [h.capture.count,split]; simp
    have seen := List.getElem?_eq_getElem live
    obtain ⟨name,ordinal,_⟩ := h.capture.host before row after _ split seen l call tail left
      right u v final approval req receipt site b hit bound
    exact ⟨_,seen,Prod.ext name ordinal⟩
  · rintro ⟨x,seen,rfl⟩
    let js := journal r.s r.xs
    have live : i < js.length := by
      rw [show js.length = r.calls.length from h.capture.count.symm]
      exact (List.getElem?_eq_some_iff.mp seen).choose
    have split : js = js.take i ++ js[i] :: js.drop (i+1) := by
      rw [← List.drop_eq_getElem_cons live,List.take_append_drop]
    have len : (js.take i).length = i := by simp [Nat.min_eq_left (Nat.le_of_lt live)]
    rw [← h.entries] at ok
    obtain ⟨l,call,tail,left,right,u,v,final,approval,req,receipt,early,site,late,b,
        cut,index,_,bound,_⟩ := CodeC10Receipt.locate ok h.functions h.audit split
    have hit : (r.m.word approval.ticket)[left.length]? = some site := by simp [cut,← index]
    obtain ⟨name,ordinal,_⟩ := h.capture.host _ _ _ x split (by rw [len]; exact seen)
      l call tail left right u v final approval req receipt site b hit bound
    exact ⟨_,_,_,split,len,_,_,_,_,_,_,_,_,_,_,receipt,_,_,hit,bound,Prod.ext name ordinal⟩

theorem address (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (listed : a ∈ book) :
    (r.calls.map location)[i]? = some a.address ↔ Origin r.s r.xs r.d r.m i a.key := by
  rw [source ok h,List.getElem?_map,Option.map_eq_some_iff]
  constructor
  · rintro ⟨x,seen,eq⟩
    obtain ⟨mem,owns⟩ := CodeC10Entry.member.mp
      (h.valid x (List.mem_of_getElem? seen)).record
    have same := CodeC10Catalog.address mem listed ((show x.card.address = location x from Prod.ext owns rfl).trans eq)
    exact ⟨x,seen,congrArg Card.key same⟩
  · rintro ⟨x,seen,eq⟩
    obtain ⟨mem,owns⟩ := CodeC10Entry.member.mp
      (h.valid x (List.mem_of_getElem? seen)).record
    have same := CodeC10Catalog.key mem listed eq
    exact ⟨x,seen,(show location x = x.card.address from Prod.ext owns.symm rfl).trans (congrArg Card.address same)⟩

def equivalent (r : Run n α) (s : Run n β) :=
  ∀ i key, Origin r.s r.xs r.d r.m i key ↔ Origin s.s s.xs s.d s.m i key

theorem recognized (h : Checked files bundle names lit r)
    (seen : (r.calls.map location)[i]? = some key) :
    ∃ c ∈ book, c.address = key := by
  rw [List.getElem?_map,Option.map_eq_some_iff] at seen
  obtain ⟨x,found,rfl⟩ := seen
  obtain ⟨mem,owns⟩ := CodeC10Entry.member.mp
    (h.valid x (List.mem_of_getElem? found)).record
  exact ⟨x.card,mem,Prod.ext owns rfl⟩

theorem metadata (ok : CodeC10Coverage.Verified files bundle table)
    (l : Checked files bundle names lit r) (h : Checked files bundle names lit s) :
    r.calls.map location = s.calls.map location ↔ equivalent r s := by
  constructor
  · intro same i k
    constructor
    · intro orig
      obtain ⟨x,found,rfl⟩ := (source ok l).mp orig
      have listed := (CodeC10Entry.member.mp (l.valid x (List.mem_of_getElem? found)).record).1
      rw [← address ok h listed,← same,address ok l listed]
      exact orig
    · intro orig
      obtain ⟨x,found,rfl⟩ := (source ok h).mp orig
      have listed := (CodeC10Entry.member.mp (h.valid x (List.mem_of_getElem? found)).record).1
      rw [← address ok l listed,same,address ok h listed]
      exact orig
  · intro eq
    apply List.ext_getElem?
    intro j
    have point : ∀ c ∈ book, (r.calls.map location)[j]? = some c.address ↔
        (s.calls.map location)[j]? = some c.address :=
      fun c mem => (address ok l mem).trans ((eq j c.key).trans (address ok h mem).symm)
    cases left : (r.calls.map location)[j]? with
    | some k =>
      obtain ⟨c,mem,rfl⟩ := recognized l left
      exact ((point c mem).mp left).symm
    | none =>
      cases right : (s.calls.map location)[j]? with
      | none => rfl
      | some k =>
        obtain ⟨c,mem,rfl⟩ := recognized h right
        exact left.symm.trans ((point c mem).mpr right)

theorem paired (xs : List (Event α String)) :
    (xs.map location).zip (xs.map observed) = xs.map observation := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.zip_cons_cons,ih]
    rfl

def Disclosure (files : List Loaded) (bundle : List AssetAccess.Entry) :=
  ∀ {n : Nat} {α β : Type} {r : Run n α} {s : Run n β} {names : Names n} {lit : Literals},
    Checked files bundle names lit r → Checked files bundle names lit s →
    reader r.d.resolve = reader s.d.resolve →
    (r.calls.map observation = s.calls.map observation ↔
      equivalent r s ∧ ops r = ops s ∧ domains r.calls = domains s.calls)

theorem disclosure (ok : CodeC10Coverage.Verified files bundle table) :
    Disclosure files bundle := by
  intro n α β r s names lit left right same
  have loc := metadata ok left right
  have packets := CodeC10Exposure.disclosure ok left right same
  constructor
  · intro eq
    refine ⟨loc.mp ?_,packets.mp ?_⟩
    · simpa only [List.map_map] using! congrArg (List.map Prod.fst) eq
    · simpa only [List.map_map] using! congrArg (List.map Prod.snd) eq
  · rintro ⟨origins,rest⟩
    rw [← paired,← paired,loc.mpr origins,packets.mpr rest]

end SoraSwap.CodeC10Locations
