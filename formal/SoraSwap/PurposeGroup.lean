/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PurposeEffect

/-! Expand authorized instructions in order. A multi-leg atomic transfer
uses the digest of its entire ordered vector at each leg. One raw effect
is consumed per part, even if two parts have equal fields. -/
namespace SoraSwap.PurposeGroup
open StateRoot (Bytes)
open PurposeFrames (Instruction authorization valid)
open PurposeEffect (Part parts extract)
open QuantityFact (Fact Grant)
open QuantityAuthority (Authorization grant)

abbrev Row := Part × Grant

def project (f : Fact Bytes) : Row := (extract f,f.grant)
def expand (x : Instruction) := (parts x).map fun p => (p,grant (authorization x))
def rows (xs : List Instruction) := xs.flatMap expand
def permissions (xs : List Instruction) :=
  xs.flatMap fun x => (parts x).map fun _ => authorization x

def check (xs : List Instruction) (fs : List (Fact Bytes)) :=
  xs.all valid && decide (rows xs = fs.map project)

def At (xs : List Instruction) (j : Nat) (raw : Fact Bytes) :=
  ∃ left x right k, xs = left ++ x :: right ∧ valid x = true ∧
    (parts x)[k]? = some (extract raw) ∧ j = (rows left).length + k ∧
    raw.grant.authority = QuantityAuthority.digest x.subject ∧
    raw.grant.context = (PurposeFrames.purpose x).val

variable {xs left right : List Instruction} {x : Instruction} {fs : List (Fact Bytes)}
  {j k : Nat} {raw : Fact Bytes} {part : Part}

theorem nonempty (ok : valid x = true) : 0 < (parts x).length := by
  cases x with
  | mk subject op =>
    cases op with
    | supply => exact Nat.zero_lt_succ _
    | transfer m legs =>
      have yes := (PurposeFrames.nonempty (show PurposeFrames.transferOk subject m legs = true
        from ok)).1
      simpa [parts] using List.length_pos_iff.mpr yes

theorem grants (xs : List Instruction) :
    (permissions xs).map grant = (rows xs).map Prod.snd := by
  simp [permissions,rows,expand,List.map_flatMap,List.map_map,Function.comp_def]

theorem append (left right : List Instruction) :
    rows (left ++ right) = rows left ++ rows right := by simp [rows]

theorem cons (x : Instruction) (xs : List Instruction) :
    rows (x :: xs) = expand x ++ rows xs := by rfl

theorem locate (all : xs.all valid = true)
    (hit : (rows xs)[j]? = some (project raw)) : At xs j raw := by
  induction xs generalizing j with
  | nil => simp [rows] at hit
  | cons x rest ih =>
    obtain ⟨yes,more⟩ := Bool.and_eq_true_iff.mp all
    rw [cons] at hit
    by_cases head : j < (expand x).length
    · rw [List.getElem?_append_left head,expand,List.getElem?_map] at hit
      obtain ⟨part,atPart,same⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨first,second⟩ := Prod.mk.inj same
      rw [first] at atPart
      exact ⟨[],x,rest,j,rfl,yes,atPart,(Nat.zero_add j).symm,
        congrArg Grant.authority second.symm,congrArg Grant.context second.symm⟩
    · rw [List.getElem?_append_right (Nat.le_of_not_lt head)] at hit
      obtain ⟨l,y,r,i,part,validY,atPart,idx,subject,context⟩ := ih more hit
      refine ⟨x :: l,y,r,i,by rw [part]; rfl,validY,atPart,?_,subject,context⟩
      rw [cons,List.length_append]
      omega

theorem original (ok : check xs fs = true) (hit : fs[j]? = some raw) : At xs j raw := by
  obtain ⟨all,matchRows⟩ := Bool.and_eq_true_iff.mp ok
  apply locate all
  rw [of_decide_eq_true matchRows,List.getElem?_map,hit]
  rfl

theorem approved (ok : check xs fs = true) (split : xs = left ++ x :: right)
    (hit : (parts x)[k]? = some part) :
    valid x = true ∧ ∃ f, fs[(rows left).length + k]? = some f ∧
      extract f = part ∧ f.grant = grant (authorization x) := by
  obtain ⟨all,matchRows⟩ := Bool.and_eq_true_iff.mp ok
  have bound := (List.getElem?_eq_some_iff.mp hit).choose
  have limit : k < (expand x).length := by simpa [expand]
  have seen : (fs.map project)[(rows left).length + k]? = some (part,grant (authorization x)) := by
    rw [← of_decide_eq_true matchRows,split,append,cons,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_append_left limit,expand,List.getElem?_map,hit]
    rfl
  rw [List.getElem?_map] at seen
  obtain ⟨f,found,eq⟩ := Option.map_eq_some_iff.mp seen
  exact ⟨List.all_eq_true.mp all x (by simp [split]),f,found,Prod.mk.inj eq⟩

end SoraSwap.PurposeGroup
