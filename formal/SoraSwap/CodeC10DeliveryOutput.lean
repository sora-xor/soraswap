/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryTree
import SoraSwap.CodeC10ArgumentOutput

/-! Strict offline release policy. Extract every internal result from the
actual completed guest, including calls without principal effects. A
policy targeting all results may suppress perfectly ordinary public
outputs. The check is separate from guest execution and admission. -/
namespace SoraSwap.CodeC10DeliveryOutput
open CodeC10DeliverySchema (Kind plan)
open CodeC10DeliveryPacket (collect Completed)
open CodeC10DeliveryCheck (Delivery)
open CodeC10ArgumentOutput (clear excludes)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)
open CodeC10GuestIsolation (Same Children)
open CodeC10GuestSequence (Part)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open ResponseTokens (Codecs forms)
open ClientEcho (Credentials utf8)
open IdSyntax (Profile)
open NoritoChecksum (Bytes)

def display (p : Profile) (d : UInt16) (wire : Bytes) : Option String := do
  let (tag,bs) ← PointerEnvelope.parse wire
  if tag = 6 then String.fromUTF8? ⟨bs.toArray⟩
  else if tag < 16 then
    return Identifier.text d (← IdentifierFrame.parse p wire)
  else return (NumericScalar.value (← NumericFrame.parse wire)).text

def needles (p : Profile) (d : UInt16) (c : Codecs) (wire : Bytes) :=
  let payload := (PointerEnvelope.extract wire).2
  let bodies := if payload.isEmpty then [] else [payload]
  let texts := (display p d wire).toList.flatMap (forms c)
  wire :: (bodies ++ ((texts.filter fun s => !s.isEmpty).map utf8))

def scan (p : Profile) (d : UInt16) (c : Codecs) (raw : Bytes) (k : Invocation) :=
  (plan k.source.name).any fun ks => (collect p k ks).any fun xs =>
    clear (xs.flatMap (needles p d c)) raw

def tree (p : Profile) (d : UInt16) (c : Codecs) (raw : Bytes) :
    Nat → List Tree → Bool
  | _,[] => true
  | 0,_::_ => false
  | n+1,.node k sub::ts =>
    scan p d c raw k && tree p d c raw n sub && tree p d c raw n ts

inductive Internal (k : Invocation) : List Tree → Prop where
  | here {sub ts} : Internal k (.node k sub::ts)
  | nested {j sub ts} : Internal k sub → Internal k (.node j sub::ts)
  | later {j sub ts} : Internal k ts → Internal k (.node j sub::ts)

def Excluded (p : Profile) (d : UInt16) (c : Codecs) (raw : Bytes) (xs : List Bytes) :=
  ∀ wire ∈ xs, ∀ n ∈ needles p d c wire, ∀ bs, List.IsPrefix bs raw →
    ¬List.IsInfix n bs ∧ ¬List.IsInfix n (OutputEscapes.decode bs)

def Protected (p : Profile) (d : UInt16) (c : Codecs) (raw : Bytes) (k : Invocation) :=
  ∃ ks xs, plan k.source.name = some ks ∧ collect p k ks = some xs ∧
    Completed p k ks xs ∧ Excluded p d c raw xs

variable {p : Profile} {d : UInt16} {c : Codecs} {raw : Bytes} {k j : Invocation}
  {ts us : List Tree} {fuel : Nat} {ks : List Kind} {xs : List Bytes}

theorem inspected (ok : scan p d c raw k) : Protected p d c raw k := by
  simp only [scan,Option.any_eq_true] at ok
  obtain ⟨types,chosen,rows,found,good⟩ := ok
  refine ⟨types,rows,chosen,found,CodeC10DeliveryPacket.completed found,?_⟩
  intro wire hit needle mem bs earlier
  exact excludes good (List.mem_flatMap.mpr ⟨wire,hit,mem⟩) earlier

theorem all (ok : tree p d c raw fuel ts) (hit : Internal k ts) : Protected p d c raw k := by
  induction hit generalizing fuel with
  | here =>
    cases fuel with
    | zero => contradiction
    | succ => exact inspected (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
  | nested _ ih =>
    cases fuel with
    | zero => contradiction
    | succ => exact ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2
  | later _ ih =>
    cases fuel with
    | zero => contradiction
    | succ => exact ih (Bool.and_eq_true_iff.mp ok).2

theorem delivered {v cursor b o} (proof : Delivery p j v k cursor ks xs b o)
    (ok : Protected p d c raw k) : Excluded p d c raw xs := by
  obtain ⟨types,rows,chosen,found,_,safety⟩ := ok
  cases Option.some.inj (chosen.symm.trans proof.selected)
  cases Option.some.inj (found.symm.trans proof.collected)
  exact safety

theorem equal (same : Same j k) : scan p d c raw j = scan p d c raw k := by
  have name : j.source.name = k.source.name := by cases same; rfl
  have eq : collect p j = collect p k := funext (fun _ => CodeC10DeliveryPacket.collection same)
  rw [scan,scan,name,eq]

theorem isolated (sub : Children ts us) : tree p d c raw fuel ts = tree p d c raw fuel us := by
  induction sub generalizing fuel with
  | nil => rfl
  | cons h _ _ inner rest =>
    cases fuel with
    | zero => rfl
    | succ n => rw [tree,tree,equal h,inner,rest]

variable {n : Nat} {r : Run n Word} {t : AssetIntent.Ticket}

def release (p : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (ts : List Tree) (fuel : Nat) (c : Codecs) (credentials : Credentials)
    (idle : List Nat) (texts keys : List String) (left right : List Part) := do
  let raw ← CodeC10ArgumentOutput.release p d j r c credentials idle texts keys left right
  guard (tree p d c raw fuel ts)
  return raw

def Guarded (p : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (t : AssetIntent.Ticket) (ts : List Tree) :=
  ∀ fuel c credentials idle texts keys left right raw,
    release p d j r ts fuel c credentials idle texts keys left right = some raw →
    CodeC10ArgumentOutput.release p d j r c credentials idle texts keys left right = some raw ∧
    (∀ bs, List.IsPrefix bs raw → PrivateCoverage.Protected (r.p.secret t.key) bs ∧
      ∀ view part, CurlRelease.Reading bs view → List.IsInfix part view →
        ∀ word, SignerSpelling.Spelling (r.p.secret t.key) word → ¬List.IsInfix word part) ∧
    ∀ k, Internal k ts → Protected p d c raw k

theorem guarded (proof : CodeC10ArgumentOutput.Guarded p d j r t) :
    Guarded p d j r t ts := by
  intro depth codecs secrets idle texts keys left right stream pass
  simp only [release,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at pass
  obtain ⟨_,checked,_,ok,rfl⟩ := pass
  simp [guard] at ok
  obtain ⟨_,_,_,safe⟩ := proof
  exact ⟨checked,(safe _ _ _ _ _ _ _ _ checked).2.1,fun _ hit => all ok hit⟩

theorem binary (proof : Excluded p d c raw xs) {wire bs : Bytes}
    (hit : wire ∈ xs) (pre : List.IsPrefix bs raw) :
    ¬List.IsInfix wire bs ∧ ¬List.IsInfix wire (OutputEscapes.decode bs) :=
  proof wire hit wire List.mem_cons_self bs pre

theorem text (proof : Excluded p d c raw xs) {wire bs : Bytes} {s form : String}
    (hit : wire ∈ xs) (decoded : display p d wire = some s)
    (encoded : form ∈ forms c s) (nonempty : form ≠ "") (pre : List.IsPrefix bs raw) :
    ¬List.IsInfix (utf8 form) bs ∧ ¬List.IsInfix (utf8 form) (OutputEscapes.decode bs) := by
  apply proof wire hit _ _ _ pre
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  apply List.mem_map_of_mem
  simp only [decoded,Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  exact List.mem_filter.mpr ⟨encoded,by simpa using nonempty⟩

end SoraSwap.CodeC10DeliveryOutput
