/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SettlementPrivacy

/-! Fields screened on their own can form a password when concatenated.
Authorize release only after checking the actual concatenations, including
the public fields of earlier requests. Private Basic bytes are deliberately
absent from those fields and pass their own input check. -/
namespace SoraSwap.ProfileExposure

open ProfileGuard (Registry Safe layers publicField members)
open SignerTimeline (Population Event)
open PrincipalAudit (Inputs)
open PrincipalPrivacy (Selection outputs Protected)
open Privacy (Bytes)
open CurlRelease (Reading)
open CurlRelease.Projection (codecs)
open ClientEcho (utf8)

def requests {p : Population} (ins : Inputs p) (es : List (Event p)) :=
  (es.flatMap (outputs ins)).flatten

def sequences (req : Bytes) (outs : List Bytes) :=
  req :: (outs ++ outs.map (req ++ ·))

def permits (a : Selection) (r : Registry) (block : Bytes) :=
  publicField a.encoding (members r) none (.json block) &&
    (layers (.json block)).all (PrincipalPrivacy.inspect a)

def audit (a : Selection) (r : Registry) (req : Bytes) (outs : List Bytes) :=
  (sequences req outs).all (permits a r)

def ProtectedBlock {p : Population} (a : Selection) (r : Registry) (es : List (Event p))
    (block : Bytes) :=
  (∀ name binding, (name,binding) ∈ r → Safe a.encoding binding (.json block)) ∧
  ∀ b ∈ layers (.json block), Protected a es b

variable {p : Population} {ins : Inputs p} {es : List (Event p)}
    {a : Selection} {r : Registry} {outs : List Bytes} {req block : Bytes}

theorem checked : audit a r req outs = true ↔
    permits a r req = true ∧ ∀ b ∈ outs, permits a r b = true ∧ permits a r (req ++ b) = true := by
  simp only [audit,sequences,List.all_cons,List.all_append,List.all_map,List.all_eq_true,
    Function.comp_apply,Bool.and_eq_true]
  grind

theorem sequence_iff : block ∈ sequences req outs ↔
    block = req ∨ block ∈ outs ∨ ∃ b ∈ outs, req ++ b = block := by
  simp [sequences]

theorem guard (data : PrincipalPrivacy.screen a ins es = true)
    (ok : permits a r block = true) : ProtectedBlock a r es block := by
  obtain ⟨profiles,fields⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨fun _ _ mem => ProfileGuard.protected_profile profiles (List.mem_map.mpr ⟨_,mem,rfl⟩),
    fun _ layer => PrincipalPrivacy.inspected data (List.all_eq_true.mp fields _ layer)⟩

theorem protectedAll (data : PrincipalPrivacy.screen a ins es = true)
    (ok : audit a r req outs = true) (seen : block ∈ sequences req outs) :
    ProtectedBlock a r es block :=
  guard data (List.all_eq_true.mp ok _ seen)

theorem password {name token word : String} {binding : SignerAccess.Binding}
    {login : ProfileGuard.Login} {raw part view : Bytes}
    (safe : ProtectedBlock a r es block)
    (profile : (name,binding) ∈ r) (auth : binding.basic = some login)
    (seed : token ∈ ResponseTokens.basicSeeds (codecs a.encoding) (some login))
    (form : word ∈ ResponseTokens.forms (codecs a.encoding) token) (nonempty : word ≠ "")
    (layer : raw ∈ layers (.json block)) (inside : List.IsInfix part raw) (read : Reading part view) :
    ¬ List.IsInfix (utf8 word) view :=
  (safe.1 _ _ profile).2 _ auth _ layer _ inside _ read _
    (ProfileGuard.covered_basic seed form nonempty)

theorem reject {name : String} {binding : SignerAccess.Binding} {user pass : String}
    (profile : (name,binding) ∈ r) (auth : binding.basic = some (user,pass))
    (nonempty : pass ≠ "") (seen : block ∈ sequences req outs)
    (leak : List.IsInfix (utf8 pass) block) : audit a r req outs = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have profiles := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok _ seen)).1
  have safe := ProfileGuard.protected_profile profiles (List.mem_map.mpr ⟨_,profile,rfl⟩)
  exact safe.2 _ auth block List.mem_cons_self _ (List.infix_refl _) _ .literal pass
    ⟨nonempty,pass,.password (user := user) rfl,.inl rfl⟩ leak

theorem fewer {ys : List Bytes}
    (ok : audit a r req outs = true) (sub : ∀ b ∈ ys, b ∈ outs) :
    audit a r req ys = true := by
  obtain ⟨first,each⟩ := checked.mp ok
  exact checked.mpr ⟨first,fun _ mem => each _ (sub _ mem)⟩

end SoraSwap.ProfileExposure
