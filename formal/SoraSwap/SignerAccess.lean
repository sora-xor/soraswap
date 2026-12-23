/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerWire

/-! Apply the credential decision to the complete formatted stderr line.
The registry may include idle signers and Basic-only configurations. URL
decoding works on bytes, so percent escapes can carry invalid UTF-8. -/
namespace SoraSwap.SignerAccess

open Privacy (Bytes)
open SigningBoundary (Seed)
open ResponseTokens (Codecs Auth)
open ClientEcho (utf8 Credentials)
open CurlRelease (Reading)
open CurlRelease.Projection (codecs)
open AccessLog (Request record)
open AccessLog.Projection (Host Field)
open OutputEscapes (digit)

def unquote : Bytes → Bytes
  | [] => []
  | 37 :: a :: b :: rest =>
    match digit a, digit b with
    | some hi, some lo => (16*hi + lo).toUInt8 :: unquote rest
    | _, _ => 37 :: unquote (a :: b :: rest)
  | a :: rest => a :: unquote rest

def views (line : String) :=
  let raw := utf8 line
  [raw,unquote raw,unquote (raw.map fun b => if b = 43 then 32 else b)]

structure Binding where
  secret : Option String
  basic : Auth

def inventory (p : Binding) : Credentials :=
  ⟨p.secret,p.basic,[]⟩

def write (c : Codecs) (profiles : List Binding) (line : String) :=
  if decide ((utf8 line).length ≤ ClientEcho.Projection.maximum) &&
    profiles.all (fun p => (views line).all (SeedApproval.guard (codecs c) (inventory p)))
  then some line else none

def emit (c : Codecs) (profiles : List Binding) (h : Host) (r : Request) :=
  write c profiles (record h r)

variable {c : Codecs} {profiles : List Binding} {p : Binding} {line out s : String} {key : Seed}
    {raw part view : Bytes} {h : Host} {r : Request}

theorem accepted :
    write c profiles line = some out ↔
      (utf8 line).length ≤ ClientEcho.Projection.maximum ∧
      (∀ p ∈ profiles, ∀ bs ∈ views line, SeedApproval.guard (codecs c) (inventory p) bs = true) ∧
      out = line := by
  unfold write
  split
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    exact ⟨fun h => ⟨ok.1,ok.2,(Option.some.inj h).symm⟩,fun h => congrArg some h.2.2.symm⟩
  · rename_i no
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at no
    simp only [reduceCtorEq,false_iff]
    exact fun a => no ⟨a.1,a.2.1⟩

theorem masked (valid : AccessLog.WellFormed r)
    (change : Field → String) (edit : String → String)
    (encoded : ∀ f ∈ r.fields, AccessLog.Projection.sensitive (AccessLog.Projection.decode h f.key) →
      ∀ ch ∈ (change f).toList, AccessLog.Projection.inValue ch) :
    emit c profiles h (AccessLog.revise h change edit r) = emit c profiles h r := by
  exact congrArg (write c profiles) (AccessLog.classified valid change edit encoded)

theorem inspected (ok : write c profiles line = some out) (member : p ∈ profiles)
    (chosen : raw ∈ views out) (pre : List.IsPrefix part raw) :
    SeedScreen.passed (codecs c) (inventory p) [(true,part)] = true := by
  obtain ⟨_,each,rfl⟩ := accepted.mp ok
  exact SeedApproval.prefixes.mp (each _ member _ chosen) _ pre

theorem hidden (ok : write c profiles line = some out) (member : p ∈ profiles)
    (chosen : raw ∈ views out) (pre : List.IsPrefix part raw) (seen : Reading part view) :
    (∀ token, ClientEcho.Covered (codecs c) (inventory p) token →
      ¬ List.IsInfix (utf8 token) view) ∧
    (∀ token, ClientEcho.Seed (codecs c) (inventory p) token → ∀ k,
      SigningKeys.Projection.parse .secret token = some k →
      CurlRelease.Hidden k view ∧ SeedScreen.Hidden k view) := by
  have scan := inspected ok member chosen pre
  have guard : CurlRelease.Guarded c (inventory p) part := by
    simpa using (CurlRelease.scan (SeedApproval.checked.mp scan).1).2
  obtain ⟨tokens,seeds⟩ := guard.2 view seen
  refine ⟨tokens,fun token sel k parsed => ⟨seeds token sel k parsed,?_⟩⟩
  have screen : SeedScreen.Screened k part := by
    simpa using SeedScreen.selectedKey scan sel parsed
  intro wire msg
  exact SeedScreen.hidden (SeedScreen.reading screen seen)

theorem signer (ok : write c profiles line = some out) (member : p ∈ profiles)
    (source : p.secret = some s) (keyed : SignerWire.Bound s key)
    (chosen : raw ∈ views out) (pre : List.IsPrefix part raw) (seen : Reading part view) :
    CurlRelease.Hidden key view ∧ SeedScreen.Hidden key view := by
  obtain ⟨t,norm,parsed⟩ := keyed
  have mem : ClientEcho.Projection.signerKey s ∈
      ClientEcho.Projection.original (codecs c) (inventory p) := by
    simp [ClientEcho.Projection.original, inventory, source, norm]
  exact (hidden ok member chosen pre seen).2 t (.normalized mem norm) _ parsed

theorem basic {user password : String}
    (ok : write c profiles line = some out) (member : p ∈ profiles)
    (source : p.basic = some (user,password)) (nonempty : password ≠ "")
    (chosen : raw ∈ views out) (pre : List.IsPrefix part raw) (seen : Reading part view) :
    ¬ List.IsInfix (utf8 password) view := by
  exact (hidden ok member chosen pre seen).1 _ ⟨nonempty,_,.password source,.inl rfl⟩

/-- A percent sign is never a hex digit. Even malformed input immediately
before an escaped secret cannot consume its opening marker. -/
theorem boundary (left right : Bytes) :
    unquote (left ++ 37 :: right) = unquote left ++ unquote (37 :: right) := by
  induction left using unquote.induct with
  | case1 => rfl
  | case2 a b rest hi lo first second ih =>
    simp only [List.cons_append,unquote,first,second,ih]
  | case3 a b rest bad ih =>
    simp only [List.cons_append,unquote]
    exact congrArg (List.cons 37) ih
  | case4 a rest other ih =>
    by_cases marker : a = 37
    · subst a
      cases rest with
      | nil =>
        cases right with
        | nil => rfl
        | cons t ts => rfl
      | cons b bs =>
        cases bs with
        | nil =>
          rw [List.cons_append,List.cons_append,List.nil_append,unquote]
          rw [show digit 37 = none by decide]
          cases digit b <;> exact congrArg (List.cons 37) ih
        | cons => grind
    · rw [List.cons_append,unquote,unquote]
      all_goals simp [marker,ih]

inductive Escaped : Bytes → Bytes → Prop where
  | nil : Escaped [] []
  | step {a b hi lo xs ys} : digit a = some hi → digit b = some lo → Escaped xs ys →
      Escaped (37 :: a :: b :: xs) ((16*hi + lo).toUInt8 :: ys)

theorem restored {wire bs : Bytes} (encoded : Escaped wire bs) (tail : Bytes) :
    unquote (wire ++ tail) = bs ++ unquote tail := by
  induction encoded with
  | nil => rfl
  | step first second _ ih =>
    simp only [List.cons_append,unquote,first,second,ih]

theorem contained {wire bs : Bytes} (encoded : Escaped wire bs) (inside : List.IsInfix wire raw) :
    List.IsInfix bs (unquote raw) := by
  obtain ⟨left,right,rfl⟩ := inside
  cases encoded with
  | nil => simp
  | step first second rest =>
    rw [List.append_assoc]
    have eq := restored (.step first second rest) right
    simp only [List.cons_append] at eq ⊢
    rw [boundary,eq]
    exact ⟨_,_,List.append_assoc ..⟩

theorem withheld {wire : Bytes} (member : p ∈ profiles)
    (source : p.secret = some s) (keyed : SignerWire.Bound s key)
    (encoded : Escaped wire key.val) (leak : List.IsInfix wire (utf8 line)) :
    write c profiles line = none := by
  cases result : write c profiles line with
  | none => rfl
  | some x =>
    obtain ⟨_,_,rfl⟩ := accepted.mp result
    have view : unquote (utf8 x) ∈ views x := by simp [views]
    have no := (signer result member source keyed view (List.prefix_refl _) .literal).1.1
    exact (no (contained encoded leak)).elim

theorem anonymous (size : (utf8 line).length ≤ ClientEcho.Projection.maximum) :
    write c [] line = some line := by
  exact accepted.mpr ⟨size,by simp,rfl⟩

theorem history {first second : List Request}
    (valid : ∀ r ∈ first, AccessLog.WellFormed r)
    (valid' : ∀ r ∈ second, AccessLog.WellFormed r)
    (same : first.map (AccessLog.view h) = second.map (AccessLog.view h)) :
    first.filterMap (emit c profiles h) = second.filterMap (emit c profiles h) := by
  have equal := AccessLog.history h first second valid valid' same
  have result := congrArg (List.filterMap (write c profiles)) equal
  simp only [List.filterMap_map,Function.comp_def] at result
  exact result

end SoraSwap.SignerAccess
