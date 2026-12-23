/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentFields
import SoraSwap.SignerAccess
import SoraSwap.PrincipalPrivacy

/-! The browser servers use one account for authentication and screen
public fields against every configured credential. A missing environment
binding has no authority, even though its fields still have to pass. -/
namespace SoraSwap.ProfileGuard

open Privacy (Bytes)
open SigningBoundary (Seed)
open SignerAccess (Binding)
open ResponseTokens (Codecs Auth)
open CurlRelease (Reading)
open CurlRelease.Projection (codecs)
open ClientEcho (Credentials utf8)
open OutputEscapes (decode)

abbrev Login := String × String
abbrev Registry := List (String × Binding)

def resolve (r : Registry) (env : String) : Binding :=
  (r.lookup env).getD ⟨none,none⟩

def members (r : Registry) := r.map Prod.snd

-- Repeated entries of the selected profile do not affect membership.
def keys (ps : List Binding) :=
  ((ps.filterMap Binding.secret).filter (· != "")).eraseDups

def logins (ps : List Binding) (supplied : Auth) :=
  (supplied.toList ++ ps.filterMap Binding.basic).eraseDups

variable {r : Registry} {env s t : String} {p : Binding} {ps qs : List Binding}
  {a : Auth} {pair : Login} {c : Codecs} {key : Seed} {k : Credentials}
  {raw part view : Bytes}

theorem selected : resolve r env ∈ members r ∨
    (resolve r env).secret = none ∧ (resolve r env).basic = none := by
  unfold resolve
  cases pick : r.lookup env with
  | none => exact .inr ⟨rfl,rfl⟩
  | some b =>
    obtain ⟨l,u,eq,_⟩ := List.lookup_eq_some_iff.mp pick
    exact .inl (List.mem_map.mpr ⟨(env,b),by simp [eq],rfl⟩)

theorem key_iff : s ∈ keys ps ↔ s ≠ "" ∧ ∃ p ∈ ps, p.secret = some s := by
  simp [keys,and_comm]

theorem login_iff : pair ∈ logins ps a ↔ a = some pair ∨ ∃ p ∈ ps, p.basic = some pair := by
  simp [logins]

theorem resolved_keys :
    s ∈ keys (resolve r env :: members r) ↔ s ∈ keys (members r) := by
  rw [key_iff,key_iff]
  rcases selected (r := r) (env := env) with mem|⟨empty,_⟩ <;> grind

theorem resolved_logins :
    pair ∈ logins (resolve r env :: members r) a ↔ pair ∈ logins (members r) a := by
  rw [login_iff,login_iff]
  rcases selected (r := r) (env := env) with mem|⟨_,empty⟩ <;> grind

theorem skip_duplicate (mem : p ∈ ps) :
    (s ∈ keys (p :: ps) ↔ s ∈ keys ps) ∧
    (pair ∈ logins (p :: ps) a ↔ pair ∈ logins ps a) := by
  simp only [key_iff,login_iff]
  grind

def password (pair : Login) : Credentials := ⟨none,some pair,[]⟩

inductive Field where
  | plain (raw : Bytes)
  | json (raw : Bytes)
  deriving DecidableEq

def layers : Field → List Bytes
  | .plain b => [b]
  | .json b => [b,decode b]

def inspect (c : Codecs) (k : Credentials) (f : Field) :=
  (layers f).all (FragmentGuard.check (codecs c) k)

def signing (c : Codecs) (ps : List Binding) (f : Field) :=
  (keys ps).all fun s => inspect c (SignerWire.credentials s) f

def publicField (c : Codecs) (ps : List Binding) (a : Auth) (f : Field) :=
  signing c ps f && (logins ps a).all (fun pair => inspect c (password pair) f)

variable {f : Field}

theorem checked : publicField c ps a f = true ↔
    (∀ s ∈ keys ps, inspect c (SignerWire.credentials s) f = true) ∧
    (∀ pair ∈ logins ps a, inspect c (password pair) f = true) := by
  simp [publicField,signing]

theorem resolution :
    publicField c (resolve r env :: members r) a f = publicField c (members r) a f := by
  rw [Bool.eq_iff_iff,checked,checked]
  simp only [resolved_keys,resolved_logins]

theorem extend (more : ∀ b ∈ ps, b ∈ qs) (ok : publicField c qs a f = true) :
    publicField c ps a f = true := by
  rw [checked] at *
  simp only [key_iff,login_iff] at *
  grind

def Clean (c : Codecs) (k : Credentials) (f : Field) :=
  ∀ b ∈ layers f, ∀ piece, List.IsInfix piece b → ∀ v, Reading piece v →
    ∀ word, ClientEcho.Covered (codecs c) k word → ¬ List.IsInfix (utf8 word) v

def Hidden (key : Seed) (f : Field) :=
  ∀ b ∈ layers f, ∀ piece, List.IsInfix piece b → ∀ v, Reading piece v →
    PrincipalPrivacy.Hidden key v

theorem clean (ok : inspect c k f = true) : Clean c k f := by
  intro b layer piece sub v read
  exact ((FragmentGuard.protectedPart (List.all_eq_true.mp ok b layer) sub).1.2 v read).1

theorem key_hidden (ok : signing c ps f = true) (mem : p ∈ ps) (secret : p.secret = some s)
    (bound : SignerWire.Bound s key) : Hidden key f := by
  have has := key_iff.mpr ⟨(SignerWire.enrolled (c := c) bound).1,p,mem,secret⟩
  have scanned := List.all_eq_true.mp ok s has
  intro b layer piece sub v read
  have safe := FragmentGuard.signer bound (List.all_eq_true.mp scanned b layer) sub
  exact (safe.2 piece v (List.prefix_refl _) read).2

theorem key_text (ok : signing c ps f = true) (mem : p ∈ ps) (secret : p.secret = some s)
    (nonempty : s ≠ "") : Clean c (SignerWire.credentials s) f := by
  exact clean (List.all_eq_true.mp ok s (key_iff.mpr ⟨nonempty,p,mem,secret⟩))

theorem login_safe (ok : publicField c ps a f = true)
    (source : a = some pair ∨ ∃ p ∈ ps, p.basic = some pair) : Clean c (password pair) f :=
  clean ((checked.mp ok).2 pair (login_iff.mpr source))

theorem covered_basic {token : String}
    (present : token ∈ ResponseTokens.basicSeeds (codecs c) (some pair))
    (form : t ∈ ResponseTokens.forms (codecs c) token) (nonempty : t ≠ "") :
    ClientEcho.Covered (codecs c) (password pair) t := by
  obtain ⟨u,pwd⟩ := pair
  refine ⟨nonempty,token,?_,by simpa [ResponseTokens.forms] using form⟩
  simp [ResponseTokens.basicSeeds] at present
  rcases present with rfl|rfl|rfl|rfl
  · exact .password (user := u) rfl
  · exact .joined rfl
  · exact .encoded rfl
  · exact .header rfl

def Safe (c : Codecs) (p : Binding) (f : Field) :=
  (∀ s, p.secret = some s → (s ≠ "" → Clean c (SignerWire.credentials s) f) ∧
    ∀ key, SignerWire.Bound s key → Hidden key f) ∧
  ∀ pair, p.basic = some pair → Clean c (password pair) f

theorem protected_profile (ok : publicField c ps a f = true) (mem : p ∈ ps) : Safe c p f := by
  have signingOK := (Bool.and_eq_true_iff.mp ok).1
  exact ⟨fun _ h => ⟨key_text signingOK mem h,fun _ bound => key_hidden signingOK mem h bound⟩,
    fun _ h => login_safe ok (.inr ⟨p,mem,h⟩)⟩

theorem all_environments {other : String}
    (ok : publicField c (resolve r env :: members r) a f = true)
    (registered : (other,p) ∈ r) : Safe c p f := by
  rw [resolution] at ok
  exact protected_profile ok (List.mem_map.mpr ⟨_,registered,rfl⟩)

theorem json_iff : inspect c k (.json raw) = FragmentFields.json c k raw := by
  simp [inspect,layers,FragmentFields.json]

theorem per_binding :
    publicField c ps none f = ps.all (fun b => publicField c [b] none f) := by
  rw [Bool.eq_iff_iff]
  simp only [checked,List.all_eq_true,key_iff,login_iff,List.mem_singleton]
  grind

theorem no_profiles : publicField c [] none f = true := by rfl

theorem wire (ok : signing c ps f = true) (mem : p ∈ ps) (layer : raw ∈ layers f) :
    SignerWire.check c p.secret raw = true := by
  unfold SignerWire.check
  cases eq : p.secret with
  | none => rfl
  | some secret =>
    by_cases empty : secret = ""
    · simp [empty]
    · have chosen := key_iff.mpr ⟨empty,p,mem,eq⟩
      exact Bool.or_eq_true_iff.mpr (.inr
        (FragmentGuard.original (List.all_eq_true.mp (List.all_eq_true.mp ok secret chosen) raw layer)))

theorem blocked (mem : p ∈ ps) (secret : p.secret = some s) (ne : s ≠ "")
    (atLayer : raw ∈ layers f) (sub : List.IsInfix part raw) (read : Reading part view)
    (found : List.IsInfix (utf8 s) view) : publicField c ps a f = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact ((protected_profile ok mem).1 s secret).1 ne _ atLayer _ sub _ read _
    ⟨ne,s,.key rfl ne,.inl rfl⟩ found

theorem password_blocked {user pass : String} (mem : p ∈ ps)
    (login : p.basic = some (user,pass)) (ne : pass ≠ "")
    (atLayer : raw ∈ layers f) (sub : List.IsInfix part raw) (read : Reading part view)
    (found : List.IsInfix (utf8 pass) view) : publicField c ps a f = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  exact (protected_profile ok mem).2 _ login _ atLayer _ sub _ read _
    ⟨ne,pass,.password (user := user) rfl,.inl rfl⟩ found

end SoraSwap.ProfileGuard
