/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CurlPlan

/-!
Validation of the protected curl client's Basic credentials. Start with
a decoded TOML value and the URL parser's lowercase scheme and hostname.
Assume faithful parsing, including URL rejection before these projections,
and accurate delivery of the inspected line to curl and to the scanner.
No network or TLS result is required for the prelaunch theorem.
-/
namespace SoraSwap.CurlCredentials

open ResponseTokens (Auth Codecs)
open ClientOutput (Encoders Public Secret)
open ClientEcho (Credentials utf8)
open CurlBinding.Projection (auth base64 saved directive descriptor read)
open CurlPlan (Part Fresh Safe)
open CurlPlan.Projection (accepted target split stage)
open CurlRelease (Capture)
open CurlRelease.Projection (files release)
open PublicKeyRole.Publication (publish)
open Privacy (Bytes)

namespace Projection

/-- A decoded value in the Basic table. Collapse all nonstrings. -/
inductive Field where
  | text (value : String)
  | other
  deriving DecidableEq

inductive Basic where
  | absent
  | invalid
  | table (fields : List (String × Field))
  deriving DecidableEq

def clean (value : String) :=
  !value.isEmpty && value.toList.all fun c => decide (32 ≤ c.toNat ∧ c.toNat ≠ 127)

/-- A TOML table has unique keys. The exact two-key test admits either
    insertion order. Only the first colon delimits the login. -/
def validate (scheme : String) : Basic → Option Auth
  | .absent => some none
  | .invalid => none
  | .table fields =>
    let names := fields.map Prod.fst
    if names == ["web_login","password"] || names == ["password","web_login"] then
      match fields.lookup "web_login", fields.lookup "password" with
      | some (.text login), some (.text password) =>
        if clean login && clean password && !login.contains ':' && scheme == "https" then
          some (some (login,password))
        else none
      | _,_ => none
    else none

/-- Components after a successful split and port access. Both callers
    reject whitespace and backslashes before splitting. A configuration
    URL also passes the nonempty string and ASCII control checks. -/
structure Parsed where
  scheme : String
  host : String
  port : Option Nat
  userinfo : Bool
  query : Bool
  fragment : Bool

def authority (config : Bool) (u : Parsed) :=
  let host := if config then
    String.ofList (u.host.toList.reverse.dropWhile (· == '.')).reverse
    else u.host
  let literal := if host.contains ':' then "[" ++ host ++ "]" else host
  let standard := if u.scheme == "https" then 443 else 80
  match u.port with
  | some n => if n == standard then literal else literal ++ ":" ++ n.repr
  | none => literal

def origin (config : Bool) (u : Parsed) : Option String :=
  if (u.scheme == "http" || u.scheme == "https") && !u.host.isEmpty &&
      !u.userinfo && !(config && (u.query || u.fragment)) then
    some (u.scheme ++ "://" ++ authority config u)
  else none

def request (parse : String → Option Parsed) (v : String) :=
  (parse v).bind (origin false)

end Projection

open Projection

def Clean (s : String) : Prop :=
  s ≠ "" ∧ ∀ c ∈ s.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127

variable {s scheme login password : String} {source : Basic} {sent : Auth}
  {config scan : Parsed} {second : Basic}

theorem clean_iff : clean s = true ↔ Clean s := by
  simp [clean,Clean,List.all_eq_true]

theorem anonymous : validate scheme source = some none ↔ source = .absent := by
  cases source with
  | absent | invalid => simp [validate]
  | table fields =>
    simp only [validate]
    split
    · split
      · split <;> simp
      · simp
    · simp

theorem table_iff {fields : List (String × Field)} :
    validate scheme (.table fields) = some (some (login,password)) ↔
    (fields.map Prod.fst = ["web_login","password"] ∨
      fields.map Prod.fst = ["password","web_login"]) ∧
    fields.lookup "web_login" = some (.text login) ∧
    fields.lookup "password" = some (.text password) ∧
    Clean login ∧ Clean password ∧ ':' ∉ login.toList ∧ scheme = "https" := by
  simp only [validate,Bool.or_eq_true,beq_iff_eq]
  split
  · rename_i names
    rw [and_iff_right names]
    split
    · split <;> simp_all [clean_iff] <;> grind
    · grind
  · rename_i missing
    exact iff_of_false (by simp) fun h => missing h.1

theorem validated (ok : validate scheme source = some (some (login,password))) :
    Clean login ∧ Clean password ∧ ':' ∉ login.toList ∧ scheme = "https" := by
  cases source with
  | absent | invalid => simp [validate] at ok
  | table fields => exact (table_iff.mp ok).2.2.2

theorem valid (ok : validate scheme source = some sent) : CurlBinding.Valid sent := by
  match sent with
  | none => trivial
  | some (u,p) =>
    obtain ⟨user,pass,colon,_⟩ := validated ok
    exact ⟨user.1,pass.1,colon⟩

theorem authenticated (ok : validate scheme source = some sent) (used : sent ≠ none) :
    scheme = "https" := by
  match sent with
  | none => contradiction
  | some (u,p) => exact (validated ok).2.2.2

variable {parse : String → Option Parsed} {v configured line : String}

theorem origin_iff {which : Bool} {u : Parsed} :
    origin which u = some configured ↔
      (u.scheme = "http" ∨ u.scheme = "https") ∧ u.host ≠ "" ∧ u.userinfo = false ∧
      (which = true → u.query = false ∧ u.fragment = false) ∧
      configured = u.scheme ++ "://" ++ authority which u := by
  cases which <;> simp [origin,and_assoc] <;> grind

/-- Equality of the two rendered origins rules out an HTTP target even
    when the hosts or ports have several possible source spellings. -/
theorem secure (https : config.scheme = "https")
    (first : origin true config = some configured)
    (same : request parse v = some configured) :
    ∃ u, parse v = some u ∧ u.scheme = "https" ∧ u.userinfo = false ∧
      authority false u = authority true config := by
  obtain ⟨u,parsed,requested⟩ := Option.bind_eq_some_iff.mp same
  obtain ⟨scheme,_,noUser,_,right⟩ := origin_iff.mp requested
  have eq := right.symm.trans (origin_iff.mp first).2.2.2.2
  rw [https] at eq
  rcases scheme with http | secure
  · rw [http] at eq
    have tags := congrArg (fun s => s.toList.take 5) eq
    simp [String.toList_append,List.take] at tags
  · rw [secure] at eq
    refine ⟨u,parsed,secure,noUser,?_⟩
    simpa using eq

variable {strip : String → String} {enc : Encoders} {p : Public} {s : Secret}
  {args paths : List String} {out : List Part}

/-- Even before parsing any curl options, an admitted Basic table
    yields a nonempty directive. This selects the protected branch
    independently of the public environment label. -/
theorem protected_line
    (original : validate config.scheme source = some (auth p s))
    (present : source ≠ .absent)
    (pub : publish strip { enc with base64 := base64 } p s .curl = some [configured,line]) :
    auth p s = some (s.login,s.password) ∧ Clean s.login ∧ Clean s.password ∧
    ':' ∉ s.login.toList ∧ config.scheme = "https" ∧
    saved line = directive (some (s.login,s.password)) ∧ saved line ≠ "" := by
  have sent : auth p s = some (s.login,s.password) := by
    unfold auth at *
    split at original
    · exact ite_eq_left (by assumption)
    · exact (present (anonymous.mp original)).elim
  rw [sent] at original
  obtain ⟨login,password,colon,https⟩ := validated original
  have header := (CurlBinding.published pub).2.2
  rw [sent] at header
  refine ⟨sent,login,password,colon,https,header,?_⟩
  rw [header]
  intro h
  have first := congrArg (fun s => s.toList.head?) h
  simp [directive] at first

/-- Once staged, the request has precisely one HTTPS target at the
    configured authority. The proof uses no launch or response result. -/
theorem prelaunch
    (original : validate config.scheme source = some (auth p s))
    (present : source ≠ .absent)
    (address : origin true config = some (p.inputs.field "origin"))
    (pub : publish strip { enc with base64 := base64 } p s .curl = some [configured,line])
    (allow : accepted (request parse) configured (split args) = true)
    (built : stage (split args) paths = some out) (fresh : Fresh paths) :
    auth p s = some (s.login,s.password) ∧ Clean s.login ∧ Clean s.password ∧
    ':' ∉ s.login.toList ∧ config.scheme = "https" ∧
    saved line = directive (some (s.login,s.password)) ∧ saved line ≠ "" ∧
    (∀ part ∈ out, Safe part) ∧
    ∃ url u, out.filterMap target = [url] ∧ parse url = some u ∧
      u.scheme = "https" ∧ u.userinfo = false ∧ authority false u = authority true config := by
  obtain ⟨sent,login,password,colon,https,header,nonempty⟩ :=
    protected_line original present pub
  obtain ⟨_,⟨url,only,hit⟩,_,_,safe⟩ := CurlPlan.protected_request pub allow built fresh
  obtain ⟨u,parsed,scheme,user,eq⟩ := secure https address hit
  exact ⟨sent,login,password,colon,https,header,nonempty,safe,url,u,only,parsed,scheme,user,eq⟩

structure Bound (config scan : Parsed) (sent scanner : Auth) (c : Codecs)
    (x : Capture) (result : List Bytes) : Prop where
  matched : sent = scanner
  https : sent ≠ none → config.scheme = "https" ∧ scan.scheme = "https"
  whole : CurlBinding.Protected c sent (files x)
  captured : ∀ f ∈ files x, CurlBinding.Protected c sent [f]
  released : ∀ bs ∈ result, CurlBinding.Protected c sent [(true,bs)]

variable {c : Codecs} {k : Credentials} {x : Capture} {result : List Bytes}
  {curlOK fanoutOK : Bool}

/-- The scan reloads the config. Equality of the Basic credentials is
    derived on release even when the two config reads are independent. -/
theorem bound (original : validate config.scheme source = some sent)
    (later : validate scan.scheme second = some k.login)
    (ok : release c k (read k.login (some (descriptor sent))) x curlOK fanoutOK = some result) :
    Bound config scan sent k.login c x result := by
  obtain ⟨same,whole,each,delivered⟩ := CurlRelease.sent_auth (valid original) (valid later) ok
  refine ⟨same,?_,whole,each,delivered⟩
  intro used
  exact ⟨authenticated original used,authenticated later (same ▸ used)⟩

theorem changed (original : validate config.scheme source = some sent)
    (later : validate scan.scheme second = some k.login) (different : sent ≠ k.login) :
    release c k (read k.login (some (descriptor sent))) x curlOK fanoutOK = none := by
  cases h : release c k (read k.login (some (descriptor sent))) x curlOK fanoutOK with
  | none => rfl
  | some out => exact (different (bound original later h).matched).elim

/-- Follow the inspected line to the second read. The original password
    is protected on each scan, including supported quoted readings. -/
theorem password_safe (original : validate config.scheme source = some (auth p s))
    (present : source ≠ .absent)
    (pub : publish strip { enc with base64 := base64 } p s .curl = some [configured,line])
    (later : validate scan.scheme second = some k.login)
    (ok : release c k (read k.login (some (utf8 (saved line) ++ [10]))) x curlOK fanoutOK =
      some result) :
    k.login = some (s.login,s.password) ∧ config.scheme = "https" ∧ scan.scheme = "https" ∧
    CurlBinding.Guarded (files x) s.password ∧
    (∀ f ∈ files x, CurlBinding.Guarded [f] s.password) ∧
    ∀ bs ∈ result, CurlBinding.Guarded [(true,bs)] s.password := by
  obtain ⟨sent,_,_,_,_,header,_⟩ := protected_line original present pub
  rw [sent] at original
  rw [header] at ok
  have report := bound (c := c) (x := x) (curlOK := curlOK) (fanoutOK := fanoutOK)
    (result := result) original later ok
  have schemes := report.https (by simp)
  have protectedPassword {fs : List CurlRelease.File}
      (safe : CurlBinding.Protected c (some (s.login,s.password)) fs) :
      CurlBinding.Guarded fs s.password :=
    (safe.2.2 _ (by simp [ResponseTokens.basicSeeds])).1
  exact ⟨report.matched.symm,schemes.1,schemes.2,protectedPassword report.whole,
    fun _ hit => protectedPassword (report.captured _ hit),
    fun _ hit => protectedPassword (report.released _ hit)⟩

end SoraSwap.CurlCredentials
