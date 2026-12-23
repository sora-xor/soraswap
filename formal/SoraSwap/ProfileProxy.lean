/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ProfileGuard
import SoraSwap.ProfileEvents

/-! Local guards on the fields presented for release. The Torii origin
check, serialization and request signing are separate. Only the selected
Basic pair is a private input to the Authorization header. -/
namespace SoraSwap.ProfileProxy

open Privacy (Bytes)
open ProfileGuard
open ClientEcho (utf8)
open SignerAccess (Binding)
open ResponseTokens (Auth Codecs)
open CurlRelease.Projection (codecs)

def joined (pair : Login) := pair.1 ++ ":" ++ pair.2

def authorization (c : Codecs) (a : Auth) :=
  a.map fun pair => "Basic " ++ (codecs c).base64 (joined pair)

def inputs (url accept : String) (body : Option Bytes) :=
  (SignerAccess.views url).map Field.plain ++ [.plain (utf8 accept)] ++ body.toList.map Field.json

def allow (c : Codecs) (ps : List Binding) (a : Auth) (fields : List Field) :=
  fields.all (publicField c ps a) &&
    a.all (fun pair => signing c ps (.plain (utf8 (joined pair))))

def forward (c : Codecs) (r : Registry) (env url accept : String) (body : Option Bytes) :=
  let active := resolve r env
  if allow c (active :: members r) active.basic (inputs url accept body)
  then some (url,accept,body,authorization c active.basic) else none

variable {c : Codecs} {ps qs : List Binding} {a : Auth} {fields : List Field}
    {p : Binding} {pair : Login} {r : Registry} {env other url accept s : String}
    {body : Option Bytes} {f : Field} {key : SigningBoundary.Seed}
    {out : String × String × Option Bytes × Option String}

theorem allowed : allow c ps a fields = true ↔
    (∀ field ∈ fields, publicField c ps a field = true) ∧
    ∀ pair, a = some pair → signing c ps (.plain (utf8 (joined pair))) = true := by
  simp [allow,Option.all_eq_true]

theorem forwarded : forward c r env url accept body = some out ↔
    allow c (resolve r env :: members r) (resolve r env).basic (inputs url accept body) = true ∧
    out = (url,accept,body,authorization c (resolve r env).basic) := by
  unfold forward
  dsimp only
  split <;> simp_all <;> exact eq_comm

theorem unbound (noneSelected : r.lookup env = none)
    (sent : forward c r env url accept body = some out) : out = (url,accept,body,none) := by
  rw [(forwarded.mp sent).2,resolve,noneSelected]
  rfl

theorem selected_header (sent : forward c r env url accept body = some out)
    {header : String} (used : out.2.2.2 = some header) :
    ∃ p pair, r.lookup env = some p ∧ p.basic = some pair ∧
      header = "Basic " ++ (codecs c).base64 (joined pair) := by
  rw [(forwarded.mp sent).2] at used
  simp only [authorization,resolve] at used
  cases sel : r.lookup env with
  | none => simp [sel] at used
  | some b =>
    simp only [sel,Option.getD_some,Option.map_eq_some_iff] at used
    obtain ⟨login,pick,eq⟩ := used
    exact ⟨b,login,rfl,pick,eq.symm⟩

theorem more_profiles (more : ∀ b ∈ ps, b ∈ qs) (ok : allow c qs a fields = true) :
    allow c ps a fields = true := by
  obtain ⟨visible,privateOK⟩ := allowed.mp ok
  refine allowed.mpr ⟨fun _ m => ProfileGuard.extend more (visible _ m),?_⟩
  intro login sel
  apply List.all_eq_true.mpr
  intro secret present
  obtain ⟨ne,b,mem,eq⟩ := key_iff.mp present
  exact List.all_eq_true.mp (privateOK _ sel) _ (key_iff.mpr ⟨ne,b,more b mem,eq⟩)

theorem no_substitution {larger : Registry}
    (more : ∀ e ∈ r, e ∈ larger) (agree : larger.lookup env = r.lookup env)
    (sent : forward c larger env url accept body = some out) :
    forward c r env url accept body = some out := by
  have eq : resolve larger env = resolve r env := by rw [resolve,resolve,agree]
  rw [forwarded,eq] at sent
  refine forwarded.mpr ⟨more_profiles ?_ sent.1,sent.2⟩
  intro b m
  rcases List.mem_cons.mp m with e|present
  · exact List.mem_cons.mpr (.inl e)
  · obtain ⟨source,reg,hit⟩ := List.mem_map.mp present
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨source,more _ reg,hit⟩))

theorem request (sent : forward c r env url accept body = some out) (reg : (other,p) ∈ r)
    (field : f ∈ inputs url accept body) : Safe c p f :=
  all_environments ((allowed.mp (forwarded.mp sent).1).1 f field) reg

theorem private_input (sent : forward c r env url accept body = some out)
    (selected : (resolve r env).basic = some pair) (reg : (other,p) ∈ r)
    (secret : p.secret = some s) (bound : SignerWire.Bound s key) :
    Hidden key (.plain (utf8 (joined pair))) :=
  key_hidden ((allowed.mp (forwarded.mp sent).1).2 _ selected)
    (List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,reg,rfl⟩))) secret bound

theorem post_fields {b : Bytes} : f ∈ inputs url accept (some b) ↔
    f = .plain (utf8 url) ∨ f = .plain (SignerAccess.unquote (utf8 url)) ∨
    f = .plain (SignerAccess.unquote ((utf8 url).map fun x => if x = 43 then 32 else x)) ∨
    f = .plain (utf8 accept) ∨ f = .json b := by
  simp [inputs,SignerAccess.views]

-- JSON delivery also covers catalogs, local failures and request echoes.
-- Inspect exactly the encoded value given to the writer. It is possible
-- for the upstream operation to have completed even if delivery fails.
def deliver (c : Codecs) (ps : List Binding) (status : Nat) (encoded : Bytes) :=
  if ps.all (fun b => publicField c [b] none (.json encoded)) then
    (status,encoded) else (502,[])

def parserError (status : Nat) (_message _detail : String) : Nat × Bytes := (status,[])

theorem parser_text (status : Nat) (msg detail otherMsg otherDetail : String) :
    parserError status msg detail = parserError status otherMsg otherDetail ∧
    (parserError status msg detail).2 = [] := by
  exact ⟨rfl,rfl⟩

variable {status : Nat} {encoded : Bytes}

theorem delivered :
    deliver c ps status encoded =
      if publicField c ps none (.json encoded) then (status,encoded) else (502,[]) := by
  rw [deliver,per_binding]

theorem nonempty (shown : (deliver c ps status encoded).2 ≠ []) (mem : p ∈ ps) :
    deliver c ps status encoded = (status,encoded) ∧ Safe c p (.json encoded) := by
  rw [delivered] at shown ⊢
  split
  · exact ⟨rfl,protected_profile (by assumption) mem⟩
  · simp_all

theorem local_block {user pass : String} {part view b : Bytes} (mem : p ∈ ps)
    (login : p.basic = some (user,pass)) (ne : pass ≠ "")
    (layer : b ∈ layers (.json encoded)) (piece : List.IsInfix part b)
    (read : CurlRelease.Reading part view) (found : List.IsInfix (utf8 pass) view) :
    deliver c ps status encoded = (502,[]) := by
  rw [delivered,password_blocked mem login ne layer piece read found]
  rfl

def stream (c : Codecs) (r : Registry) (env : String) (rows : List SignerEvents.Read) :=
  let ps := resolve r env :: members r
  ProfileEvents.relay c (keys ps) (logins ps none) rows

theorem all_readers (rows : List SignerEvents.Read) :
    stream c r env rows = ProfileEvents.relay c (keys (members r)) (logins (members r) none) rows :=
  ProfileEvents.extensional (fun _ => resolved_keys) (fun _ => resolved_logins) c rows

theorem stream_safe (reg : (other,p) ∈ r) (rows : List SignerEvents.Read) :
    let out := stream c r env rows
    List.IsPrefix out.sent out.offered ∧
    (∀ pair, p.basic = some pair →
      EventStream.Clean (EventStream.Projection.secrets c (some pair)) out.sent ∧
      EventStream.Clean (EventStream.Projection.secrets c (some pair)) (OutputEscapes.decode out.offered)) ∧
    ∀ s, p.secret = some s → ∀ k, SignerWire.Bound s k → ∀ x, List.IsInfix x out.sent →
      SignerEvents.Safe k x ∧ ∀ v, CurlRelease.Reading x v → SeedScreen.Hidden k v := by
  rw [all_readers]
  have mem : p ∈ members r := List.mem_map.mpr ⟨_,reg,rfl⟩
  obtain ⟨pre,basic,secret⟩ := ProfileEvents.protectedStream c (keys (members r))
    (logins (members r) none) rows
  refine ⟨pre,fun _ auth => basic _ (login_iff.mpr (.inr ⟨p,mem,auth⟩)),?_⟩
  intro token pick sk bound
  exact secret token (key_iff.mpr ⟨(SignerWire.enrolled (c := c) bound).1,p,mem,pick⟩) sk bound

end SoraSwap.ProfileProxy
