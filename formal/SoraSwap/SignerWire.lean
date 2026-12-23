/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedApproval
import SoraSwap.SignerSpelling
import SoraSwap.DetachedSigning

/-! The shared Torii proxy screens each rendered field against the private
token on the selected binding. Derive the protected seed from that token,
including its trimmed and inline forms. Inputs here are the actual Python
serializations, URL decoding and response text encodings. -/
namespace SoraSwap.SignerWire

open Privacy (Bytes)
open ResponseTokens (Codecs)
open ClientEcho.Projection (signerKey original)
open CurlRelease (Reading)
open CurlRelease.Projection (codecs)
open SigningKeys.Projection (parse)
open SigningBoundary (Seed)

def credentials (s : String) : ClientEcho.Credentials :=
  ⟨some s, none, []⟩

def check (c : Codecs) (secret : Option String) (raw : Bytes) :=
  match secret with
  | none => true
  | some s => s.isEmpty || SeedApproval.guard (codecs c) (credentials s) raw

def Bound (s : String) (key : Seed) :=
  ∃ t, InlineKey.normalize (signerKey s) = some t ∧ parse .secret t = some key

def Safe (c : Codecs) (s : String) (key : Seed) (raw : Bytes) : Prop :=
  raw.length ≤ ClientEcho.Projection.maximum ∧
  ∀ part view, List.IsPrefix part raw → Reading part view →
    (∀ word, ClientEcho.Covered (codecs c) (credentials s) word →
      ¬ List.IsInfix (ClientEcho.utf8 word) view) ∧
    CurlRelease.Hidden key view ∧ PrivateRecordPrivacy.Excludes key view ∧
    (∀ word, SignerSpelling.Spelling key word → ¬ List.IsInfix word view) ∧
    SeedScreen.Hidden key view

variable {c : Codecs} {s token : String} {key : Seed} {raw : Bytes}

theorem enrolled (bound : Bound s key) :
    s ≠ "" ∧ ∃ t, ClientEcho.Seed (codecs c) (credentials s) t ∧ parse .secret t = some key := by
  obtain ⟨t,norm,parsed⟩ := bound
  have nonempty : s ≠ "" := by
    rintro rfl
    change none = some t at norm
    contradiction
  have mem : signerKey s ∈ original (codecs c) (credentials s) := by
    simp [original, credentials, norm]
  exact ⟨nonempty,t,.normalized mem norm,parsed⟩

theorem configured {left right : List Char}
    (before : ∀ ch ∈ left, AccessLog.Projection.space ch = true)
    (after : ∀ ch ∈ right, AccessLog.Projection.space ch = true)
    (parsed : parse .secret token = some key) :
    Bound (String.ofList (left ++ token.toList ++ right)) key := by
  exact ⟨token,by rw [ClientEcho.trim_signer before after parsed]; exact InlineKey.direct parsed,parsed⟩

theorem direct (parsed : parse .secret token = some key) : Bound token key := by
  simpa using configured (left := []) (right := []) (by simp) (by simp) parsed

theorem passes (bound : Bound s key) :
    check c (some s) raw = true ↔
    ∀ part, List.IsPrefix part raw →
      SeedScreen.passed (codecs c) (credentials s) [(true,part)] = true := by
  simp [check, (enrolled (c := c) bound).1, SeedApproval.prefixes]

theorem protects (bound : Bound s key) (ok : check c (some s) raw = true) :
    Safe c s key raw := by
  obtain ⟨_,t,sel,parsed⟩ := enrolled (c := c) bound
  have tested := (passes bound).mp ok
  have scanned (part : Bytes) (pre : List.IsPrefix part raw) :
      ClientEcho.Projection.passed (codecs c) (credentials s) [(true,part)] = true :=
    (SeedApproval.checked.mp (tested part pre)).1
  have guarded (part : Bytes) (pre : List.IsPrefix part raw) :
      CurlRelease.Guarded c (credentials s) part := by
    simpa using (CurlRelease.scan (scanned part pre)).2
  refine ⟨(guarded raw (List.prefix_refl _)).1, ?_⟩
  intro part view pre how
  obtain ⟨tokens,seeds⟩ := (guarded part pre).2 view how
  have safe : SeedEcho.Safe key part ∧ SeedEcho.Safe key (OutputEscapes.decode part) := by
    simpa using ClientEcho.signing_seed (scanned part pre) sel parsed
  have file : PrivateRecordPrivacy.Excludes key view := by
    cases how with
    | literal => exact PrivateRecordPrivacy.excluded safe.1
    | decoded => exact PrivateRecordPrivacy.excluded safe.2
    | quoted hit enc =>
      exact PrivateRecordPrivacy.substream (PrivateRecordPrivacy.excluded safe.2)
        (OutputEscapes.quoted enc _ hit)
  have screen : SeedScreen.Screened key part := by
    simpa using SeedScreen.selectedKey (tested part pre) sel parsed
  exact ⟨tokens,seeds t sel key parsed,file,
    SignerSpelling.excludes_iff.mp (SignerSpelling.reading (PrivateRecordPrivacy.text_safe safe) how),
    SeedScreen.hidden (SeedScreen.reading screen how)⟩

/-- "basic" holds the credentials joined with a colon before Base64.
These fields have independent decoders. We make no concatenation claim. -/
structure Destination where
  url : Bytes
  unquoted : Bytes
  formDecoded : Bytes
  accept : Bytes
  basic : Option Bytes

def fields (d : Destination) :=
  [d.url,d.unquoted,d.formDecoded,d.accept] ++ d.basic.toList

def route (c : Codecs) (secret : Option String) (d : Destination)
    (payload : Option Bytes) (body : Option Bytes) :=
  (fields d).all (check c secret) &&
    payload.all (check c secret) && body.all (check c secret)

variable {d : Destination} {payload body : Option Bytes}

theorem routed {secret : Option String} :
    route c secret d payload body = true ↔
      ∀ b ∈ fields d ++ payload.toList ++ body.toList, check c secret b = true := by
  simp [route,List.all_eq_true,Option.all_eq_true, or_imp, forall_and, and_assoc]

theorem outgoing (bound : Bound s key)
    (ok : route c (some s) d payload body = true) :
    ∀ b ∈ fields d ++ payload.toList ++ body.toList, Safe c s key b := by
  exact fun b mem => protects bound (routed.mp ok b mem)

/-- The same gate controls both successful responses and HTTP errors.
These bytes are from the strings the application would release. -/
structure Reply where
  status : Nat
  text : Bytes
  mime : Option Bytes

def release (c : Codecs) (secret : Option String) (r : Reply) :=
  if check c secret r.text && check c secret (r.mime.getD []) then some r else none

theorem released {secret : Option String} {r out : Reply} :
    release c secret r = some out ↔
      check c secret r.text = true ∧ check c secret (r.mime.getD []) = true ∧ out = r := by
  unfold release
  split <;> simp_all <;> exact eq_comm

theorem incoming {r out : Reply} (bound : Bound s key)
    (ok : release c (some s) r = some out) :
    out = r ∧ Safe c s key out.text ∧ ∀ v, out.mime = some v → Safe c s key v := by
  obtain ⟨a,b,rfl⟩ := released.mp ok
  refine ⟨rfl, protects bound a, fun v eq => protects bound ?_⟩
  simpa [eq] using b

open SigningResult.Projection (RunTool)
open RequestSigning.Projection (Target Headers build message)

def authenticate (c : Codecs) (d : Destination) (snapshot : Bytes) (sha : Bytes → Bytes)
    (tool : RunTool) (network secret pub : String) (t : Target) :=
  if route c (some secret) d (some snapshot) (some t.body) then
    (build sha tool network secret pub t).map (fun h => (t.body,h))
  else none

variable {sha blake : Bytes → Bytes} {http tx : RunTool} {network pub : String}
    {snapshot sent : Bytes} {t : Target} {h : Headers}

theorem authenticated :
    authenticate c d snapshot sha http network s pub t = some (sent,h) ↔
      route c (some s) d (some snapshot) (some t.body) = true ∧
      build sha http network s pub t = some h ∧ sent = t.body := by
  unfold authenticate
  split
  · rename_i ok
    simp [ok,Option.map_eq_some_iff]
    grind
  · rename_i no
    simp [no]

theorem canonical (ok : authenticate c d snapshot sha http network s pub t = some (sent,h)) :
    sent = t.body ∧ ∃ sk msg, parse .secret s = some sk ∧
      message sha network {t with body := sent} = some msg ∧
      (∀ b ∈ fields d, Safe c s sk b) ∧ Safe c s sk snapshot ∧ Safe c s sk sent := by
  obtain ⟨routeOK, made, rfl⟩ := authenticated.mp ok
  obtain ⟨msg,sk,_,_,_,_,_,framed,parsed,_⟩ := RequestSigning.build_iff.mp made
  have safe := outgoing (direct parsed) routeOK
  exact ⟨rfl,sk,msg,parsed,framed,fun b mem => safe _ (by simp [mem]),
    safe _ (by simp),safe _ (by simp)⟩

open DetachedSigning.Projection (prepare Call parts target Wire submit)

/-- Check the original payload on entry, then the post-intent snapshot
before the inner signature. The proxy checks the assembled body again
before authenticating it. Other rejecting gates are projected out. -/
def detached (c : Codecs) (d : Destination) (initial : Bytes)
    (blake sha : Bytes → Bytes) (json : Submission.Fields → Bytes)
    (tx http : RunTool) (i : Call) : Option Wire := do
  if !(check c (some i.secret) initial) then none else
  let (_, signing) ← prepare blake i.payload64 i.message64
  if !(check c (some i.secret) (json i.original)) then none else
  let sig ← (SigningKeys.Projection.sign SignatureEncoding.codec tx
    "detached transaction signing" i.secret (some i.pub) signing).toOption
  let data := Submission.assemble (parts i sig)
  let (sent, headers) ← authenticate c d (json data) sha http i.network i.secret i.pub
    (target i (json data))
  return ⟨data, sent, headers⟩

variable {json : Submission.Fields → Bytes} {i : Call} {w : Wire} {initial : Bytes}

theorem detached_iff :
    detached c d initial blake sha json tx http i = some w ↔
      check c (some i.secret) initial = true ∧
      check c (some i.secret) (json i.original) = true ∧
      submit blake sha json tx http i = some w ∧
      route c (some i.secret) d (some w.body) (some w.body) = true := by
  unfold detached submit
  constructor
  · intro ok
    split at ok
    · contradiction
    rename_i a
    obtain ⟨⟨bs,inner⟩,prepared,more⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at more
    split at more
    · cases more
    rename_i b
    obtain ⟨sig,result,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨sent,headers⟩,gate,done⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨screen,made,rfl⟩ := authenticated.mp gate
    cases Option.some.inj done
    exact ⟨by simpa using a,by simpa using b,Option.bind_eq_some_iff.mpr
      ⟨_,prepared,Option.bind_eq_some_iff.mpr ⟨_,result,
        Option.bind_eq_some_iff.mpr ⟨_,made,rfl⟩⟩⟩,screen⟩
  · rintro ⟨a,b,ok,screen⟩
    obtain ⟨⟨bs,inner⟩,prepared,more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨sig,result,rest⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨headers,made,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    simp only [a,b,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    refine Option.bind_eq_some_iff.mpr ⟨_,prepared,Option.bind_eq_some_iff.mpr ⟨_,result,?_⟩⟩
    exact Option.bind_eq_some_iff.mpr ⟨(_,headers),authenticated.mpr ⟨screen,made,rfl⟩,rfl⟩

theorem linked (ok : detached c d initial blake sha json tx http i = some w) :
    ∃ sk pk bs inner outer keyHex sig,
      DetachedSigning.Linked blake sha json tx http i w sk pk bs inner outer keyHex sig ∧
      Safe c i.secret sk initial ∧ Safe c i.secret sk (json i.original) ∧
      Safe c i.secret sk w.body ∧ ∀ b ∈ fields d, Safe c i.secret sk b := by
  obtain ⟨first,second,signed,checked⟩ := detached_iff.mp ok
  obtain ⟨sk,pk,bs,inner,outer,keyHex,sig,link⟩ := DetachedSigning.linked signed
  have bound := direct link.secret
  have safe := outgoing bound checked
  exact ⟨sk,pk,bs,inner,outer,keyHex,sig,link,protects bound first,protects bound second,
    safe _ (by simp),fun _ mem => safe _ (by simp [mem])⟩

theorem disclosures {c' : Codecs} {d' : Destination} {initial' : Bytes}
    {blake' sha' : Bytes → Bytes} {tx' http' : RunTool} {j : Call} {v : Wire}
    (left : detached c d initial blake sha json tx http i = some w)
    (right : detached c' d' initial' blake' sha' json tx' http' j = some v)
    (same : DetachedSigning.visible i = DetachedSigning.visible j) :
    w = v ↔ DetachedSigning.signatures w = DetachedSigning.signatures v := by
  exact DetachedSigning.wire_iff (detached_iff.mp left).2.2.1 (detached_iff.mp right).2.2.1 same

end SoraSwap.SignerWire
