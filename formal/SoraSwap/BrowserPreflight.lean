/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.NestedDisclosure

/-!
Authenticated outbound requests *before* the estimated browser call
reaches the transaction signer. The simulation loop discloses the call
arguments even if a later response or local validation fails. See
BROWSER_PREFLIGHT.md for the exact channels and correspondence.
-/
namespace SoraSwap.BrowserPreflight

open CallBudget (Target Code Reply cap window candidate grow estimate)
open SigningFiles (Bytes)
open BodyCodec (quote unquote framed Text scan step splitFields)
open NestedDisclosure (Lower request decoded Copied)
open Privacy (SafeRequest reject request_accepted_iff)

structure Intent where
  authority : String
  target : Target
  payload : Option String
  deriving DecidableEq

inductive Phase where
  | simulation (gas : Nat)
  | preparation (gas created : Nat)
  deriving DecidableEq

def simPath : Bytes := "/v1/contracts/call/simulate".toUTF8.data.toList

def path : Phase → Bytes
  | .simulation _ => simPath
  | .preparation .. => Submission.callPath

def fee (gas : Nat) : String :=
  "{\"payer\":\"authority\",\"value\":{\"charge_limits\":[],\"gas_limit\":" ++ toString gas ++ "}}"

def draft (i : Intent) (gas created : Nat) : Submission.Fields
  | "authority" => some i.authority
  | "contract_address" => some i.target.address
  | "entrypoint" => some i.target.entrypoint
  | "payload" => i.payload
  | "creation_time_ms" => some (toString created)
  | "transaction_ttl_ms" => some (toString window)
  | "fee_payment" => some (fee gas)
  | _ => none

def parts (i : Intent) (gas : Nat) : List (String × String) :=
  [("authority",i.authority), ("contract_address",i.target.address),
   ("entrypoint",i.target.entrypoint), ("gas_limit",toString gas)] ++
  (i.payload.map fun text => ("payload",text)).toList

def fields (i : Intent) : Phase → Submission.Fields
  | .simulation gas => fun k => (parts i gas).lookup k
  | .preparation gas created => draft i gas created

/-- The extra simulation field gas_limit is a number. The submission
    codec deliberately has a different schema. -/
def raw (name : String) := name == "gas_limit" || name == "payload"

def member (p : String × String) :=
  quote p.1 ++ ':' :: (if raw p.1 then p.2.toList else quote p.2)

def render (ps : List (String × String)) : Text :=
  [','].intercalate (ps.map member) ++ ['}']

def simulation (i : Intent) (gas : Nat) : Bytes :=
  (String.ofList ('{' :: render (parts i gas))).toUTF8.data.toList

def body (i : Intent) : Phase → Bytes
  | .simulation gas => simulation i gas
  | .preparation gas created => BodyCodec.encode (draft i gas created)

def recover (text : Text) : String × String :=
  let (name,code) := NestedDisclosure.readPair text
  (name,if raw name then String.ofList code else unquote code)

def readSimulation (bs : Bytes) : Submission.Fields :=
  let text := (String.fromUTF8? ⟨bs.toArray⟩).getD ""
  let xs := (splitFields (.outside 0) [] text.toList.tail).map recover
  fun k => xs.lookup k

def read (route : Bytes) (bs : Bytes) :=
  if route = simPath then readSimulation bs else BodyCodec.decode bs

def Framed (i : Intent) : Prop := ∀ s, i.payload = some s → framed s

private theorem scan_append (m : BodyCodec.Mode) (xs ys : Text) :
    scan m (xs ++ ys) = (scan m xs).bind (fun n => scan n ys) := by
  induction xs generalizing m with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.cons_append, scan]
    cases step c m <;> simp [ih]

theorem fee_framed (gas : Nat) : framed (fee gas) := by
  have digits (n : Nat) : scan (.outside 2) (Nat.toDigits 10 n) = some (.outside 2) := by
    have clean : ∀ d : Fin 10,
        scan (.outside 2) [d.val.digitChar] = some (.outside 2) := by decide
    induction n using Nat.strongRecOn with
    | ind n ih =>
      rw [Nat.toDigits_eq_ite (by decide)]
      split
      · rename_i lt
        exact clean ⟨n, lt⟩
      · rw [scan_append, ih (n/10) (by omega)]
        exact clean ⟨n % 10, by omega⟩
  have start : scan (.outside 0)
      "{\"payer\":\"authority\",\"value\":{\"charge_limits\":[],\"gas_limit\":".toList =
        some (.outside 2) := by decide
  simp only [framed,fee,String.toList_append,List.append_assoc,scan_append,start,
    Option.bind_some,Nat.toString_eq_repr,Nat.toList_repr,digits]
  simp
  rfl

variable {i : Intent} {gas created : Nat}

theorem valid_draft (f : Framed i) : BodyCodec.Valid (draft i gas created) := by
  intro k s hs
  unfold draft at hs
  split at hs
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,fun _ => f _ hs⟩
  · cases hs
    exact ⟨by decide,fun _ => BodyCodec.framed_nat _⟩
  · cases hs
    exact ⟨by decide,fun _ => BodyCodec.framed_nat _⟩
  · cases hs
    exact ⟨by decide,fun _ => fee_framed _⟩
  · contradiction

private theorem scan_split {m n : BodyCodec.Mode} {xs : Text} (h : scan m xs = some n)
    (acc tail : Text) :
    splitFields m acc (xs ++ tail) = splitFields n (xs.reverse ++ acc) tail := by
  induction xs generalizing m acc with
  | nil => simp [scan] at h; simp [h]
  | cons c cs ih =>
    rw [scan] at h
    obtain ⟨q, next, rest⟩ := Option.bind_eq_some_iff.mp h
    simp [splitFields, next, ih rest]

private theorem parse (ps : List (String × String))
    (ok : ∀ p ∈ ps, raw p.1 → framed p.2) :
    (splitFields (.outside 0) [] (render ps)).map recover = ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have left : recover (member p) = p := by
      simp only [member,recover,NestedDisclosure.read_pair]
      split <;> simp [BodyCodec.unquote_quote]
    have nonempty : member p ≠ [] := by simp [member,quote]
    have scanned : scan (.outside 0) (member p) = some (.outside 0) := by
      rw [member,scan_append,BodyCodec.scan_quote]
      change scan (.outside 0) (if raw p.1 then p.2.toList else quote p.2) = _
      split
      · rename_i plain
        have found := ok p List.mem_cons_self plain
        simp [framed] at found
        exact found.2
      · exact BodyCodec.scan_quote ..
    have rest := ih fun q mem => ok q (List.mem_cons_of_mem _ mem)
    cases ps with
    | nil =>
      rw [render,List.map_singleton,List.intercalate_singleton,scan_split scanned,List.append_nil]
      simp [splitFields,step,nonempty,left]
    | cons b bs =>
      have more : render (p :: b :: bs) = member p ++ ',' :: render (b :: bs) := by
        simp [render,List.intercalate_cons_cons]
      rw [more,scan_split scanned,List.append_nil]
      simp [splitFields,step,nonempty,left,rest]

theorem reads (f : Framed i) (phase : Phase) :
    read (path phase) (body i phase) = fields i phase := by
  cases phase with
  | preparation gas created =>
    rw [read, path, ite_eq_right (show Submission.callPath ≠ simPath by decide)]
    exact BodyCodec.round_trip (valid_draft f)
  | simulation gas =>
    have ok : ∀ p ∈ parts i gas, raw p.1 → framed p.2 := by
      intro p mem plain
      cases eq : i.payload with
      | none =>
        simp [parts,eq] at mem
        rcases mem with rfl | rfl | rfl | rfl
        · contradiction
        · contradiction
        · contradiction
        · exact BodyCodec.framed_nat gas
      | some value =>
        simp [parts,eq] at mem
        rcases mem with rfl | rfl | rfl | rfl | rfl
        · contradiction
        · contradiction
        · contradiction
        · exact BodyCodec.framed_nat gas
        · exact f value eq
    have utf8 (s : String) : String.fromUTF8? ⟨s.toUTF8.data.toList.toArray⟩ = some s := by
      simp [String.fromUTF8?]
      exact s.isValidUTF8
    simp only [read,path,body,ite_true,readSimulation,simulation,utf8,Option.getD_some,
      String.toList_ofList,List.tail_cons,parse _ ok,fields]

/-- Each attempted POST has already disclosed its body if its reply is
    missing, malformed or rejected. The empty suffix stands for that next
    failure. Responses beyond a stopping decision are ignored. -/
def retries (target : Target) (code : Code) (created : Nat) : Nat → List Reply → List Phase
  | limit, [] => [.simulation limit]
  | limit, r :: rs =>
    .simulation limit ::
    if r.target = target ∧ r.limit = limit ∧ r.code = code then
      match r.used with
      | none => if limit = cap then [] else retries target code created (grow limit) rs
      | some used =>
        if 0 < used ∧ used ≤ limit then [.preparation limit created] else []
    else []

def phases (target : Target) (created : Nat) : List Reply → List Phase
  | [] => [.simulation cap]
  | r :: tail =>
    .simulation cap ::
    match r.used with
    | none => []
    | some used =>
      if r.target = target ∧ r.limit = cap ∧ 0 < used ∧ used ≤ cap then
        if candidate used = cap then [.preparation cap created]
        else retries target r.code created (candidate used) tail
      else []

variable {target : Target} {code : Code} {rs : List Reply}

private theorem retry_ok {limit : Nat}
    (ok : CallBudget.quote target code limit rs = some gas) :
    retries target code created limit rs =
      rs.map (fun r => Phase.simulation r.limit) ++ [.preparation gas created] := by
  induction rs generalizing limit with
  | nil => contradiction
  | cons r rs ih =>
    simp only [CallBudget.quote] at ok
    split at ok
    · rename_i valid
      rw [retries,ite_eq_left valid,List.map_cons,List.cons_append,valid.2.1]
      split at ok
      · rename_i noneSeen
        split at ok
        · contradiction
        · rename_i growAgain
          rw [noneSeen,ite_eq_right growAgain,ih ok]
      · rename_i used seen
        split at ok
        · rename_i enough
          obtain ⟨positive,bound,rfl⟩ := enough
          cases ok
          simp [seen,positive,bound]
        · contradiction
    · contradiction

theorem phases_ok (ok : estimate target rs = some (code,gas)) (created : Nat) :
    phases target created rs =
      rs.map (fun r => Phase.simulation r.limit) ++ [.preparation gas created] := by
  cases rs with
  | nil => contradiction
  | cons r rs =>
    cases used : r.used with
    | none => simp [estimate,used] at ok
    | some spent =>
      simp only [estimate,used] at ok
      split at ok
      · rename_i valid
        simp only [phases,used,ite_eq_left valid,List.map_cons,List.cons_append]
        rw [valid.2.1]
        split at ok
        · rename_i max
          split at ok
          · rename_i empty
            cases ok
            rw [empty,ite_eq_left max]
            rfl
          · contradiction
        · rename_i next
          obtain ⟨l,matchCode,same⟩ := Option.map_eq_some_iff.mp ok
          cases same
          rw [ite_eq_right next,retry_ok matchCode]
      · contradiction

private theorem retry_requires {limit : Nat}
    (attempt : Phase.preparation gas created ∈ retries target code created limit rs) :
    ∃ seen rest, rs = seen ++ rest ∧ CallBudget.quote target code limit seen = some gas := by
  induction rs generalizing limit with
  | nil => simp [retries] at attempt
  | cons r rs ih =>
    rw [retries,List.mem_cons] at attempt
    obtain (_ | attempt) := attempt
    · contradiction
    split at attempt
    · rename_i valid
      cases used : r.used with
      | none =>
        simp only [used] at attempt
        split at attempt
        · contradiction
        · rename_i smaller
          obtain ⟨seen,rest,eq,ok⟩ := ih attempt
          refine ⟨r :: seen,rest,by simp [eq],?_⟩
          simp only [CallBudget.quote,ite_eq_left valid,used,ite_eq_right smaller,ok]
      | some u =>
        simp only [used] at attempt
        split at attempt
        · rename_i enough
          have same : gas = limit := by simpa using attempt
          refine ⟨[r],rs,rfl,?_⟩
          simp [CallBudget.quote,valid,used,enough,same]
        · contradiction
    · contradiction

/-- Reaching preparation requires a successful estimate over the exact
    consumed prefix. Extra replies after a stopping decision are irrelevant. -/
theorem preparation_requires
    (attempt : Phase.preparation gas created ∈ phases target created rs) :
    ∃ seen rest code, rs = seen ++ rest ∧ estimate target seen = some (code,gas) := by
  cases rs with
  | nil => simp [phases] at attempt
  | cons r rs =>
    simp [phases] at attempt
    cases used : r.used with
    | none => simp [used] at attempt
    | some u =>
      simp only [used] at attempt
      split at attempt
      · rename_i valid
        split at attempt
        · rename_i full
          have same : gas = cap := by simpa using attempt
          refine ⟨[r],rs,r.code,rfl,?_⟩
          simp [estimate,used,valid,full,same]
        · rename_i smaller
          obtain ⟨seen,rest,eq,ok⟩ := retry_requires attempt
          refine ⟨r :: seen,rest,r.code,by simp [eq],?_⟩
          simp only [estimate,used,ite_eq_left valid,ite_eq_right smaller,ok,Option.map_some]
      · contradiction

/-- Bound the traffic even when the last request returns no useful reply. -/
private theorem retry_bound {limit n : Nat}
    (lo : CallBudget.floorAfter n ≤ limit) (hi : limit ≤ cap) (depth : n ≤ 16)
    (created : Nat) (rs : List Reply) :
    (retries target code created limit rs).length + n ≤ 18 := by
  induction rs generalizing n limit with
  | nil => simp [retries]; omega
  | cons r rs ih =>
    simp only [retries,List.length_cons]
    split
    · split
      · split
        · simp; omega
        · rename_i below
          have d : n+1 ≤ 16 := by
            have ne : n ≠ 16 := by
              intro eq
              rw [eq,CallBudget.floor_cap] at lo
              omega
            omega
          have next := ih (n := n+1) (CallBudget.next_floor lo)
            (show grow limit ≤ cap from Nat.min_le_left _ _) d
          omega
      · split <;> simp <;> omega
    · simp; omega

theorem bounded (target : Target) (created : Nat) (rs : List Reply) :
    (phases target created rs).length ≤ 19 := by
  cases rs with
  | nil => simp [phases]
  | cons r rs =>
    simp only [phases,List.length_cons]
    split
    · decide
    · rename_i used _
      split
      · rename_i valid
        split
        · simp
        · have bound := CallBudget.budget used valid.2.2.2
          have next := retry_bound (target := target) (code := r.code) (n := 0)
            bound.1 bound.2.2 (by decide) created rs
          omega
      · decide

abbrev Packet := Bytes × Bytes

def packet (i : Intent) (p : Phase) : Packet := (path p,body i p)

def observe (x : Packet) : Intent :=
  let f := read x.1 x.2
  ⟨(f "authority").getD "",⟨(f "contract_address").getD "",(f "entrypoint").getD ""⟩,f "payload"⟩

theorem visible (f : Framed i) (p : Phase) : observe (packet i p) = i := by
  simp only [observe,packet,reads f]
  cases p with
  | preparation => rfl
  | simulation =>
    cases i with
    | mk account destination payload => cases payload <;> rfl

theorem distinguish {j : Intent} (x : Framed i) (y : Framed j) (p t : Phase)
    (same : packet i p = packet j t) : i = j :=
  (visible x p).symm.trans ((congrArg observe same).trans (visible y t))

def keys := ["authority","contract_address","entrypoint","payload","gas_limit",
  "fee_payment","creation_time_ms","transaction_ttl_ms"]

theorem schema (i : Intent) (p : Phase) {k s : String} (found : fields i p k = some s) :
    k ∈ keys := by
  cases p with
  | preparation =>
    simp only [fields,draft] at found
    split at found <;> first | contradiction | decide
  | simulation gas =>
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
    have hit : (k,s) ∈ parts i gas := by rw [eq]; simp
    cases h : i.payload <;> simp [parts,h] at hit <;> simp [keys] <;> grind

theorem outside (f : Framed i) (p : Phase) (k : String) (miss : k ∉ keys) :
    read (path p) (body i p) k = none := by
  rw [reads f]
  cases h : fields i p k with
  | none => rfl
  | some s => exact False.elim (miss (schema i p h))

/-- Outgoing bodies after initial browser routing, authorization and
    argument checks. The explicit credential gate precedes the loop. -/
def traffic (lower : Lower) (original : NestedDisclosure.Fields) (i : Intent)
    (created : Nat) (rs : List Reply) : List Packet :=
  if reject (request lower original) then []
  else (phases i.target created rs).map (packet i)

variable {lower : Lower} {original : NestedDisclosure.Fields} {depth : Nat} {x : Packet}

theorem blocked (i : Intent) (created : Nat) (rs : List Reply) {key : String} {v : Privacy.Tree}
    (sensitive : key ∈ Privacy.Source.requestKeys)
    (member : NestedDisclosure.Occurs key v (request lower original))
    (nonblank : ¬ (v = .null ∨ v = .text "")) :
    traffic lower original i created rs = [] := by
  unfold traffic
  split
  · rfl
  · rename_i admitted
    exact False.elim (nonblank (NestedDisclosure.no_value ((request_accepted_iff _).mp
      (Bool.eq_false_iff.mpr admitted)) sensitive member))

structure Protected (lower : Lower) (depth : Nat) (i : Intent) (x : Packet) : Prop where
  intent : observe x = i
  noCredential : ∀ k, BodyCodec.normalizedName k ∈ Privacy.Source.requestKeys →
    read x.1 x.2 k = none
  noTransaction : ∀ k ∈ ["signature_b64","public_key_hex","transaction_payload_b64"],
    read x.1 x.2 k = none
  safe : SafeRequest (decoded lower depth (read x.1 x.2 "payload"))

/-- This result applies even to a send whose upstream response is lost.
    Only the canonical HTTP signature is released at this stage. -/
theorem protected_packet (copy : Copied lower depth original i.payload)
    (sent : x ∈ traffic lower original i created rs) : Protected lower depth i x := by
  unfold traffic at sent
  split at sent
  · contradiction
  rename_i allowed
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp sent
  have f : Framed i := NestedDisclosure.copied_framed copy
  have clear : ∀ k ∈ keys, BodyCodec.normalizedName k ∉ Privacy.Source.requestKeys := by decide
  have reserved : ∀ k ∈ ["signature_b64","public_key_hex","transaction_payload_b64"], k ∉ keys :=
    by decide
  refine ⟨visible f p,fun k h => outside f p k (fun mem => clear k mem h),
    fun k hk => outside f p k (reserved k hk),?_⟩
  have payload : read (packet i p).1 (packet i p).2 "payload" = i.payload :=
    congrArg Intent.payload (visible f p)
  rw [payload,← request_accepted_iff,NestedDisclosure.copied_verdict copy]
  exact (request_accepted_iff _).mpr (NestedDisclosure.selected_safe
    ((request_accepted_iff _).mp (Bool.eq_false_iff.mpr allowed)))

/-- Any nonempty prefix of this traffic already reveals the entire intent,
    even if preparation and submission are never reached. -/
theorem first (admitted : SafeRequest (request lower original))
    (copy : Copied lower depth original i.payload) (created : Nat) (rs : List Reply) :
    (traffic lower original i created rs).head? = some (packet i (.simulation cap)) ∧
    observe (packet i (.simulation cap)) = i ∧
    (traffic lower original i created rs).length ≤ 19 := by
  have ok := (request_accepted_iff _).mpr admitted
  simp only [traffic,ok,Bool.false_eq_true,ite_false,List.length_map]
  exact ⟨by cases rs <;> rfl, visible (NestedDisclosure.copied_framed copy) _,
    bounded i.target created rs⟩

/-! Tie every authenticated packet in the preflight to the same
    canonical signing model as the transaction submission. -/

open SignedCalls (Context Other)
open RequestSigning.Projection (Network Headers)
open SigningResult.Projection (RunTool)

def targetOf (x : Packet) (timestamp : Nat) (nonce : Bytes) : RequestSigning.Projection.Target :=
  ⟨Submission.post,x.1,[],x.2,timestamp,nonce⟩

structure Auth (c : Context) (i : Intent) (x : Packet) where
  scope : Privacy.Scope
  reached : Privacy.reachesHTTP scope i.authority
  network : Network
  parsed : RequestSigning.Projection.network scope.network = some network
  tool : RunTool
  secret : String
  pub : String
  bound : SigningKeys.Projection.parse .secret secret = some c.sk
  controller : SigningKeys.Projection.parse .verification pub = some c.pk
  timestamp : Nat
  nonce : Bytes
  printable : ∀ b ∈ nonce, 33 ≤ b.toNat ∧ b.toNat ≤ 126
  headers : Headers
  built : RequestSigning.Projection.build c.sha tool scope.network secret pub
    (targetOf x timestamp nonce) = some headers

variable {c : Context}

def Auth.req (s : Auth c i x) :=
  RequestSigning.Projection.request s.network (targetOf x s.timestamp s.nonce)

theorem clean_path (sent : x ∈ traffic lower original i created rs) : 10 ∉ x.1 := by
  unfold traffic at sent
  split at sent
  · contradiction
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp sent
  cases p <;> simp only [packet,path] <;> decide

/-- Supply the exclusion required by SignedCalls on actual emitted
    preparation bodies, independently of the transaction signer. -/
def other (codec : BodyCodec.Codec c) (s : Auth c i x)
    (copy : Copied lower depth original i.payload)
    (sent : x ∈ traffic lower original i created rs) : Other c where
  req := ⟨s.req,s.network.size,clean_path sent,s.printable⟩
  scope := s.scope
  outbound := i.authority
  reached := s.reached
  excluded := by
    intro same
    have no := (protected_packet copy sent).noTransaction "signature_b64" (by decide)
    change x.1 = Submission.callPath at same
    rw [read,same,ite_eq_right (show Submission.callPath ≠ simPath by decide)] at no
    rw [codec.fields]
    exact no

def publicHeaders (pk : SigningBoundary.Seed) (signature : String) (stamp : Nat)
    (nonce : Bytes) : Headers :=
  ⟨RequestSigning.Projection.account (SigningKeys.digits false pk.val),
    SignatureEncoding.encode pk.val,signature,CanonicalRequest.decimal stamp,nonce⟩

/-- Each modeled preflight release uses the canonical request for these
    exact bytes. Reconstruct all five account headers using just the public
    key, HTTP signature, timestamp and nonce. -/
theorem authenticated (s : Auth c i x) (copy : Copied lower depth original i.payload)
    (sent : x ∈ traffic lower original i created rs) :
    Protected lower depth i x ∧ i.authority = s.scope.account ∧
    CanonicalRequest.Valid s.req ∧
    DetachedSigning.Attested s.tool c.sk c.pk (CanonicalRequest.signed c.sha s.req)
      s.headers.signature ∧
    s.headers = publicHeaders c.pk s.headers.signature s.timestamp s.nonce := by
  obtain ⟨msg,sk,pk,raw,err,out,status,eq,secret,pub,left,len,right,_,headers⟩ :=
    RequestSigning.build_iff.mp s.built
  rw [s.bound] at secret
  rw [s.controller] at pub
  simp only [RequestSigning.Projection.message,s.parsed,Option.map_some,Option.some.injEq] at eq
  cases secret
  cases pub
  subst msg
  refine ⟨protected_packet copy sent,((Privacy.http_binding ..).mp s.reached).2.2,
    ⟨s.network.size,clean_path sent,s.printable⟩,?_,?_⟩
  · rw [headers]
    exact ⟨raw,err,out,status,left,SignatureEncoding.candidate_iff.mpr ⟨len,rfl⟩,right⟩
  · rw [headers]
    rfl

/-- With public inputs fixed, changing private key text or subprocess
    output can affect modeled headers only via the released signature.
    Success and the public verification key are explicit conditions. -/
theorem headers_iff {otherContext : Context} (s : Auth c i x) (t : Auth otherContext i x)
    (copy : Copied lower depth original i.payload)
    (sent : x ∈ traffic lower original i created rs)
    (pk : c.pk = otherContext.pk) (time : s.timestamp = t.timestamp) (nonce : s.nonce = t.nonce) :
    s.headers = t.headers ↔ s.headers.signature = t.headers.signature := by
  constructor
  · exact congrArg Headers.signature
  · intro same
    exact (authenticated s copy sent).2.2.2.2.trans
      (by rw [pk,time,nonce,same]; exact (authenticated t copy sent).2.2.2.2.symm)

def intention (d : BrowserSubmission.Delivery c) : Intent :=
  ⟨d.prep.raw.initialAccount,d.prep.target,d.prep.payload⟩

/-- For a delivered estimated call the reconstructed simulation loop
    reaches a preparation with precisely the original fields fed to
    detached signing. The fee projection is an input of BrowserSubmission. -/
theorem delivered (d : BrowserSubmission.Delivery c)
    (writer : d.input.writeFee ⟨"authority",d.prep.stable.gas,[]⟩ = fee d.prep.stable.gas) :
    phases d.prep.target d.prep.created d.prep.replies =
      d.prep.replies.map (fun r => Phase.simulation r.limit) ++
        [.preparation d.prep.stable.gas d.prep.created] ∧
    body (intention d) (.preparation d.prep.stable.gas d.prep.created) =
      BodyCodec.encode d.input.original := by
  obtain ⟨_,ev⟩ := d.sent.evidence
  have ok := (BrowserSubmission.bound ev).estimate
  refine ⟨phases_ok ok _,?_⟩
  have gas : d.prep.gas = d.prep.stable.gas := by
    simp [BrowserSubmission.Preparation.gas,ok]
  have same : draft (intention d) d.prep.stable.gas d.prep.created = d.input.original := by
    funext k
    unfold draft BrowserSubmission.Input.original
    split <;> try rfl
    change some (fee d.prep.stable.gas) =
      some (d.input.writeFee ⟨"authority",d.prep.gas,[]⟩)
    rw [gas,writer]
    split <;> first | contradiction | rfl
  exact congrArg BodyCodec.encode same

end SoraSwap.BrowserPreflight
