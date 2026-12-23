/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.InlineKey
import SoraSwap.SignerDiagnostics
import SoraSwap.ClientOutput
import SoraSwap.SeedEcho

/-!
Role separation before treating a client field as public. Other account
schemes remain available to the CLI. The Python strip operation is an
explicit input, as are the already selected config and successful host
checks. The field check precedes serialization. The publication check
additionally covers the actual rendered metadata string.
-/
namespace SoraSwap.PublicKeyRole
open SigningKeys SigningKeys.Projection SigningBoundary
open ClientOutput

namespace Projection

inductive Field where
  | absent | other | text (raw : String)

def fold (c : Char) : Nat :=
  if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then c.toNat + 32 else c.toNat

def window (n : Nat) (accept : List Char → Bool) : List Char → Bool
  | [] => false
  | c :: cs => accept ((c :: cs).take n) || window n accept cs

def tagged := window 70 fun xs => (parse .secret (String.ofList xs)).isSome

def pair (xs : List Char) :=
  xs.take 6 == "802640".toList && xs.length == 134 &&
  (xs.drop 6).all fun c => decide (('0' ≤ c ∧ c ≤ '9') ∨ ('A' ≤ c ∧ c ≤ 'F') ∨ ('a' ≤ c ∧ c ≤ 'f'))

def taggedPair := window 134 pair

def guardsSeed (secret key : String) :=
  (InlineKey.normalize secret).all fun token =>
    !decide (List.IsInfix ((token.toList.drop 6).map fold) (key.toList.map fold)) &&
    SeedEcho.Projection.clean [token] key.toUTF8.data.toList

def allowed (strip : String → String) (secret : String) : Field → Bool
  | .absent => true
  | .other => false
  | .text key =>
    key.toList.all (fun c => decide (32 ≤ c.toNat ∧ c.toNat ≠ 127)) &&
    !tagged key.toList &&
    (secret == "" || strip key != secret) &&
    !taggedPair key.toList && guardsSeed secret key

inductive Sink where
  | metadata | treasury | converter (tool network key : String)

def candidate (p : Public) : Sink → String
  | .metadata => p.inputs.field "account.get('public_key')"
  | .treasury => p.treasuryPublic
  | .converter _ _ key => key

def release (strip : String → String) (e : Encoders) (p : Public) (s : Secret)
    (dest : Sink) : Option (List String) :=
  if allowed strip (strip s.configKey) (.text (candidate p dest)) then
    some (match dest with
      | .metadata => lines e p s .metadata
      | .treasury => lines e p s .treasuryRead
      | .converter tool network key => SignerDiagnostics.Projection.command tool network key)
  else none

def shellArgs (config network key : String) : Option (List String) :=
  if key = "" then none else
    some ["--config", config, "--output-format", "text", "tools", "address", "convert",
      "--network-prefix", network, key]

/-- Materialization chooses each override independently. A replacement
    signer does not make the original client's seed public. -/
def renderKey (strip : String → String) (s : Secret) (hasOverride : Bool)
    (key : String) : Option String :=
  let effective := if hasOverride then s.overrideKey else s.configKey
  if allowed strip (strip effective) (.text key) &&
      allowed strip (strip s.configKey) (.text key) then some key else none

/-- Loading the treasury checks its own key. The original client is
    checked again before the selected field is sent to stdout. -/
def treasury (strip : String → String) (e : Encoders) (p : Public) (s : Secret)
    (treasuryKey : String) : Option (List String) :=
  if allowed strip (strip treasuryKey) (.text p.treasuryPublic) then
    release strip e p s .treasury
  else none

end Projection
open Projection

private theorem length70 {token : String} {k : Seed} (ok : parse .secret token = some k) :
    token.toList.length = 70 := by
  have h := ((parse_iff ..).mp ok).2.1
  rw [List.length_drop] at h
  omega

private theorem window_iff {n : Nat} {accept : List Char → Bool} (xs : List Char)
    (positive : 0 < n) (width : ∀ token, accept token = true → token.length = n) :
    window n accept xs = true ↔ ∃ token, accept token = true ∧ List.IsInfix token xs := by
  constructor
  · induction xs with
    | nil => simp [window]
    | cons c cs ih =>
      rw [window, Bool.or_eq_true]
      rintro (ok | tail)
      · exact ⟨_,ok,[],(c :: cs).drop n,by simp⟩
      · obtain ⟨token,ok,left,right,eq⟩ := ih tail
        exact ⟨token,ok,c :: left,right,by simp [eq]⟩
  · rintro ⟨token,ok,left,right,rfl⟩
    have size := width token ok
    induction left with
    | nil =>
      rw [List.nil_append]
      have take : (token ++ right).take n = token := by rw [← size,List.take_left]
      cases token with
      | nil => simp at size; omega
      | cons c cs =>
        rw [List.cons_append] at take ⊢
        rw [window,take,ok,Bool.true_or]
    | cons c cs ih => simp only [List.cons_append,window,ih,Bool.or_true]

theorem tagged_iff (xs : List Char) : tagged xs = true ↔
    ∃ (token : String) (k : Seed), parse .secret token = some k ∧ List.IsInfix token.toList xs := by
  unfold tagged
  rw [window_iff xs (by decide) (by
    intro token ok
    obtain ⟨k,parsed⟩ := Option.isSome_iff_exists.mp ok
    simpa using length70 parsed)]
  constructor
  · rintro ⟨token,ok,hit⟩
    obtain ⟨k,parsed⟩ := Option.isSome_iff_exists.mp ok
    exact ⟨_,k,parsed,by simpa⟩
  · rintro ⟨token,k,parsed,hit⟩
    exact ⟨token.toList,by simp [parsed],hit⟩

/-- The complete 64-byte keypair tag is forbidden anywhere, independently
    of whether the public half corresponds to the seed. -/
theorem taggedPair_iff (xs : List Char) : taggedPair xs = true ↔
    ∃ digits : List Char, digits.length = 128 ∧ (∀ c ∈ digits, HexChar c) ∧
      List.IsInfix ("802640".toList ++ digits) xs := by
  unfold taggedPair
  rw [window_iff xs (by decide) (by
    intro token ok
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2)]
  simp only [pair,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq,HexChar]
  constructor
  · rintro ⟨token,⟨⟨tag,len⟩,hex⟩,hit⟩
    exact ⟨token.drop 6,by rw [List.length_drop,len],hex,by rw [← tag,List.take_append_drop]; exact hit⟩
  · rintro ⟨digits,len,hex,hit⟩
    exact ⟨"802640".toList ++ digits,⟨⟨rfl,by rw [List.length_append,len]; rfl⟩,hex⟩,hit⟩

private def digit (n : Nat) := if n < 10 then n + 48 else n + 87

private theorem nibble {c : Char} {n : Nat} (h : AccessLog.Projection.hex c = some n) :
    n < 16 ∧ fold c = digit n := by
  unfold AccessLog.Projection.hex at h
  change (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
    else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
    else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
    else none) = some n at h
  unfold fold digit
  repeat' split at h
  all_goals simp at h
  all_goals split <;> split <;> omega

private theorem normalized {xs : List Char} {bs : Privacy.Bytes} (ok : decode xs = some bs) :
    xs.map fold = bs.flatMap (fun b => [digit (b.toNat / 16), digit (b.toNat % 16)]) := by
  match xs with
  | [] => simp [decode] at ok; subst bs; rfl
  | [_] => simp [decode] at ok
  | a :: b :: tail =>
    cases ha : AccessLog.Projection.hex a with
    | none => simp [decode, ha] at ok
    | some m =>
      cases hb : AccessLog.Projection.hex b with
      | none => simp [decode, ha, hb] at ok
      | some n =>
        cases ht : decode tail with
        | none => simp [decode, ha, hb, ht] at ok
        | some rest =>
          rw [decode, ha] at ok
          change (do
            let lo ← AccessLog.Projection.hex b
            let more ← decode tail
            return (16 * m + lo).toUInt8 :: more) = some bs at ok
          rw [hb, ht] at ok
          change some ((16 * m + n).toUInt8 :: rest) = some bs at ok
          have ok := Option.some.inj ok
          subst bs
          obtain ⟨hi,h1⟩ := nibble ha
          obtain ⟨lo,h2⟩ := nibble hb
          have value : (16*m + n).toUInt8.toNat = 16*m + n := by simp; omega
          simp only [List.map_cons, normalized ht, h1, h2, List.flatMap_cons, value,
            show (16*m + n) / 16 = m by omega, show (16*m + n) % 16 = n by omega]
          rfl

def InlineSafe (secret key : String) : Prop :=
  (∀ digits : List Char, digits.length = 128 → (∀ c ∈ digits, HexChar c) →
    ¬ List.IsInfix ("802640".toList ++ digits) key.toList) ∧
  ∀ token, InlineKey.normalize secret = some token →
    ¬ List.IsInfix ((token.toList.drop 6).map fold) (key.toList.map fold) ∧
    ∀ k, parse .secret token = some k →
      SeedEcho.Safe k key.toUTF8.data.toList ∧
      SeedEcho.Safe k (OutputEscapes.decode key.toUTF8.data.toList)

/-- The first two conditions also protect opaque account schemes. -/
def Safe (strip : String → String) (secret key : String) : Prop :=
  (∀ c ∈ key.toList, 32 ≤ c.toNat ∧ c.toNat ≠ 127) ∧
  (secret ≠ "" → strip key ≠ secret) ∧
  (∀ token k, parse .secret token = some k → ¬ List.IsInfix token.toList key.toList) ∧
  InlineSafe secret key ∧
  (∀ k, parse .secret secret = some k →
    SeedEcho.Safe k key.toUTF8.data.toList ∧
    SeedEcho.Safe k (OutputEscapes.decode key.toUTF8.data.toList))

theorem allowed_iff (strip : String → String) (secret key : String) :
    allowed strip secret (.text key) = true ↔ Safe strip secret key := by
  simp only [allowed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    Bool.or_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true,
    tagged_iff, taggedPair_iff, guardsSeed, Option.all_eq_true, Safe, InlineSafe,
    SeedEcho.clean_iff, List.forall_mem_singleton]
  constructor
  · rintro ⟨⟨⟨⟨controls,short⟩,same⟩,long⟩,guarded⟩
    exact ⟨controls,fun nonempty => same.resolve_left nonempty,
      fun token k parsed hit => short ⟨token,k,parsed,hit⟩,
      ⟨fun digits len hex hit => long ⟨digits,len,hex,hit⟩,guarded⟩,
      fun k parsed => (guarded secret (InlineKey.direct parsed)).2 k parsed⟩
  · rintro ⟨controls,same,short,⟨long,guarded⟩,_⟩
    exact ⟨⟨⟨⟨controls,fun ⟨token,k,parsed,hit⟩ => short token k parsed hit⟩,
      (Decidable.em (secret = "")).imp_right same⟩,fun ⟨digits,len,hex,hit⟩ => long digits len hex hit⟩,guarded⟩

theorem Safe.no_pair {strip : String → String} {secret key : String}
    (safe : Safe strip secret key) {digits : List Char}
    (len : digits.length = 128) (hex : ∀ c ∈ digits, HexChar c) :
    ¬ List.IsInfix ("802640".toList ++ digits) key.toList := by
  exact safe.2.2.2.1.1 digits len hex

theorem Safe.inline_bytes {strip : String → String} {secret key token : String}
    (safe : Safe strip secret key) (norm : InlineKey.normalize secret = some token)
    {k : Seed} (parsed : parse .secret token = some k) :
    SeedEcho.Safe k key.toUTF8.data.toList ∧
    SeedEcho.Safe k (OutputEscapes.decode key.toUTF8.data.toList) := by
  exact (safe.2.2.2.1.2 token norm).2 k parsed

theorem Safe.inline_no_seed {strip : String → String} {secret key token : String}
    (safe : Safe strip secret key) (norm : InlineKey.normalize secret = some token)
    {k : Seed} (parsed : parse .secret token = some k)
    {xs : List Char} (same : decode xs = some k.val) : ¬ List.IsInfix xs key.toList := by
  intro member
  apply (safe.2.2.2.1.2 token norm).1
  rw [normalized ((parse_iff ..).mp parsed).2.2, ← normalized same]
  exact member.map fold

/-- Every spelling of the same secret bytes is excluded, even with mixed
    hex case, a different tag, a missing tag or surrounding text. -/
theorem Safe.no_seed {strip : String → String} {secret key : String}
    (safe : Safe strip secret key) {k : Seed} (parsed : parse .secret secret = some k)
    {xs : List Char} (same : decode xs = some k.val) : ¬ List.IsInfix xs key.toList := by
  exact safe.inline_no_seed (InlineKey.direct parsed) parsed same

/-- The raw UTF-8 bytes and one pass of JSON escape decoding both
    exclude the configured seed, mixed-case hex, standard Base64 with
    and without padding, and the signing envelope in bytes or Base64. -/
theorem Safe.seed_bytes {strip : String → String} {secret key : String}
    (safe : Safe strip secret key) {k : Seed} (parsed : parse .secret secret = some k)
    {bs : Privacy.Bytes}
    (stream : bs = key.toUTF8.data.toList ∨ bs = OutputEscapes.decode key.toUTF8.data.toList) :
    SeedEcho.Safe k bs ∧
    ¬ List.IsInfix (SeedEcho.Projection.base64 k.val) bs ∧ ¬ List.IsInfix (der k) bs := by
  have both := safe.2.2.2.2 k parsed
  have checked : SeedEcho.Safe k bs := by
    rcases stream with rfl | rfl
    · exact both.1
    · exact both.2
  exact ⟨checked, checked.padded, checked.private_der⟩

theorem Safe.separate {strip : String → String} {secret key : String}
    (safe : Safe strip secret key) {k : Seed} (parsed : parse .secret secret = some k) :
    parse .verification key ≠ some k := by
  intro same
  exact safe.no_seed parsed ((parse_iff ..).mp same).2.2 (List.drop_suffix 6 _).isInfix

variable {strip : String → String} {e : Encoders} {p : Public} {s : Secret}
    {dest : Sink} {out : List String}

theorem released_iff (strip : String → String) (e : Encoders) (p : Public) (s : Secret)
    (dest : Sink) : (∃ out, release strip e p s dest = some out) ↔
      Safe strip (strip s.configKey) (candidate p dest) := by
  simp [release, allowed_iff]

/-- Relate the checked value to the exact metadata field, treasury line
    or final argument of the address converter. -/
theorem published (h : release strip e p s dest = some out) :
    Safe strip (strip s.configKey) (candidate p dest) ∧
    match dest with
    | .metadata =>
      (metadataValues p.inputs s).lookup "account_public_key" = some (candidate p .metadata) ∧
      out = [e.json (metadataValues p.inputs s)]
    | .treasury => out = [p.treasuryPublic]
    | .converter _ _ key => out.getLast? = some key := by
  refine ⟨(released_iff ..).mp ⟨out,h⟩, ?_⟩
  unfold release at h
  split at h
  · cases dest <;> cases h
    · exact ⟨rfl, rfl⟩
    · rfl
    · rfl
  · contradiction

/-- Given faithful JSON selection or command substitution, the checked
    CLI field is the last argument handed to the shell's address converter. -/
theorem shell_forward {config network key : String} {args : List String}
    (h : release strip e p s dest = some out)
    (select : (dest = .metadata ∧
      (metadataValues p.inputs s).lookup "account_public_key" = some key) ∨
      (dest = .treasury ∧ out = [key]))
    (run : shellArgs config network key = some args) :
    Safe strip (strip s.configKey) key ∧ key ≠ "" ∧ args.getLast? = some key := by
  have safe : Safe strip (strip s.configKey) key := by
    rcases select with ⟨rfl, field⟩ | ⟨rfl, line⟩
    · obtain ⟨ok, found, _⟩ := published h
      rw [field] at found
      exact (Option.some.inj found).symm ▸ ok
    · obtain ⟨ok, saved⟩ := published h
      change out = [p.treasuryPublic] at saved
      have same : key = p.treasuryPublic := by simpa using line.symm.trans saved
      rw [same]
      exact ok
  unfold shellArgs at run
  split at run
  · contradiction
  · rename_i ne
    cases run
    exact ⟨safe, ne, rfl⟩

/-- Acceptance can disclose a bit. At fixed candidate and public inputs,
    two accepted releases agree even when all secret inputs change. -/
theorem agree {t : Secret} {other : List String}
    (one : release strip e p s dest = some out)
    (two : release strip e p t dest = some other) : out = other := by
  unfold release at one two
  split at one
  · split at two
    · rw [← Option.some.inj one,← Option.some.inj two]
      cases dest
      · exact stdout_noninterference e p s t .metadata (by simp [releasesAuth])
      · exact stdout_noninterference e p s t .treasuryRead (by simp [releasesAuth])
      · rfl
    · cases two
  · cases one

theorem rendered_keys {hasOverride : Bool} {chosen key : String}
    (h : renderKey strip s hasOverride chosen = some key) :
    key = chosen ∧ Safe strip (strip s.configKey) key ∧
      (hasOverride = true → Safe strip (strip s.overrideKey) key) := by
  cases hasOverride <;> simp [renderKey, allowed_iff] at h <;> grind

theorem treasury_keys {treasuryKey : String} (h : treasury strip e p s treasuryKey = some out) :
    out = [p.treasuryPublic] ∧ Safe strip (strip s.configKey) p.treasuryPublic ∧
      Safe strip (strip treasuryKey) p.treasuryPublic := by
  unfold treasury at h
  split at h
  · rename_i ok
    exact ⟨(published h).2, (published h).1, (allowed_iff ..).mp ok⟩
  · contradiction

theorem treasury_inline_bytes {treasuryKey token : String}
    (ok : treasury strip e p s treasuryKey = some out)
    (norm : InlineKey.normalize (strip s.configKey) = some token ∨
      InlineKey.normalize (strip treasuryKey) = some token)
    {k : Seed} (parsed : parse .secret token = some k) :
    ∀ line ∈ out, SeedEcho.Safe k line.toUTF8.data.toList ∧
      SeedEcho.Safe k (OutputEscapes.decode line.toUTF8.data.toList) := by
  obtain ⟨rfl,original,other⟩ := treasury_keys ok
  intro line member
  obtain rfl := List.mem_singleton.mp member
  exact norm.elim (fun h => original.inline_bytes h parsed) (fun h => other.inline_bytes h parsed)

theorem treasury_forward {treasuryKey key config network : String} {args : List String}
    (h : treasury strip e p s treasuryKey = some [key])
    (run : shellArgs config network key = some args) :
    args.getLast? = some key ∧ Safe strip (strip s.configKey) key ∧
      Safe strip (strip treasuryKey) key := by
  obtain ⟨same, original, replacement⟩ := treasury_keys h
  obtain rfl := List.cons.inj same |>.1
  unfold shellArgs at run
  split at run
  · contradiction
  · cases run
    exact ⟨rfl, original, replacement⟩

namespace Publication

/-- The only guarded line of curl output is its origin. The next line
    can deliberately contain credentials for the chosen upstream. -/
inductive Channel where
  | metadata | curl

def publish (trim : String → String) (enc : Encoders) (pub : Public)
    (secrets : Secret) (channel : Channel) : Option (List String) :=
  let text := match channel with
    | .metadata => enc.json (metadataValues pub.inputs secrets)
    | .curl => pub.inputs.field "origin"
  if allowed trim (trim secrets.configKey) (.text text) then
    some (lines enc pub secrets (match channel with | .metadata => .metadata | .curl => .curl))
  else none

/-- A reserved endpoint may subsequently be dropped from a signer binding.
    The private key here is the already trimmed value before placeholder filtering. -/
def endpoint (trim : String → String) (secret network : String) (url : Option String)
    (reserved : Bool) : Option (String × Option String) :=
  if allowed trim secret (url.elim .absent .text) && allowed trim secret (.text network) then
    some (network, if reserved then none else url)
  else none

end Publication

open Publication

theorem first_line {channel : Channel} (ok : publish strip e p s channel = some out) :
    ∃ text rest, out = text :: rest ∧ Safe strip (strip s.configKey) text ∧
      match channel with
      | .metadata => text = e.json (metadataValues p.inputs s) ∧ rest = []
      | .curl => text = p.inputs.field "origin" ∧ rest.length = 1 := by
  cases channel <;> unfold publish at ok <;> dsimp only at ok
  all_goals
    split at ok
    · rename_i guard
      cases ok
      exact ⟨_, _, rfl, (allowed_iff ..).mp guard, rfl, rfl⟩
    · contradiction

/-- Even an encoder that concatenates public fields into a private seed
    cannot emit it as a contiguous hex substring on the metadata line. -/
theorem metadata_no_seed (ok : publish strip e p s .metadata = some out)
    {k : Seed} (parsed : parse .secret (strip s.configKey) = some k)
    {xs : List Char} (same : decode xs = some k.val) :
    ∀ line ∈ out, ¬ List.IsInfix xs line.toList := by
  obtain ⟨text, rest, rfl, safe, _, rfl⟩ := first_line ok
  intro line member
  obtain rfl := List.mem_singleton.mp member
  exact safe.no_seed parsed same

theorem metadata_inline_bytes (ok : publish strip e p s .metadata = some out)
    {token : String} (norm : InlineKey.normalize (strip s.configKey) = some token)
    {k : Seed} (parsed : parse .secret token = some k) :
    ∀ line ∈ out, SeedEcho.Safe k line.toUTF8.data.toList ∧
      SeedEcho.Safe k (OutputEscapes.decode line.toUTF8.data.toList) := by
  obtain ⟨text, _, rfl, safe, _, rfl⟩ := first_line ok
  intro line member
  obtain rfl := List.mem_singleton.mp member
  exact safe.inline_bytes norm parsed

theorem metadata_seed_bytes (ok : publish strip e p s .metadata = some out)
    {k : Seed} (parsed : parse .secret (strip s.configKey) = some k) :
    ∀ line ∈ out, SeedEcho.Safe k line.toUTF8.data.toList ∧
      SeedEcho.Safe k (OutputEscapes.decode line.toUTF8.data.toList) := by
  exact metadata_inline_bytes ok (InlineKey.direct parsed) parsed

theorem metadata_agree {t : Secret} {other : List String}
    (a : publish strip e p s .metadata = some out)
    (b : publish strip e p t .metadata = some other) : out = other := by
  obtain ⟨_, _, rfl, _, rfl, rfl⟩ := first_line a
  obtain ⟨_, _, rfl, _, rfl, rfl⟩ := first_line b
  rw [metadata_public p.inputs s t]

theorem binding_fields {secret network net : String} {url kept : Option String}
    {reserved : Bool} (ok : endpoint strip secret network url reserved = some (net, kept)) :
    net = network ∧ Safe strip secret net ∧
      ∀ u, kept = some u → url = some u ∧ reserved = false ∧ Safe strip secret u := by
  unfold endpoint at ok
  split at ok
  · rename_i guard
    rw [Bool.and_eq_true] at guard
    obtain ⟨address, identifier⟩ := guard
    cases ok
    refine ⟨rfl, (allowed_iff ..).mp identifier, ?_⟩
    cases reserved <;> cases url <;> simp_all [allowed_iff]
  · contradiction

end SoraSwap.PublicKeyRole
