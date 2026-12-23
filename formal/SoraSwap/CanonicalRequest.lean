import SoraSwap.Protocol

/-!
The HTTP request preimage in scripts/iroha_canonical_request_auth.py.
Inputs are bytes after network literal validation, method uppercasing, URL
splitting, and query splitting, form decoding, UTF-8 replacement and sorting.
The input to the digest is the exact body, including JSON encoding if used.
These transformations are trusted. They are intentionally many-to-one.
URL origin, fragments, unsigned headers and transport are outside this
message. The console checks its selected origin separately.
-/
namespace SoraSwap.CanonicalRequest
open Privacy
abbrev Bytes := List UInt8
abbrev Pair := Bytes × Bytes

/-- Uppercase percent escapes, lowercase SHA-256 hex. -/
def digit (upper : Bool) (n : Nat) : UInt8 :=
  if n < 10 then (n + 48).toUInt8 else (n + if upper then 55 else 87).toUInt8

def hexPair (upper : Bool) (b : UInt8) : Bytes :=
  [digit upper (b.toNat / 16), digit upper (b.toNat % 16)]

def plain (b : UInt8) : Bool := decide (
  (65 ≤ b.toNat ∧ b.toNat ≤ 90) ∨ (97 ≤ b.toNat ∧ b.toNat ≤ 122) ∨
  (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ b.toNat = 42 ∨ b.toNat = 45 ∨
  b.toNat = 46 ∨ b.toNat = 95)

def formByte (b : UInt8) : Bytes :=
  if plain b then [b] else if b = 32 then [43] else 37 :: hexPair true b

def form (bs : Bytes) := bs.flatMap formByte
def hex (bs : Bytes) := bs.flatMap (hexPair false)

private theorem digit_inj (u : Bool) (a b : Nat) (ha : a < 16) (hb : b < 16)
    (eq : digit u a = digit u b) : a = b := by
  have h := congrArg UInt8.toNat eq
  cases u <;> simp [digit] at h <;> split at h <;> split at h <;> simp at h <;> omega

private theorem hex_head (u : Bool) (a b : UInt8) (xs ys : Bytes)
    (eq : hexPair u a ++ xs = hexPair u b ++ ys) : a = b ∧ xs = ys := by
  simp only [hexPair, List.cons_append, List.nil_append, List.cons.injEq] at eq
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  have hi := digit_inj u _ _ (by omega) (by omega) eq.1
  have lo := digit_inj u _ _ (by omega) (by omega) eq.2.1
  exact ⟨UInt8.toNat_inj.mp (by omega), eq.2.2⟩

private theorem form_head (a b : UInt8) (xs ys : Bytes)
    (eq : formByte a ++ xs = formByte b ++ ys) : a = b ∧ xs = ys := by
  have special (x : UInt8) (hx : plain x) : x ≠ 37 ∧ x ≠ 43 := by
    constructor <;> intro h <;> subst x <;> contradiction
  unfold formByte at eq
  split at eq
  · next ha =>
    split at eq
    · simpa using eq
    · split at eq <;> simp [special a ha] at eq
  · split at eq
    · split at eq
      · next hb => simp at eq; exact False.elim ((special b hb).2 eq.1.symm)
      · split at eq
        · next h => exact ⟨by grind, by simpa using eq⟩
        · simp at eq
    · split at eq
      · next hb => simp at eq; exact False.elim ((special b hb).1 eq.1.symm)
      · split at eq
        · simp at eq
        · simp at eq; exact hex_head true a b xs ys eq

private theorem encode_inj (f : UInt8 → Bytes) (nonempty : ∀ a, f a ≠ [])
    (head : ∀ a b xs ys, f a ++ xs = f b ++ ys → a = b ∧ xs = ys)
    {xs ys : Bytes} (eq : xs.flatMap f = ys.flatMap f) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp [nonempty] at eq
    | cons y ys =>
      obtain ⟨same, tail⟩ := head x y (xs.flatMap f) (ys.flatMap f) eq
      rw [same, ih tail]

theorem form_inj {xs ys : Bytes} (eq : form xs = form ys) : xs = ys :=
  encode_inj formByte (by
    intro a
    unfold formByte
    split
    · simp
    · split <;> simp) form_head eq

theorem hex_inj {xs ys : Bytes} (eq : hex xs = hex ys) : xs = ys :=
  encode_inj (hexPair false) (by simp [hexPair]) (hex_head false) eq

private theorem digit_safe (u : Bool) (n : Nat) (hn : n < 16) :
    48 ≤ (digit u n).toNat ∧ (digit u n).toNat ≠ 61 := by
  cases u <;> unfold digit <;> split <;> simp <;> omega

private theorem hex_safe (u : Bool) (a : UInt8) {s : UInt8}
    (sep : s = 10 ∨ s = 38 ∨ s = 61) : s ∉ hexPair u a := by
  have ha := a.toNat_lt
  have high := digit_safe u (a.toNat / 16) (by omega)
  have low := digit_safe u (a.toNat % 16) (by omega)
  rcases sep with rfl | rfl | rfl <;>
    simp [hexPair, ← UInt8.toNat_inj] <;> omega

private theorem form_safe (xs : Bytes) {s : UInt8}
    (sep : s = 10 ∨ s = 38 ∨ s = 61) : s ∉ form xs := by
  intro mem
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp mem
  have safe := hex_safe true a sep
  unfold formByte at h
  split at h
  · next plainA =>
    simp only [plain, decide_eq_true_eq] at plainA
    simp at h
    subst a
    rcases sep with rfl | rfl | rfl <;> simp at plainA
  · split at h <;> rcases sep with rfl | rfl | rfl <;> simp_all

def item (p : Pair) : Bytes := [61].intercalate [form p.1, form p.2]
def query (ps : List Pair) : Bytes := [38].intercalate (ps.map item)

private theorem split_item (p : Pair) :
    List.splitOn 61 (item p) = [form p.1, form p.2] := by
  apply List.splitOn_intercalate
  · simp [form_safe _ (.inr (.inr rfl))]
  · simp

private theorem item_safe (p : Pair) {d : UInt8} (sep : d = 10 ∨ d = 38) :
    d ∉ item p := by
  have notEq : d ≠ 61 := by rcases sep with rfl | rfl <;> decide
  have escaped : d = 10 ∨ d = 38 ∨ d = 61 := by grind
  simp [item, List.intercalate_cons_cons, notEq, form_safe _ escaped]

private theorem item_inj (p q : Pair) (h : item p = item q) : p = q := by
  have eq := congrArg (List.splitOn 61) h
  simp [split_item] at eq
  exact Prod.ext (form_inj eq.1) (form_inj eq.2)

private theorem split_query (p : Pair) (ps : List Pair) :
    List.splitOn 38 (query (p :: ps)) = (p :: ps).map item := by
  apply List.splitOn_intercalate
  · intro x m
    rcases List.mem_map.mp m with ⟨a, _, rfl⟩
    exact item_safe a (.inr rfl)
  · simp

private theorem query_ne (p : Pair) (ps : List Pair) : query (p :: ps) ≠ [] := by
  cases ps <;> simp [query, item, List.intercalate_cons_cons]

/-- The delimiters remain unambiguous even for duplicate pairs, empty keys
    and values, plus signs, and arbitrary bytes inside a decoded field. -/
theorem query_inj {xs ys : List Pair} (h : query xs = query ys) : xs = ys := by
  have unique (as bs : List Pair) (eq : as.map item = bs.map item) : as = bs := by
    induction as generalizing bs with
    | nil => simpa using eq.symm
    | cons a as ih =>
      cases bs with
      | nil => simp at eq
      | cons b bs =>
        simp only [List.map_cons, List.cons.injEq] at eq
        rw [item_inj a b eq.1, ih bs eq.2]
  cases xs with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => exact False.elim (query_ne b bs h.symm)
  | cons a as =>
    cases ys with
    | nil => exact False.elim (query_ne a as h)
    | cons b bs =>
      apply unique
      rw [← split_query, ← split_query, h]

theorem query_safe (ps : List Pair) : 10 ∉ query ps := by
  induction ps with
  | nil => simp [query]
  | cons x xs ih =>
    have clean : 10 ∉ item x := item_safe _ (.inl rfl)
    cases xs with
    | nil => simpa [query] using clean
    | cons y ys =>
      change 10 ∉ [38].intercalate (item x :: item y :: ys.map item)
      rw [List.intercalate_cons_cons]
      simp only [List.mem_append, List.mem_singleton, not_or]
      exact ⟨⟨clean, by decide⟩, ih⟩

/-- Decimal ASCII conversion, least significant digit first. -/
def decimalRev (n : Nat) : Bytes :=
  digit false (n % 10) :: (if n < 10 then [] else decimalRev (n / 10))
termination_by n
decreasing_by omega

def decimal (n : Nat) := (decimalRev n).reverse

private def parseRev : Bytes → Nat
  | [] => 0
  | a :: xs => a.toNat - 48 + 10 * parseRev xs

private theorem decimal_spec (n : Nat) : parseRev (decimalRev n) = n ∧ 10 ∉ decimalRev n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [decimalRev]
    have digitEq : (digit false (n % 10)).toNat = n % 10 + 48 := by
      simp [digit, Nat.mod_lt n (by decide : 0 < 10)]
      omega
    have safe : (10 : UInt8) ≠ digit false (n % 10) := by
      intro eq
      rw [← eq] at digitEq
      simp at digitEq
    simp only [parseRev, digitEq, List.mem_cons, not_or]
    split
    · simp [safe, parseRev]
      omega
    · obtain ⟨smaller, rest⟩ := ih (n / 10) (by omega)
      rw [smaller]
      exact ⟨by omega, safe, rest⟩

/-- Recover a timestamp on the encoder's image. No validation of external bytes. -/
def readDecimal (bs : Bytes) := parseRev bs.reverse

theorem read_decimal (n : Nat) : readDecimal (decimal n) = n := by
  simp only [readDecimal, decimal, List.reverse_reverse, (decimal_spec n).1]

theorem decimal_inj (a b : Nat) (h : decimal a = decimal b) : a = b := by
  rw [← read_decimal a, h, read_decimal]

/-- Use the exact parsed ASCII path, not a percent-decoded path. The method
    is already uppercased. pairs are the sorted, decoded UTF-8 byte strings. -/
structure Request where
  network : Bytes
  method : Bytes
  path : Bytes
  pairs : List Pair
  body : Bytes
  timestamp : Nat
  nonce : Bytes

/-- Successful parsing supplies a path without line feeds. We do not assume
    this of the generic method argument. The console selects POST separately. -/
structure Valid (r : Request) : Prop where
  networkSize : r.network.length = 32
  pathClean : 10 ∉ r.path
  noncePrintable : ∀ b ∈ r.nonce, 33 ≤ b.toNat ∧ b.toNat ≤ 126

def line (start last : Bytes) : Bytes := start ++ 10 :: last

-- BEGIN checked target
def target (r : Request) (digest : Bytes) : Bytes :=
  line (line (line (line (line r.method r.path) (query r.pairs)) (hex digest))
    (decimal r.timestamp)) r.nonce
-- END checked target

def signed (sha : Bytes → Bytes) (r : Request) : Bytes :=
  message r.network (target r (sha r.body))

/-- Parse from the right. Only the final field has to be delimiter-free. -/
private theorem line_inj {a b x y : Bytes} (hx : 10 ∉ x) (hy : 10 ∉ y)
    (e : line a x = line b y) : a = b ∧ x = y := by
  have clean (xs : Bytes) (ok : 10 ∉ xs) (tail : Bytes) :
      (xs.reverse ++ 10 :: tail).takeWhile (· != 10) = xs.reverse := by
    rw [List.takeWhile_append_of_pos]
    · simp
    · intro c hc
      exact bne_iff_ne.mpr (by rintro rfl; exact ok (List.mem_reverse.mp hc))
  have rev := congrArg List.reverse e
  simp only [line, List.reverse_append, List.reverse_cons, List.append_assoc,
    List.cons_append, List.nil_append] at rev
  have last := congrArg (List.takeWhile (· != 10)) rev
  rw [clean x hx, clean y hy] at last
  have xy := List.reverse_inj.mp last
  rw [xy] at e
  exact ⟨List.append_cancel_right e, xy⟩

private theorem nonce_safe {r : Request} (h : Valid r) : 10 ∉ r.nonce := by
  intro mem
  have low := (h.noncePrintable _ mem).1
  contradiction

private theorem hex_clean (bs : Bytes) : 10 ∉ hex bs := by
  intro mem
  obtain ⟨a, _, h⟩ := List.mem_flatMap.mp mem
  exact hex_safe false a (.inl rfl) h

private theorem decimal_clean (n : Nat) : 10 ∉ decimal n :=
  fun mem => (decimal_spec n).2 (List.mem_reverse.mp mem)

/-- Equality of signed messages characterizes all the normalized inputs
    exactly, up to a possible collision of the body hash. No injectivity of
    the cryptographic hash is assumed. -/
theorem signed_iff {a b : Request} (ha : Valid a) (hb : Valid b) (sha : Bytes → Bytes) :
    signed sha a = signed sha b ↔
    a.network = b.network ∧ a.method = b.method ∧ a.path = b.path ∧ a.pairs = b.pairs ∧
    sha a.body = sha b.body ∧ a.timestamp = b.timestamp ∧ a.nonce = b.nonce := by
  unfold signed
  rw [message_injective _ _ _ _ ha.networkSize hb.networkSize]
  constructor
  · rintro ⟨net, fields⟩
    unfold target at fields
    obtain ⟨h4, nonce⟩ := line_inj (nonce_safe ha) (nonce_safe hb) fields
    obtain ⟨h3, time⟩ := line_inj (decimal_clean _) (decimal_clean _) h4
    obtain ⟨h2, body⟩ := line_inj (hex_clean _) (hex_clean _) h3
    obtain ⟨h1, params⟩ := line_inj (query_safe _) (query_safe _) h2
    obtain ⟨method, path⟩ := line_inj ha.pathClean hb.pathClean h1
    exact ⟨net, method, path, query_inj params, hex_inj body, decimal_inj _ _ time, nonce⟩
  · rintro ⟨net, method, path, params, hash, time, nonce⟩
    exact ⟨net, by simp only [target, method, path, params, hash, time, nonce]⟩

theorem distinct_from_transaction {r : Request} (ok : Valid r) (sha : Bytes → Bytes)
    {digest : Bytes} (size : digest.length = 32) : signed sha r ≠ digest := by
  intro same
  have long : 32 < (signed sha r).length :=
    Protocol.separate_domains _ _ ok.networkSize
  rw [same, size] at long
  exact Nat.lt_irrefl _ long

abbrev Accepted := {r : Request // Valid r}

/-- Trusted codec boundary for actual proxy requests. Decoding the serialized
    body returns the checked field. Network bytes are decoded from the same
    signer's network identifier. Neither operation is assumed injective. -/
structure Dispatched (accountOf : Bytes → Option String) (networkOf : String → Bytes) where
  val : Request
  property : Valid val
  scope : Scope
  outbound : String
  reached : reachesHTTP scope outbound = true
  bodyAccount : accountOf val.body = some outbound
  networkBytes : val.network = networkOf scope.network

variable {accountOf : Bytes → Option String} {networkOf : String → Bytes}

def record (sha : Bytes → Bytes) (r : Dispatched accountOf networkOf) : Protocol.Request :=
  ⟨r.val.network, r.property.networkSize, target r.val (sha r.val.body),
    r.scope, r.outbound, r.reached⟩

/-- Lift framing to the ideal signature observer. Transaction signing attempts
    are independent of the HTTP requests. The statement allows replay. -/
theorem observed_request {sha txHash : Bytes → Bytes}
    (requests : List (Dispatched accountOf networkOf))
    (transactions : List (Protocol.Exchange txHash)) (r : Accepted)
    (observed : Protocol.Known ⟨requests.map (record sha), transactions⟩
      (.signature (signed sha r.val))) :
    ∃ actual ∈ requests, actual.scope.Bound ∧ actual.scope.requestedEnv ≠ "" ∧
      r.val.network = networkOf actual.scope.network ∧ r.val.network = actual.val.network ∧
      r.val.method = actual.val.method ∧ r.val.path = actual.val.path ∧
      r.val.pairs = actual.val.pairs ∧ r.val.timestamp = actual.val.timestamp ∧
      r.val.nonce = actual.val.nonce ∧
      ((r.val.body = actual.val.body ∧ accountOf r.val.body = some actual.scope.account) ∨
        (r.val.body ≠ actual.val.body ∧ sha r.val.body = sha actual.val.body)) := by
  obtain ⟨entry, mem, net, fields, bound, env, outbound⟩ :=
    Protocol.request_origin r.val.network _ r.property.networkSize observed
  obtain ⟨actual, seen, rfl⟩ := List.mem_map.mp mem
  have same : signed sha r.val = signed sha actual.val := by
    unfold signed
    rw [net, fields]
    rfl
  obtain ⟨network, method, path, pairs, hash, time, nonce⟩ :=
    (signed_iff r.property actual.property sha).mp same
  refine ⟨actual, seen, bound, env, network.trans actual.networkBytes, network,
    method, path, pairs, time, nonce, ?_⟩
  by_cases eq : r.val.body = actual.val.body
  · exact Or.inl ⟨eq, (congrArg accountOf eq).trans
      (actual.bodyAccount.trans (congrArg some outbound))⟩
  · exact Or.inr ⟨eq, hash⟩

end SoraSwap.CanonicalRequest
