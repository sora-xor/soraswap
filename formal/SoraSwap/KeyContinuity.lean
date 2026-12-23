/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ClientCleanup
import SoraSwap.PrivateToken
import SoraSwap.BrowserSubmission

/-!
Shared configuration, the private-key-file export and both signing
operations in the console. The CLI preserves the exact TOML value and
appends LF. The browser trims it. The native private-file decoder is
used here as a compatibility check only. An external manifest signing
tool does not enter these claims.
-/
namespace SoraSwap.KeyContinuity

open FileIdentity (File Stamp Reader History)
open SigningBoundary (Seed)
open SigningFiles (Bytes)
open BrowserSubmission (Delivery)
open ClientEcho.Projection (signerKey passed)
open PrivateRecord (text wire utf8 Nonzero)
open SigningKeys.Projection (parse)
open SignedCalls (Context)

structure Reading where
  before : File
  opened : File
  samples : List File
  after : File
  raw : Bytes

def Checked (r : Reading) (who : Reader) (production : Bool) (user : Nat) : Prop :=
  FileIdentity.accepted who production user r.before.stamp r.opened.stamp r.after.stamp r.raw.length ∧
  History r.before (r.opened :: r.samples) r.after ∧ FileIdentity.Reads 0 r.samples r.raw

/-- Assume the same change-clock discipline as within each read, now
    also on the observed gap between two sequential reads. -/
def Follows (a b : Reading) : Prop := ∃ gap, History a.after gap b.before

def SameClock (a b : Reading) := a.before.stamp.ctimeNs = b.before.stamp.ctimeNs

variable {a b : Reading} {user uid : Nat} {prod production : Bool} {r t : Reader}
  {ctx : Context} {d : Delivery ctx} {key : String} {decode : Bytes → Option String}
  {k : Seed}

private theorem endBytes {first last : File} {samples : List File}
    (evolution : History first samples last)
    (same : first.stamp.ctimeNs = last.stamp.ctimeNs) : first.bytes = last.bytes := by
  induction evolution with
  | last step =>
    exact Classical.byContradiction fun diff => (Int.ne_of_lt (step.2 diff)) same
  | @next x y z xs step more ih =>
    have lower := step.1
    have upper := FileIdentity.monotone more
    have middle : x.stamp.ctimeNs = y.stamp.ctimeNs := by omega
    have eq : x.bytes = y.bytes :=
      Classical.byContradiction fun diff => (Int.ne_of_lt (step.2 diff)) middle
    exact eq.trans (ih (by omega))

theorem adjacent (left : Checked a r prod user) (right : Checked b t production uid)
    (order : Follows a b) (clock : SameClock a b) : a.raw = b.raw := by
  obtain ⟨ab,bc,_⟩ := (FileIdentity.sampled_identity ..).mp left.1
  obtain ⟨gap,hist⟩ := order
  have equal := congrArg Stamp.ctimeNs (ab.trans bc)
  exact (FileIdentity.coherent_read left.1 left.2.1 left.2.2).trans
    ((endBytes left.2.1 equal).trans ((endBytes hist (equal.symm.trans clock)).trans
      (FileIdentity.coherent_read right.1 right.2.1 right.2.2).symm))

/-- The decoder only projects account.private_key from parsed TOML.
    Both paths may have rejected earlier for other reasons. -/
structure Loaded (decode : Bytes → Option String) (cliProduction : Bool) (a b : Reading) (key : String)
    (d : Delivery ctx) : Prop where
  client : ∃ user, Checked a .config cliProduction user
  browser : ∃ user, Checked b .signer (decide (d.prep.raw.scope.signerEnv = "production")) user
  order : Follows a b ∨ Follows b a
  literal : decode a.raw = some key
  present : key ≠ ""
  selected : (decode b.raw).map signerKey = some d.input.secret

/-- Equality is derived on the actual values, without assuming a
    canonical uppercase spelling or a collision-free hash. -/
theorem selected (loaded : Loaded decode prod a b key d) (clock : SameClock a b) :
    a.raw = b.raw ∧ signerKey key = d.input.secret ∧
    parse .secret (signerKey key) = some ctx.sk := by
  obtain ⟨_,cli⟩ := loaded.client
  obtain ⟨_,ui⟩ := loaded.browser
  have equal := loaded.order.elim (fun h => adjacent cli ui h clock)
    (fun h => (adjacent ui cli h (Eq.symm clock)).symm)
  have same := loaded.selected
  rw [← equal,loaded.literal,Option.map_some] at same
  have literal := Option.some.inj same
  exact ⟨equal,literal,by rw [literal]; exact d.input.secretKey⟩

theorem drift (loaded : Loaded decode prod a b key d)
    (different : parse .secret (signerKey key) ≠ some ctx.sk) : ¬ SameClock a b :=
  fun clock => different (selected loaded clock).2.2

def content (key : String) := utf8 (key ++ "\n")

private theorem chars {s t : String} (eq : utf8 s = utf8 t) : s = t :=
  Option.some.inj ((PrivateRecord.chars_iff.mpr (rfl : utf8 s = utf8 s)).symm.trans
    (PrivateRecord.chars_iff.mpr eq))

theorem compatible :
    PrivateAdmission.read (content key) = some k ↔ Nonzero k ∧ key = text k := by
  rw [PrivateAdmission.read_iff]
  constructor
  · rintro ⟨positive,lf,eq⟩
    rw [content,PrivateRecord.wire_eq] at eq
    have same := congrArg String.toList (chars eq)
    cases lf
    · have bad := (PrivateRecord.line_free k).2.1
      simp only [Bool.false_eq_true,↓reduceIte,String.append_empty] at same
      exact False.elim (bad (by rw [← same,String.toList_append]; simp))
    · exact ⟨positive,String.toList_inj.mp
        (List.append_cancel_right (by simpa only [String.toList_append,↓reduceIte] using same))⟩
  · rintro ⟨positive,rfl⟩
    exact ⟨positive,true,(PrivateRecord.wire_eq k true).symm⟩

structure Export where
  initial : Stamp
  chunks : List ClientOutput.Chunk
  fd : Stamp
  path : Stamp

def written (out : Export) := out.chunks.flatMap ClientOutput.Chunk.bytes

def Published (user : Nat) (key : String) (out : Export) : Prop :=
  ClientOutput.Writes user out.initial 0 (content key) out.chunks ∧
  ClientOutput.outputCheck user (content key).length out.initial out.fd out.path

variable {out : Export}

theorem emitted (ok : Published user key out) :
    written out = content key ∧
    ClientOutput.privateOutput user (written out).length out.initial out.fd out.path ∧
    (∀ xs chunk ys, out.chunks = xs ++ chunk :: ys →
      ClientOutput.privateOutput user (xs.flatMap ClientOutput.Chunk.bytes).length
        out.initial chunk.fd chunk.path ∧ 0 < chunk.bytes.length) ∧
    ∀ name, ClientCleanup.Projection.single user
      ⟨name,some (out.initial.dev,out.initial.ino),out.path,out.path,out.path⟩ = true := by
  obtain ⟨eq,each⟩ := ClientOutput.exact_writes ok.1
  refine ⟨eq,?_,?_,fun name => ClientCleanup.published_file name ok.2⟩
  · rw [show written out = _ from eq]
    exact ClientOutput.checked_path _ _ _ _ _ ok.2
  · simpa only [Nat.zero_add] using each

private theorem unpadded (k : Seed) : signerKey (text k) = text k := by
  simpa [text] using ClientEcho.trim_signer (left := []) (right := []) (by simp) (by simp)
    (SigningKeys.parse_encode .secret true k)

/-- Optional use as an Iroha native key file. The configuration field
    must already have canonical spelling, independently of whether the
    browser accepted its stripped form. -/
theorem native (loaded : Loaded decode prod a b key d) (clock : SameClock a b)
    (ok : Published user key out) :
    PrivateAdmission.read (written out) = some k ↔
      k = ctx.sk ∧ Nonzero ctx.sk ∧ key = text ctx.sk := by
  rw [(emitted ok).1,compatible]
  constructor
  · rintro ⟨positive,same⟩
    have parseKey := (selected loaded clock).2.2
    rw [same,unpadded,text,SigningKeys.parse_encode] at parseKey
    cases parseKey
    exact ⟨rfl,positive,same⟩
  · rintro ⟨rfl,positive,same⟩
    exact ⟨positive,same⟩

/-- Readback of the actual emitted bytes. This assumes the write trace
    describes the content at publication, and the change-clock discipline
    spans publication through the reading descriptor. -/
theorem readback {read : Reading} (ok : Published user key out)
    (checked : Checked read r production uid)
    (history : ∃ gap, History ⟨out.path,written out⟩ gap read.before)
    (clock : out.path.ctimeNs = read.before.stamp.ctimeNs) :
    read.raw = content key := by
  obtain ⟨_,gap⟩ := history
  exact (FileIdentity.coherent_read checked.1 checked.2.1 checked.2.2).trans
    ((endBytes gap clock).symm.trans (emitted ok).1)

/-- Under the shared read condition, the literal written into the
    export selects the precise seed for both signing tools. The actual
    transaction and HTTP messages and verified signatures are retained. -/
theorem delivered (loaded : Loaded decode prod a b key d) (clock : SameClock a b)
    (ok : Published user key out) :
    PrivateRecord.chars (written out) = some (key ++ "\n") ∧
    ∃ sk sig, parse .secret (signerKey key) = some sk ∧ sk = ctx.sk ∧
      BrowserSubmission.Bound d sig ∧
      DetachedSigning.Attested d.sent.tx sk ctx.pk
        (DetachedSigning.Projection.digest ctx.blake d.exchange.localPayload) sig ∧
      DetachedSigning.Attested d.sent.http sk ctx.pk
        (CanonicalRequest.signed ctx.sha d.sent.req) d.wire.headers.signature ∧
      (PrivateAdmission.read (written out) = some sk ↔ Nonzero sk ∧ key = text sk) := by
  obtain ⟨sig,bound⟩ := BrowserSubmission.submitted d
  exact ⟨PrivateRecord.chars_iff.mpr (emitted ok).1,ctx.sk,sig,(selected loaded clock).2.2,
    rfl,bound,bound.evidence.inner,bound.evidence.outer,
    (native loaded clock ok).trans (and_iff_right rfl)⟩

/-- Relate an accepted protected CLI scan to the same decoded browser seed.
    Both the literal publication and the DER used by the two signer
    processes are excluded in the raw and unescaped streams. -/
theorem excluded {codecs : ResponseTokens.Codecs} {creds : ClientEcho.Credentials}
    {files : List (Bool × Bytes)}
    (loaded : Loaded decode prod a b key d) (clock : SameClock a b) (ok : Published user key out)
    (source : creds.privateKey = decode a.raw) (safe : passed codecs creds files = true) :
    let raw := (files.map Prod.snd).flatten
    PrivateRecordPrivacy.TextSafe ctx.sk raw ∧
      ∀ view ∈ [raw, OutputEscapes.decode raw],
        ¬ List.IsInfix (written out) view ∧ ¬ List.IsInfix (SigningBoundary.der ctx.sk) view := by
  have configured := source.trans loaded.literal
  have parsed := (selected loaded clock).2.2
  have seed := ClientEcho.signing_seed safe (.signer configured (InlineKey.direct parsed)) parsed
  have guarded := ((ClientEcho.passed_iff files).mp safe).2.2.1 key
    ⟨loaded.present,_,.key configured loaded.present,.inl rfl⟩
  have contained : List.IsInfix (ClientEcho.utf8 key) (written out) := by
    rw [(emitted ok).1,content,PrivateRecord.utf8_append]
    exact ⟨[],_,rfl⟩
  refine ⟨PrivateRecordPrivacy.text_safe seed,?_⟩
  intro view seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl
  · exact ⟨fun hit => guarded.1 (contained.trans hit),seed.1.private_der⟩
  · exact ⟨fun hit => guarded.2 (contained.trans hit),seed.2.private_der⟩

/-- Repeated successful submissions, even from different profiles or
    configurations, use the same seed if the CLI emitted the same bytes
    for those reads and neither read pair crossed a change-clock tick. -/
theorem repeated {other : Context} {msg : Delivery other} {x y : Reading}
    {literal : String} {second : Export} {parseTOML : Bytes → Option String}
    (firstRead : Loaded decode prod a b key d) (firstClock : SameClock a b)
    (first : Published user key out) (nextRead : Loaded parseTOML production x y literal msg)
    (nextClock : SameClock x y) (next : Published uid literal second)
    (same : written out = written second) : ctx.sk = other.sk := by
  rw [(emitted first).1,(emitted next).1,content,content] at same
  have strings := congrArg String.toList (chars same)
  rw [String.toList_append,String.toList_append] at strings
  have identical := String.toList_inj.mp (List.append_cancel_right strings)
  have selectedKey := (selected firstRead firstClock).2.2
  rw [identical,(selected nextRead nextClock).2.2] at selectedKey
  exact (Option.some.inj selectedKey).symm

end SoraSwap.KeyContinuity
