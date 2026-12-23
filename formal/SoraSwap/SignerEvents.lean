/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SeedWindow

/-! The trader's two event streams share one relay. Keep a separate
256-byte suffix in each channel. A short write terminates the relay.
The inputs include the read results, earlier Basic credential decisions
and actual write counts, including any bytes written before an error. -/
namespace SoraSwap.SignerEvents
open Privacy (Bytes)
open ResponseTokens (Codecs)
open SigningBoundary (Seed)
open EventStream.Projection (suffix lineLimit)
open SeedCompact (compact)
open OutputEscapes (decode)
open SeedWindow (Clean)

inductive Channel where
  | raw | plain | packed | packedPlain

def channels : List Channel :=
  [.raw,.plain,.packed,.packedPlain]

def project (line : Bytes) : Channel → Bytes
  | .raw => line
  | .plain => decode line
  | .packed => compact line
  | .packedPlain => compact (decode line)

abbrev State := Channel → Bytes

def retain (history : State) : State :=
  fun j => suffix 256 (history j)

def add (history : State) (line : Bytes) : State :=
  fun j => history j ++ project line j

def advance (c : Codecs) (s : String) (tails : State) (line : Bytes) : Option State :=
  let windows := add tails line
  if channels.all (fun j => SignerWire.check c (some s) (windows j)) then
    some (retain windows)
  else none

structure Read where
  line : Bytes
  basicOK : Bool
  written : Nat

structure Delivery where
  offered : Bytes
  sent : Bytes

def relay (c : Codecs) (s : String) (tails : State) : List Read → Delivery
  | [] => ⟨[],[]⟩
  | r :: more =>
    if r.line.length > lineLimit || r.line.isEmpty || !r.basicOK then ⟨[],[]⟩ else
    match advance c s tails r.line with
    | none => ⟨[],[]⟩
    | some next =>
      if r.written = r.line.length ∧ r.line.getLast? = some 10 then
        let out := relay c s next more
        ⟨r.line ++ out.offered,r.line ++ out.sent⟩
      else ⟨r.line,r.line.take r.written⟩

def start : State :=
  fun _ => []

def Safe (k : Seed) (raw : Bytes) :=
  CurlRelease.Hidden k raw ∧ SeedScreen.Hidden k raw

variable {c : Codecs} {s : String} {k : Seed} {history tails next : State}
    {line : Bytes} {r : Read} {more : List Read}

theorem accepted :
    advance c s tails line = some next ↔
      (∀ j, SignerWire.check c (some s) (tails j ++ project line j) = true) ∧
        next = retain (add tails line) := by
  have all (test : Channel → Bool) : channels.all test = true ↔ ∀ j, test j = true := by
    rw [List.all_eq_true]
    exact ⟨fun h j => h j (by cases j <;> simp [channels]),fun h j _ => h j⟩
  unfold advance
  dsimp only
  split
  · rename_i a
    rw [all] at a
    exact ⟨fun h => ⟨a,(Option.some.inj h).symm⟩,fun h => congrArg some h.2.symm⟩
  · rename_i no
    rw [all] at no
    exact ⟨fun h => (by cases h),fun h => (no h.1).elim⟩

theorem bounded (ok : advance c s tails line = some next) (j : Channel) :
    (next j).length ≤ 256 := by
  rw [(accepted.mp ok).2,retain,EventStream.suffix_length]
  exact Nat.min_le_left ..

theorem step (bound : SignerWire.Bound s k) (earlier : ∀ j, Clean k (history j))
    (ok : advance c s (retain history) line = some next) :
    (∀ j, Clean k (add history line j)) ∧ next = retain (add history line) := by
  obtain ⟨checked,rfl⟩ := accepted.mp ok
  refine ⟨fun j => SeedWindow.join (earlier j) (SeedWindow.screened bound (checked j)),?_⟩
  funext j
  exact EventStream.suffix_append ..

theorem framed (lf : line.getLast? = some 10) (rest : Bytes) (j : Channel) :
    project (line ++ rest) j = project line j ++ project rest j := by
  cases j <;> simp [project,LineDecoding.append lf,SeedCompact.append]

theorem stop (short : r.written ≠ r.line.length) :
    relay c s tails (r :: more) = relay c s tails [r] := by
  simp only [relay,short,false_and,↓reduceIte]

theorem refused (no : advance c s tails r.line = none) :
    relay c s tails (r :: more) = ⟨[],[]⟩ := by
  simp [relay,no]

theorem prefixSent (rows : List Read) :
    List.IsPrefix (relay c s tails rows).sent (relay c s tails rows).offered := by
  induction rows generalizing tails with
  | nil => exact List.prefix_refl _
  | cons head rest ih =>
    rw [relay]
    split
    · exact List.prefix_refl _
    split
    · exact List.prefix_refl _
    · split
      · rename_i next _ _
        obtain ⟨x,h⟩ := ih (tails := next)
        exact ⟨x,by simp [List.append_assoc,h]⟩
      · exact List.take_prefix ..

theorem invariant (bound : SignerWire.Bound s k) (rows : List Read)
    (earlier : ∀ j, Clean k (history j)) :
    ∀ j, Clean k (history j ++ project (relay c s (retain history) rows).offered j) := by
  have idle (h : State) (old : ∀ j, Clean k (h j)) (j : Channel) :
      Clean k (h j ++ project [] j) := by
    cases j <;> simpa [project,decode,OutputEscapes.run,compact] using old _
  induction rows generalizing history with
  | nil => exact idle history earlier
  | cons head rest ih =>
    rw [relay]
    split
    · exact idle history earlier
    cases test : advance c s (retain history) head.line with
    | none => exact idle history earlier
    | some next =>
      obtain ⟨updated,rfl⟩ := step bound earlier test
      dsimp only
      split
      · rename_i complete
        intro j
        rw [framed complete.2,← List.append_assoc]
        exact ih updated j
      · exact updated

theorem allChannels (bound : SignerWire.Bound s k) (rows : List Read) (j : Channel) :
    Clean k (project (relay c s start rows).offered j) := by
  have test := invariant (c := c) (history := start) bound rows (fun _ => SeedWindow.empty k) j
  have eq : retain start = start := by
    funext t
    simp [retain,start,suffix]
  rw [eq,show start j = [] from rfl,List.nil_append] at test
  exact test

theorem offered (bound : SignerWire.Bound s k) (rows : List Read) {view : Bytes}
    (read : CurlRelease.Reading (relay c s start rows).offered view) :
    Clean k view ∧ Clean k (compact view) := by
  have checked := allChannels (c := c) bound rows
  cases read with
  | literal => exact ⟨checked .raw, checked .packed⟩
  | decoded => exact ⟨checked .plain,checked .packedPlain⟩
  | quoted hit enc =>
    have sub := OutputEscapes.quoted enc _ hit
    exact ⟨SeedWindow.inside (checked .plain) sub,
      SeedWindow.inside (checked .packedPlain) (SeedCompact.inside sub)⟩

theorem observed (bound : SignerWire.Bound s k) (rows : List Read) {view part : Bytes}
    (read : CurlRelease.Reading (relay c s start rows).offered view)
    (cut : List.IsInfix part view) : Safe k part := by
  obtain ⟨a,b⟩ := offered bound rows read
  exact ⟨SeedWindow.hidden (SeedWindow.inside a cut),
    SeedWindow.enclosing (SeedWindow.inside b (SeedCompact.inside cut))⟩

theorem sent (bound : SignerWire.Bound s k) (rows : List Read) {part : Bytes}
    (cut : List.IsInfix part (relay c s start rows).sent) : Safe k part := by
  exact observed (c := c) bound rows .literal (cut.trans (prefixSent _).isInfix)

theorem complete (bound : SignerWire.Bound s k) (rows : List Read) {view : Bytes}
    (written : (relay c s start rows).sent = (relay c s start rows).offered)
    (read : CurlRelease.Reading (relay c s start rows).sent view) : Safe k view := by
  rw [written] at read
  exact observed bound rows read (by simp)

theorem quoted (bound : SignerWire.Bound s k) (rows : List Read) {wire view : Bytes}
    (inside : List.IsInfix (34 :: wire) (relay c s start rows).sent)
    (enc : OutputEscapes.Encoded wire view) : Safe k view := by
  have cut := inside.trans (prefixSent _).isInfix
  exact observed (c := c) bound rows (.quoted cut enc) (by simp)

theorem lineBreak (bound : SignerWire.Bound s k) (rows : List Read) {part : Bytes}
    (pre : List.IsPrefix part (relay c s start rows).sent)
    (lf : part.getLast? = some 10) : Safe k (decode part) := by
  apply observed (c := c) bound rows .decoded
  obtain ⟨rest,eq⟩ := pre.trans (prefixSent _)
  rw [← eq, LineDecoding.append lf]
  exact (List.prefix_append ..).isInfix

end SoraSwap.SignerEvents
