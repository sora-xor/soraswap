/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.EventContinuation
import SoraSwap.SignerEvents

/-!
Both trader event routes use one stream history for all profiles. The
lists are the protected keys and logins, including idle profiles even
on an anonymous route. The input supplies physical reads and actual
write counts. A false basicOK represents any additional refusal before
writing, including the host's cap on distinct restart histories.
-/
namespace SoraSwap.ProfileEvents
open Privacy (Bytes)
open ResponseTokens (Codecs)
open SigningBoundary (Seed)
open SignerEvents (Read Delivery Channel project)
open EventStream.Projection (suffix width secrets checked lineLimit)
open SeedCompact (compact)
open OutputEscapes (decode)
open CurlRelease.Projection (codecs)

abbrev Login := String × String

def words (c : Codecs) (logins : List Login) :=
  logins.flatMap fun a => secrets c (some a)

def basic (a : Login) : ClientEcho.Credentials := ⟨none,some a,[]⟩

structure Windows where
  raw : Bytes
  plain : Bytes
  tails : SignerEvents.State
  extra : List Bytes

def start : Windows := ⟨[],[],SignerEvents.start,[]⟩

def restarts (w : Windows) : EventContinuation.State := ⟨w.tails .packedPlain,w.extra⟩

def advance (ts : List Bytes) (w : Windows) (line : Bytes) : Windows :=
  ⟨suffix (width ts) (w.raw ++ line),suffix (width ts) (w.plain ++ decode line),
    SignerEvents.retain (SignerEvents.add w.tails line),
    (EventContinuation.update (restarts w) line).extra⟩

def keyCheck (c : Codecs) (s : String) (w : Windows) (line : Bytes) :=
  let p := EventRestarts.pack line
  SignerEvents.channels.all (fun j => EventContinuation.scan c s (w.tails j ++ project line j)) &&
    (p.isEmpty || w.extra.all fun t => EventContinuation.scan c s (t ++ p.take 44))

def permit (c : Codecs) (keys : List String) (logins : List Login) (w : Windows) (r : Read) :=
  let ts := words c logins
  !(r.line.length > lineLimit || r.line.isEmpty || !r.basicOK) &&
    ((checked ts w.raw r.line).isSome &&
    ((checked ts w.plain (decode r.line)).isSome &&
    (keys.all (fun s => keyCheck c s w r.line) &&
     logins.all (fun a => FragmentGuard.check (codecs c) (basic a) r.line))))

abbrev complete (r : Read) := r.written = r.line.length ∧ r.line.getLast? = some 10

def admitted (c : Codecs) (keys : List String) (logins : List Login) (w : Windows) :
    List Read → List Read
  | [] => []
  | r :: more =>
    if permit c keys logins w r then
      r :: if complete r then admitted c keys logins (advance (words c logins) w r.line) more else []
    else []

def deliver : List Read → Delivery
  | [] => ⟨[],[]⟩
  | r :: more =>
    if complete r then
      let out := deliver more
      ⟨r.line ++ out.offered,r.line ++ out.sent⟩
    else ⟨r.line,r.line.take r.written⟩

def relay (c : Codecs) (keys : List String) (logins : List Login) (rows : List Read) :=
  deliver (admitted c keys logins start rows)

variable {c : Codecs} {keys : List String} {logins : List Login} {s : String} {a : Login}
    {k : Seed} {w : Windows} {r : Read} {rows : List Read} {ts : List Bytes}
    {raw line part view : Bytes}

theorem accepted (ok : permit c keys logins w r = true) :
    (r.line.length > lineLimit || r.line.isEmpty || !r.basicOK) = false ∧
    (checked (words c logins) w.raw r.line).isSome = true ∧
    (checked (words c logins) w.plain (decode r.line)).isSome = true ∧
    (∀ s ∈ keys, keyCheck c s w r.line = true) ∧
    ∀ a ∈ logins, FragmentGuard.check (codecs c) (basic a) r.line = true := by
  simpa only [permit,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] using ok

theorem refused (bad : permit c keys logins w r = false) :
    admitted c keys logins w (r :: rows) = [] := by simp [admitted,bad]

theorem stop (short : r.written ≠ r.line.length ∨ r.line.getLast? ≠ some 10) :
    admitted c keys logins w (r :: rows) = admitted c keys logins w [r] := by
  have no : ¬ complete r := fun h => short.elim (· h.1) (· h.2)
  simp only [admitted,no,↓reduceIte]

theorem sentPrefix (rows : List Read) :
    List.IsPrefix (deliver rows).sent (deliver rows).offered := by
  induction rows with
  | nil => exact List.prefix_refl _
  | cons r more ih =>
    rw [deliver]
    split
    · obtain ⟨rest,h⟩ := ih
      exact ⟨rest,by simp [List.append_assoc,h]⟩
    · exact List.take_prefix ..

theorem checkedTail (ok : (checked ts raw line).isSome = true) :
    checked ts raw line = some (suffix (width ts) (raw ++ line)) := by
  simp only [checked] at *
  split <;> simp_all

/-- The extra guards may terminate the stream early. The accepted reads
    use exactly the ordinary two-window relay, with one joint token set. -/
theorem basicRelay (c : Codecs) (keys : List String) (logins : List Login)
    (w : Windows) (rows : List Read) :
    let chosen := admitted c keys logins w rows
    (deliver chosen).offered =
      EventStream.Projection.relay (words c logins) w.raw w.plain (chosen.map Read.line) := by
  induction rows generalizing w with
  | nil => rfl
  | cons r more ih =>
    dsimp only
    rw [admitted]
    split
    · rename_i h
      obtain ⟨valid,first,second,_⟩ := accepted h
      have size := (Bool.or_eq_false_iff.mp valid).1
      rw [List.map_cons,EventStream.Projection.relay,size,checkedTail first,checkedTail second,deliver]
      by_cases done : complete r
      · simp only [complete,done.1,done.2,true_and,↓reduceIte,Bool.false_eq_true]
        exact congrArg (r.line ++ ·) (ih (advance (words c logins) w r.line))
      · simp [done,EventStream.Projection.relay]
    · rfl

theorem singleStep (ok : keyCheck c s w line = true) :
    SignerEvents.advance c s w.tails line =
      some (SignerEvents.retain (SignerEvents.add w.tails line)) := by
  apply SignerEvents.accepted.mpr
  refine ⟨fun j => ?_,rfl⟩
  have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
  exact Bool.or_eq_true_iff.mpr (.inr (FragmentGuard.original
    (each j (by cases j <;> simp [SignerEvents.channels]))))

/-- Every individual signer sees the same sequence of admitted reads,
    offered lines and partial writes. -/
theorem keyRelay (member : s ∈ keys) (c : Codecs) (logins : List Login)
    (w : Windows) (rows : List Read) :
    let chosen := admitted c keys logins w rows
    deliver chosen = SignerEvents.relay c s w.tails chosen := by
  induction rows generalizing w with
  | nil => rfl
  | cons r more ih =>
    dsimp only
    rw [admitted]
    split
    · rename_i h
      obtain ⟨valid,_,_,each,_⟩ := accepted h
      rw [deliver,SignerEvents.relay,valid,singleStep (each s member)]
      by_cases done : complete r
      · have eq := ih (advance (words c logins) w r.line)
        simp only [complete,done.1,done.2,true_and,↓reduceIte,Bool.false_eq_true]
        rw [eq]
        simp only [advance]
      · simp only [complete] at done
        simp only [complete,done,↓reduceIte,Bool.false_eq_true]
    · rfl

theorem basicTokens (a : Login) (member : a ∈ logins) {token : Bytes}
    (selected : token ∈ secrets c (some a)) : token ∈ words c logins :=
  List.mem_flatMap.mpr ⟨a,member,selected⟩

theorem basicClean (c : Codecs) (keys : List String) (logins : List Login) (rows : List Read) :
    EventStream.Clean (words c logins) (relay c keys logins rows).offered ∧
    EventStream.Clean (words c logins) (decode (relay c keys logins rows).offered) := by
  have empty : EventStream.Clean (words c logins) [] := by
    intro token mem
    obtain ⟨p,_,sel⟩ := List.mem_flatMap.mp mem
    exact EventStream.no_empty c (some p) token sel
  unfold relay
  rw [basicRelay]
  simpa [start,suffix] using EventStream.relay_clean empty empty
    ((admitted c keys logins start rows).map Read.line)

theorem basicVisible (member : a ∈ logins) (c : Codecs) (keys : List String) (rows : List Read) :
    EventStream.Clean (secrets c (some a)) (relay c keys logins rows).sent ∧
    EventStream.Clean (secrets c (some a)) (decode (relay c keys logins rows).offered) := by
  obtain ⟨first,second⟩ := basicClean c keys logins rows
  exact ⟨fun t m => first.prefix (sentPrefix _) t (basicTokens a member m),
    fun t m => second t (basicTokens a member m)⟩

theorem basicQuoted (member : a ∈ logins)
    (inside : List.IsInfix (34 :: part) (relay c keys logins rows).sent)
    (enc : OutputEscapes.Encoded part view) :
    EventStream.Clean (secrets c (some a)) view := by
  have pre : List.IsPrefix (relay c keys logins rows).sent (relay c keys logins rows).offered :=
    sentPrefix _
  exact fun t m hit => (basicVisible member c keys rows).2 t m
    (hit.trans (OutputEscapes.quoted enc _ (inside.trans pre.isInfix)))

theorem lineGuard (member : a ∈ logins)
    (chosen : r ∈ admitted c keys logins w rows) :
    FragmentGuard.check (codecs c) (basic a) r.line = true := by
  induction rows generalizing w with
  | nil => cases chosen
  | cons head more ih =>
    rw [admitted] at chosen
    split at chosen
    · rename_i ok
      rcases List.mem_cons.mp chosen with rfl | tail
      · exact (accepted ok).2.2.2.2 a member
      split at tail
      · exact ih tail
      · cases tail
    · cases chosen

theorem basicFragment (member : a ∈ logins) (chosen : r ∈ admitted c keys logins start rows)
    (inside : List.IsInfix part r.line) :
    FragmentGuard.Protected c (basic a) part :=
  FragmentGuard.protectedPart (lineGuard member chosen) inside

/-- Includes split reads and a partial final write. The four channels
    protect literal, decoded and compacted spellings over the whole offer. -/
theorem signerVisible (member : s ∈ keys) (bound : SignerWire.Bound s k)
    (inside : List.IsInfix part (relay c keys logins rows).sent) :
    SignerEvents.Safe k part := by
  unfold relay at inside
  rw [keyRelay member] at inside
  exact SignerEvents.sent bound _ inside

theorem signerReading (member : s ∈ keys) (bound : SignerWire.Bound s k)
    (how : CurlRelease.Reading (relay c keys logins rows).offered view)
    (inside : List.IsInfix part view) : SignerEvents.Safe k part := by
  unfold relay at how
  rw [keyRelay member] at how
  exact SignerEvents.observed bound _ how inside

/-- Match finite shared windows to the logical raw history. The restart
    state uses exactly the fourth channel as its main history. -/
def Matches (w : Windows) (raw : Bytes) :=
  w.tails .raw = suffix 256 raw ∧ w.tails .packed = suffix 256 (compact raw)

theorem updated (before : Matches w raw) (ts : List Bytes) (line : Bytes) :
    Matches (advance ts w line) (raw ++ line) := by
  simp only [Matches,advance,SignerEvents.retain,SignerEvents.add,project,before.1,before.2,
    SeedCompact.append,EventStream.suffix_append,true_and]

theorem continues (before : Matches w raw) (ok : keyCheck c s w line = true) :
    EventContinuation.permit c s (restarts w) raw line = true := by
  have each := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1
  have check (j : Channel) := each j (by cases j <;> simp [SignerEvents.channels])
  simp only [EventContinuation.permit,Bool.and_eq_true,← before.1,← before.2]
  exact ⟨⟨⟨check .raw,check .packed⟩,check .packedPlain⟩,(Bool.and_eq_true_iff.mp ok).2⟩

theorem extend (before : Matches w raw) (history : EventContinuation.Trace c s (restarts w) raw)
    (lf : raw = [] ∨ raw.getLast? = some 10) (ok : keyCheck c s w line = true)
    (ts : List Bytes) :
    EventContinuation.Trace c s (restarts (advance ts w line)) (raw ++ line) := by
  have eq : restarts (advance ts w line) = EventContinuation.update (restarts w) line := by
    simp only [advance,restarts,SignerEvents.retain,SignerEvents.add,project,
      EventContinuation.update,EventRestarts.pack]
  rw [eq]
  exact .write history lf (continues before ok)

theorem traceFrom (member : s ∈ keys) (before : Matches w raw)
    (history : EventContinuation.Trace c s (restarts w) raw)
    (lf : raw = [] ∨ raw.getLast? = some 10) (logins : List Login) (rows : List Read) :
    ∃ st, EventContinuation.Trace c s st
      (raw ++ (deliver (admitted c keys logins w rows)).offered) := by
  induction rows generalizing raw w with
  | nil => exact ⟨_,by simpa [admitted,deliver] using history⟩
  | cons r more ih =>
    rw [admitted]
    split
    · rename_i ok
      have next := extend before history lf ((accepted ok).2.2.2.1 s member) (words c logins)
      rw [deliver]
      split
      · rename_i done
        have boundary : (raw ++ r.line).getLast? = some 10 := by
          simp [List.getLast?_append,done.2]
        simpa only [List.append_assoc] using
          ih (updated before _ _) next (.inr boundary)
      · exact ⟨_,next⟩
    · exact ⟨_,by simpa [deliver] using history⟩

theorem trace (member : s ∈ keys) (c : Codecs) (logins : List Login) (rows : List Read) :
    ∃ st, EventContinuation.Trace c s st (relay c keys logins rows).offered := by
  have init : Matches start [] := ⟨rfl,rfl⟩
  exact traceFrom member init .start (.inl rfl) logins rows

/-- Fresh decoding of any contiguous fragment of the bytes actually
    sent, even when its endpoints cut escapes or span multiple lines. -/
theorem restartVisible (member : s ∈ keys) (bound : SignerWire.Bound s k)
    (inside : List.IsInfix part (relay c keys logins rows).sent)
    (how : CurlRelease.Reading part view) : SeedScreen.Hidden k view := by
  obtain ⟨_,h⟩ := trace member c logins rows
  exact EventContinuation.observed bound h (sentPrefix _) inside how

theorem widthLe {us : List Bytes} (more : ∀ t ∈ ts, t ∈ us) : width ts ≤ width us := by
  unfold width
  cases h : (ts.map List.length).max? with
  | none => exact Nat.zero_le _
  | some k =>
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp (List.max?_eq_some_iff.mp h).1
    exact EventStream.width_ge (more t m)

variable {otherKeys : List String} {otherLogins : List Login}

theorem sameReads (sameKeys : ∀ s, s ∈ keys ↔ s ∈ otherKeys)
    (sameLogins : ∀ a, a ∈ logins ↔ a ∈ otherLogins)
    (c : Codecs) (w : Windows) (rows : List Read) :
    admitted c keys logins w rows = admitted c otherKeys otherLogins w rows := by
  have tokens : ∀ t, t ∈ words c logins ↔ t ∈ words c otherLogins := by
    simp only [words,List.mem_flatMap,sameLogins,implies_true]
  have size : width (words c logins) = width (words c otherLogins) :=
    Nat.le_antisymm (widthLe fun t => (tokens t).mp) (widthLe fun t => (tokens t).mpr)
  have eq (x y : Bytes) : checked (words c logins) x y = checked (words c otherLogins) x y := by
    simp only [checked,List.any_eq_true,tokens,size]
  have agree (u : Windows) (r : Read) :
      permit c keys logins u r = permit c otherKeys otherLogins u r := by
    rw [Bool.eq_iff_iff]
    simp only [permit,eq,Bool.and_eq_true,List.all_eq_true,sameKeys,sameLogins]
  induction rows generalizing w with
  | nil => rfl
  | cons r more ih => simp only [admitted,agree,ih,advance,size]

/-- Reordering, duplicating, or deleting redundant checks changes no
    browser bytes. This also covers Python's unordered Basic token sets. -/
theorem extensional (sameKeys : ∀ s, s ∈ keys ↔ s ∈ otherKeys)
    (sameLogins : ∀ a, a ∈ logins ↔ a ∈ otherLogins) (c : Codecs) (rows : List Read) :
    relay c keys logins rows = relay c otherKeys otherLogins rows := by
  rw [relay,relay,sameReads sameKeys sameLogins]

theorem protectedStream (c : Codecs) (keys : List String) (logins : List Login) (rows : List Read) :
    let out := relay c keys logins rows
    List.IsPrefix out.sent out.offered ∧
    (∀ a ∈ logins, EventStream.Clean (secrets c (some a)) out.sent ∧
      EventStream.Clean (secrets c (some a)) (decode out.offered)) ∧
    ∀ s ∈ keys, ∀ k, SignerWire.Bound s k → ∀ x, List.IsInfix x out.sent →
      SignerEvents.Safe k x ∧ ∀ v, CurlRelease.Reading x v → SeedScreen.Hidden k v := by
  exact ⟨sentPrefix _,fun _ m => basicVisible m c keys rows,fun _ m _ bound _ sub =>
    ⟨signerVisible m bound sub,fun _ how => restartVisible m bound sub how⟩⟩

end SoraSwap.ProfileEvents
