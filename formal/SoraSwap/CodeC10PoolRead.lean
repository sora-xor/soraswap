/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubReturn

/-! The pool returns one pointer. Keep both the decoded quantity and
the exact envelope reached through that slot in the completed guest.
The host supplies the allocation bounds and confidentiality labels. -/
namespace SoraSwap.CodeC10PoolRead
open CodeC10HubReturn (address value)
open CodeC10ReturnAccess (Source slots pointers owned)
open CodeC10Guest (Context State setup initial run release result execute)
open CodeC10GuestPrivacy (Same Fresh)
open CodeC10ArgumentBytes (envelope)
open CodeC10FrameAccess (Frame floor)
open CodeC10Region (Store Memory inside)
open CodeC10ControlStep (Bank)
open CodeC10Image (Root)
open StateCell (Codec)
open SigningFiles (Bytes)

def decode (codec : Codec) (source : Source) (w : Store) (m : Memory) :
    Option (Nat × Bytes) := do
  guard (slots source w 1)
  let raw ← envelope m (address w)
  guard (pointers source w 0 [raw])
  let .quantity q ← StateRecord.atom codec.profile codec.network .quantity raw | none
  return (q,raw)

def read (codec : Codec) (source : Source) (ctx : Context) (r : Root)
    (bank : Bank) (m : Memory) (fuel : Nat) : Option (Nat × Bytes) := do
  let d ← setup ctx r bank
  let u ← run ctx fuel (initial ctx r bank m d)
  let w ← release ctx d u
  decode codec source w u.space.mem

def Output (codec : Codec) (source : Source) (ctx : Context) (r : Root)
    (bank : Bank) (m : Memory) (fuel q : Nat) (raw : Bytes) :=
  ∃ w u, result ctx r bank m fuel = some w ∧ execute ctx r bank m fuel = some u ∧
    CodeC10HubReturn.Output codec source w u.space.mem q raw

variable {codec : Codec} {source : Source} {ctx : Context} {r : Root}
  {bank : Bank} {m l : Memory} {fuel q : Nat} {raw : Bytes}
  {w : Store} {d : Frame} {u v : State}

theorem decoded : decode codec source w m = some (q,raw) ↔
    value codec source w m = some q ∧ envelope m (address w) = some raw := by
  unfold decode value
  cases slots source w 1 <;> simp [guard,failure]
  cases envelope m (address w) with
  | none => simp
  | some data =>
    simp only [Option.bind_some,Option.some.injEq]
    cases pointers source w 0 [data] <;> simp
    cases StateRecord.atom codec.profile codec.network .quantity data with
    | none => simp
    | some a => cases a <;> simp

theorem accepted : read codec source ctx r bank m fuel = some (q,raw) ↔
    ∃ w u, result ctx r bank m fuel = some w ∧ execute ctx r bank m fuel = some u ∧
      value codec source w u.space.mem = some q ∧ envelope u.space.mem (address w) = some raw := by
  unfold read result execute
  cases setup ctx r bank with
  | none => simp
  | some f =>
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases run ctx fuel (initial ctx r bank m f) with
    | none => simp
    | some state => simp [Option.bind_eq_some_iff,decoded]

theorem quantity (ok : decode codec source w m = some (q,raw)) :
    CodeC10HubReturn.Output codec source w m q raw := by
  obtain ⟨paid,found⟩ := decoded.mp ok
  obtain ⟨bytes,data⟩ := CodeC10HubReturn.read paid
  have same := Option.some.inj (found.symm.trans (CodeC10ArgumentBytes.exact data.exact data.bytes))
  exact same.symm ▸ data

theorem output (ok : read codec source ctx r bank m fuel = some (q,raw)) :
    Output codec source ctx r bank m fuel q raw := by
  obtain ⟨w,u,packet,final,pair⟩ := accepted.mp ok
  exact ⟨w,u,packet,final,quantity (decoded.mpr pair)⟩

theorem canonical (ok : read codec source ctx r bank m fuel = some (q,raw)) :
    MixedAtom.Verified codec.profile codec.network (.quantity q) raw ∧
    ∀ w u, result ctx r bank m fuel = some w → execute ctx r bank m fuel = some u →
      ∀ i, i < raw.length → raw[i]? = some ⟨u.space.mem (address w + i)⟩ := by
  obtain ⟨w,u,packet,final,data⟩ := output ok
  refine ⟨data.exact,?_⟩
  intro w' u' packet' final'
  cases Option.some.inj (packet.symm.trans packet')
  cases Option.some.inj (final.symm.trans final')
  exact fun _ lt => CodeC10ArgumentBytes.byteAt (CodeC10ArgumentBytes.exact data.exact data.bytes) lt

/-- The slot check bounds both the code and the heap. Together with
the pointer check it places the entire accepted value below the stack. -/
theorem below (ok : decode codec source w m = some (q,raw)) :
    address w + raw.length ≤ 0x210000 := by
  have data := quantity ok
  have valid : slots source w 1 = true := by
    cases h : slots source w 1 with
    | true => rfl
    | false => simp [decode,h,guard,failure] at ok
  simp only [slots,Bool.and_eq_true,decide_eq_true_eq] at valid
  have area := data.accessible.1
  simp only [owned,CodeC10ReturnAccess.envelope,address,Nat.mul_zero] at area ⊢
  omega

theorem stable (eq : ∀ i, i < floor → m i = l i)
    (ok : decode codec source w m = some (q,raw)) :
    decode codec source w l = some (q,raw) := by
  have bound := below ok
  have hit := (decoded.mp ok).2
  have same : envelope l (address w) = some raw := by
    apply CodeC10ArgumentBytes.unchanged hit
    intro i _ lt
    exact eq i (by unfold floor; omega)
  simpa only [decode,same,hit] using ok

/-- Outside the completed table the ordinary read agreement applies.
Inside the table, successful return requires every byte initialized. -/
theorem lower (pair : Same u v) (done : release ctx d u = some w) :
    ∀ i, i < floor → u.space.mem i = v.space.mem i := by
  have agree := pair.space.memory
  unfold release at done
  split at done <;> try contradiction
  rename_i slot frames
  split at done <;> try contradiction
  rename_i success
  have closed := success.2
  rw [← success.1] at closed
  rw [CodeC10FrameReturn.close] at closed
  split at closed <;> try contradiction
  rename_i finished
  rw [frames] at agree
  intro i lt
  by_cases hit : inside slot.desc.results i
  · exact CodeC10MemoryView.output agree finished.2 i hit
  · exact agree i (.inl ⟨lt,by simpa using hit⟩)

theorem preserved (init : setup ctx r bank = some d) (same : Fresh d m l)
    (ok : read codec source ctx r bank m fuel = some (q,raw)) :
    read codec source ctx r bank l fuel = some (q,raw) := by
  simp only [read,init,Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff] at ok ⊢
  obtain ⟨u,ran,w,done,hit⟩ := ok
  obtain ⟨v,other,pair⟩ := CodeC10GuestPrivacy.follows (CodeC10GuestPrivacy.start same) u ran
  exact ⟨v,other,w,(CodeC10GuestPrivacy.returning pair).symm.trans done,
    stable (lower pair done) hit⟩

theorem unchanged (init : setup ctx r bank = some d) (same : Fresh d m l) :
    read codec source ctx r bank m fuel = read codec source ctx r bank l fuel := by
  have rev : Fresh d l m :=
    ⟨fun i lt outside => (same.1 i lt outside).symm,fun i hit => (same.2 i hit).symm⟩
  apply Option.ext
  rintro ⟨q,raw⟩
  exact ⟨preserved init same,preserved init rev⟩

end SoraSwap.CodeC10PoolRead
