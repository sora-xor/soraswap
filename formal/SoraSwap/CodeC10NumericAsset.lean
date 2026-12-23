/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalLedger
import SoraSwap.NumericPointer

/-! Relate a mint, burn or transfer to a unique, independently
decoded quantity envelope in the issuing guest's accessible memory.
Registration has no amount operand. -/
namespace SoraSwap.CodeC10NumericAsset
open NoritoChecksum (Bytes)
open CodeC10HostFrame (Request Word)
open CodeC10GuestQueue (Window Settings)
open CodeC10HostQueue (Origin)
open CodeC10PrincipalValue (Context interpret Meaning sale)
open CodeC10PrincipalFrame (Frame fields field inputs)
open CodeC10PrincipalBatch (Checked Policy frame)
open CodeC10PrincipalTree (Visit Live)
open CodeC10DeliveryPacket (state)
open CodeC10ArgumentBytes (slice)
open NumericScalar (Scalar Valid units)
open NumericFrame (envelope)
variable {n : Nat} {q : Nat} {c : Context n} {bs raw : Bytes} {x : Scalar}

def Amount (bs : Bytes) (q : Nat) :=
  ∃ x, NumericPointer.parse bs = some x ∧ x.kind = .quantity ∧ (units x).toNat = q

theorem positive (ok : Valid x) (kind : x.kind = .quantity) :
    (units x).toNat = x.m.toNat * 10^(28-x.scale) := by
  have pos := ok.2.2.2.1 kind
  have pow : (10 : Int)^(28-x.scale) = ↑((10 : Nat)^(28-x.scale)) :=
    (Int.natCast_pow 10 (28-x.scale)).symm
  rw [units,Int.toNat_mul pos (Int.pow_nonneg (by decide)),pow,Int.toNat_natCast]

theorem encoded (m : Meaning c bs (.amount q)) : Amount bs q := by
  cases m with
  | amount ok kind _ _ => exact ⟨_,NumericPointer.exact.mpr ⟨ok,rfl⟩,kind,positive ok kind⟩

theorem decoded : interpret c bs = some (.amount q) ↔ Amount bs q := by
  refine ⟨fun ok => encoded (CodeC10PrincipalValue.canonical ok),?_⟩
  rintro ⟨x,hit,kind,rfl⟩
  obtain ⟨valid,rfl⟩ := NumericPointer.exact.mp hit
  have diff : envelope x ≠ sale := by
    intro eq
    have h := (PointerEnvelope.unique (NumericFrame.fits valid)
      (show PointerEnvelope.Fits 6 (ClientEcho.utf8 "SALE") by unfold PointerEnvelope.Fits; decide)).mp eq
    rw [kind] at h
    exact (by decide : NumericFrame.tag .quantity ≠ 6) h.1
  rw [NumericPointer.same] at hit
  simp [interpret,diff,hit,kind,guard]

theorem unique (a : Amount bs q) (b : Amount raw q) : bs = raw := by
  obtain ⟨x,one,k,h⟩ := a
  obtain ⟨y,two,l,i⟩ := b
  obtain ⟨vx,rfl⟩ := NumericPointer.exact.mp one
  obtain ⟨vy,rfl⟩ := NumericPointer.exact.mp two
  have eq : NumericScalar.value x = NumericScalar.value y := by
    simp only [NumericScalar.value,k,l,h,i]
  rw [NumericScalar.unique vx vy eq]

def Loaded (a : Frame) (word : Word) (q : Nat) :=
  word ≠ 0 ∧
  ∃ bs, CodeC10CallOwner.Address a.file a.heap a.target.labels a.space.frames word.toNat bs.length ∧
    bs.length ≤ 148 ∧ slice a.space.mem word.toNat bs.length = bs ∧ Amount bs q

theorem loaded {a : Frame} {w : Window} {i : Nat}
    (h : field c a w.regs i (.amount q)) : Loaded a (w.regs i) q := by
  obtain ⟨nz,_,_,_,_,bs,own,_,mem,meaning⟩ := h
  have value := encoded meaning
  refine ⟨nz,bs,own,?_,mem,value⟩
  obtain ⟨_,hit,_⟩ := value
  obtain ⟨valid,rfl⟩ := NumericPointer.exact.mp hit
  exact (NumericFrame.bounds valid).2.2.1

def Quantities (a : Frame) (w : Window) (r : Request n) :=
  match r.op.action with
  | .registerOnce => w.id = 0x20 ∧ w.regs 12 = 29 ∧ w.regs 13 = 1
  | .mint _ q => w.id = 0x22 ∧ Loaded a (w.regs 12) q
  | .burn _ q => w.id = 0x23 ∧ Loaded a (w.regs 12) q
  | .transfer _ _ q => w.id = 0x2c ∧ Loaded a (w.regs 13) q

theorem amounts {a : Frame} {w : Window} {r : Request n}
    (ok : fields c a w r) : Quantities a w r := by
  have h := ok.2
  cases act : r.op.action <;> simp only [Quantities,act] at h ⊢
  · exact ⟨h.1,h.2.2.2.1,h.2.2.2.2.1⟩
  · exact ⟨h.1,loaded (w := w) h.2.2.2.2.2.1⟩
  · exact ⟨h.1,loaded (w := w) h.2.2.2.2⟩
  · exact ⟨h.1,loaded (w := w) h.2.2.2.2⟩

theorem indexed {us : List Visit} {ms : List Policy} {os : List Origin}
    {ds : List (Settings n)} {rs : List (Request n)} {i : Nat} {r : Request n}
    (ok : Checked c us ms os ds rs) (row : rs[i]? = some r) :
    ∃ v m s, us[i]? = some v ∧ ms[i]? = some m ∧ Live v ∧
      state v.guest v.event.cut = some s ∧
      inputs (frame v m s) v.window ∧ Quantities (frame v m s) v.window r := by
  induction ok generalizing i with
  | nil => simp at row
  | cons s live cut visible values _ ih =>
    cases i with
    | zero =>
      cases Option.some.inj row
      exact ⟨_,_,s,rfl,rfl,live,cut,visible,amounts values⟩
    | succ i => exact ih (i := i) row

open CodeC10GuestTree (Tree Principal)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestQueue (requests)
open CodeC10HostQueue (Input Pricing)
open CodeC10Exposure (Run ops)
open CodeC10GuestJournal (windows)
open CodeC10GuestLedger (Receipt Exact settle)

variable {fuel : Nat} {j : Invocation} {xs : List Tree} {ms : List Policy}
    {items : List (Input n)} {ps : List Principal} {r : Run n Word}
    {s : CodeC10HostQueue.State n} {query : Option CodeC10Queue.Catalog} {fees : Pricing n}
    {ds : List (Settings n)} {auth : Ledger.Admit n} {bank : Ledger.State n} {out : Receipt n}

def Every (fuel : Nat) (j : Invocation) (xs : List Tree)
    (ms : List Policy) (ps : List Principal) (requests : List (Request n)) :=
  ∃ us, CodeC10PrincipalTree.collect fuel j xs = some us ∧
    us.map Visit.window = windows ps ∧
    ∀ (i : Nat) req, requests[i]? = some req →
      ∃ v m t, us[i]? = some v ∧ ms[i]? = some m ∧ Live v ∧
        state v.guest v.event.cut = some t ∧
        inputs (frame v m t) v.window ∧ Quantities (frame v m t) v.window req

theorem replayed
    (cert : CodeC10PrincipalLedger.Certified c fuel j xs ms items ps r s query fees ds) :
    Every fuel j xs ms ps (requests items (ops r)) := by
  obtain ⟨us,go,matchWindows,checked⟩ := cert.visits
  exact ⟨us,go,matchWindows,fun _ _ hit => indexed checked hit⟩

theorem settled
    (cert : CodeC10PrincipalLedger.Certified c fuel j xs ms items ps r s query fees ds)
    (paid : settle query fees auth s bank (windows ps) ds = some out) :
    out.requests.map Request.op = ops r ∧ Exact bank out.ledger (ops r) ∧
      Every fuel j xs ms ps out.requests := by
  have same := Option.some.inj ((CodeC10GuestLedger.accepted.mp paid).1.symm.trans cert.decoded)
  exact ⟨(cert.ledger paid).1,(cert.ledger paid).2,same.symm ▸ replayed cert⟩

end SoraSwap.CodeC10NumericAsset
