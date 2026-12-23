/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmPosting
import SoraSwap.CodeC10DlmmDisclosure

/-!
Read the four pointer envelopes at each transfer before the host consumes
them. Keep the bytes internal to the disclosure check. A second scan spans
the surrounding reads, all payment fields and the original return bytes.
-/
namespace SoraSwap.CodeC10DlmmPackets
open CodeC10PrincipalTree (Visit)
open CodeC10PrincipalBatch (Policy frame)
open CodeC10PrincipalFrame (field)
open CodeC10PrincipalValue (context Context Meaning)
open CodeC10HostFrame (Request Value)
open CodeC10HostQueue (Origin)
open CodeC10GuestQueue (Settings)
open CodeC10DlmmOperands (Transfer Decoded)
open CodeC10DeliveryPacket (state)
open CodeC10Guest (State)
open CodeC10ArgumentBytes (envelope slice)
open CodeC10GuestCalls (Invocation)
open CodeC10DlmmChild (Dispatch)
open CodeC10DlmmSequence (Bundle)
open CodeC10DlmmWitness (Evidence)
open CodeC10DlmmDisclosure (Protected)
open AssetInstruction (Resolution)
open StateCell (Codec)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)

structure Packet where
  source : Bytes
  destination : Bytes
  asset : Bytes
  amount : Bytes

def Packet.bytes (p : Packet) := p.source ++ p.destination ++ p.asset ++ p.amount

def read (a : Visit) : Option Packet := do
  let s ← state a.guest a.event.cut
  let get := fun i => envelope s.space.mem (a.event.regs i).toNat
  return ⟨← get 10,← get 11,← get 12,← get 13⟩

variable {n : Nat}

def Field (c : Context n) (a : Visit) (s : State) (i : Nat) (v : Value n) (raw : Bytes) :=
  let ptr := (a.event.regs i).toNat
  envelope s.space.mem ptr = some raw ∧ raw.length ≤ 336 ∧
  slice s.space.mem ptr raw.length = raw ∧ Meaning c raw v

def Fields (c : Context n) (a : Visit) (s : State) (r : Request n) (p : Packet) :=
  ∃ x y q, r.op.action = .transfer x y q ∧
    Field c a s 10 (.account x) p.source ∧ Field c a s 11 (.account y) p.destination ∧
    Field c a s 12 (.asset r.op.asset) p.asset ∧ Field c a s 13 (.amount q) p.amount

variable {codec : Codec} {ρ : Resolution n} {a : Visit} {s : State} {c : Context n}
    {m : Policy} {o : Origin} {d : Settings n} {r : Request n} {i : Nat}
    {v : Value n} {raw : Bytes} {p : Packet}

theorem parses (typed : Meaning c raw v) :
    ∃ tag payload, PointerEnvelope.parse raw = some (tag,payload) := by
  cases typed with
  | display =>
    exact ⟨_,_,PointerEnvelope.exact.mpr ⟨by unfold PointerEnvelope.Fits; decide,rfl⟩⟩
  | amount valid _ _ _ => exact ⟨_,_,PointerEnvelope.exact.mpr ⟨NumericFrame.fits valid,rfl⟩⟩
  | account valid _ | asset valid _ | domain valid =>
    exact ⟨_,_,PointerEnvelope.exact.mpr ⟨IdentifierFrame.fits valid,rfl⟩⟩

theorem observed (ok : field c (frame a m s) a.event.regs i v) :
    ∃ raw, Field c a s i v raw := by
  obtain ⟨_,_,_,_,_,bs,_,size,bytes,meaning⟩ := ok
  exact ⟨bs,CodeC10ArgumentBytes.checked.mpr ⟨size,bytes,parses meaning⟩,size,bytes,meaning⟩

theorem recorded (step : Transfer codec ρ a m o d s r) :
    ∃ p, read a = some p ∧ Fields (context codec.profile codec.network ρ) a s r p := by
  obtain ⟨x,y,q,op,src,dst,asset,amount⟩ := step.operands
  obtain ⟨u,source⟩ := observed src
  obtain ⟨v,target⟩ := observed dst
  obtain ⟨w,token⟩ := observed asset
  obtain ⟨z,price⟩ := observed amount
  refine ⟨⟨u,v,w,z⟩,?_,x,y,q,op,source,target,token,price⟩
  simp only [read,step.ran,Option.bind_eq_bind,Option.bind_some,source.1,target.1,token.1,price.1]
  rfl

variable {us : List Visit} {ms : List Policy} {os : List Origin}
    {ds : List (Settings n)} {rs : List (Request n)} {ps : List Packet}

structure Captured (codec : Codec) (ρ : Resolution n) (us : List Visit) (ms : List Policy)
    (os : List Origin) (ds : List (Settings n)) (rs : List (Request n)) (ps : List Packet) : Prop where
  readback : us.mapM read = some ps
  count : ps.length = rs.length
  indexed : ∀ (i : Nat) r, rs[i]? = some r →
    ∃ a m o d s p, us[i]? = some a ∧ ms[i]? = some m ∧ os[i]? = some o ∧
      ds[i]? = some d ∧ ps[i]? = some p ∧ Transfer codec ρ a m o d s r ∧
      read a = some p ∧ Fields (context codec.profile codec.network ρ) a s r p

theorem aligned (ok : us.mapM read = some ps) :
    ps.length = us.length ∧ ∀ (i : Nat) a, us[i]? = some a →
      ∃ p, ps[i]? = some p ∧ read a = some p := by
  induction us generalizing ps with
  | nil => simp at ok; simp [ok.symm]
  | cons a us ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at ok
    obtain ⟨p,one,tail,more,rfl⟩ := ok
    obtain ⟨len,each⟩ := ih more
    refine ⟨by simp [len],?_⟩
    intro i b hit
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨_,rfl,one⟩
    | succ i => exact each i b hit

theorem captured (values : Decoded codec ρ us ms os ds rs) (pass : us.mapM read = some ps) :
    Captured codec ρ us ms os ds rs ps := by
  obtain ⟨len,each⟩ := aligned pass
  refine ⟨pass,len.trans values.length,?_⟩
  intro i r hit
  obtain ⟨a,m,o,d,s,atA,atM,atO,atD,step⟩ := values.indexed i r hit
  obtain ⟨p,atP,saw⟩ := each i a atA
  obtain ⟨other,also,typed⟩ := recorded step
  cases Option.some.inj (also.symm.trans saw)
  exact ⟨a,m,o,d,s,p,atA,atM,atO,atD,atP,step,saw,typed⟩

/-- Insert the ordered wire records just before the returned pointer.
    The original output is checked independently and remains unchanged. -/
def joined (left : Bytes) (ps : List Packet) (raw : Bytes) :=
  left ++ ps.flatMap Packet.bytes ++ raw.drop left.length

def screen (bs : List Bundle) (fs : List Evidence) (codes : Codecs) (keys : Credentials)
    {pop : Population} (es : List (Event pop)) (idle : List Nat) (texts : List String)
    (left : Bytes) (ps : List Packet) (raw : Bytes) : Bool :=
  let full := joined left ps raw
  CodeC10Intervals.check codes keys es idle texts full &&
    CodeC10DlmmSequence.screen bs full && CodeC10DlmmWitness.screen fs full

variable {bs : List Bundle} {fs : List Evidence} {codes : Codecs} {keys : Credentials}
    {pop : Population} {es : List (Event pop)} {idle : List Nat} {texts : List String}
    {left right cut : Bytes}

theorem inserted : joined left ps (left ++ right) = left ++ ps.flatMap Packet.bytes ++ right := by
  simp [joined]

theorem screened (pass : screen bs fs codes keys es idle texts left ps raw = true) :
    Protected bs fs codes keys es idle texts (joined left ps raw) := by
  simp only [screen,Bool.and_eq_true,CodeC10DlmmSequence.screened] at pass
  obtain ⟨⟨scanned,history⟩,pairs⟩ := pass
  have full := (PrivateCoverage.scan_iff.mp (CodeC10Intervals.accepted.mp scanned (joined left ps raw) (by simp))).1
  refine ⟨⟨full,?_,?_⟩,history,fun _ mem _ hit =>
    CodeC10DlmmWitness.protectedBytes pairs mem hit,scanned⟩
  · intro part pre
    exact (CodeC10Intervals.safe scanned pre.isInfix).1
  · intro part pre t mem s ne form
    have absent := (CodeC10Intervals.safe scanned pre.isInfix).2 t mem s ne form
    exact ⟨absent _ _ .literal (by simp),absent _ _ .decoded (by simp)⟩

theorem denied (hit : List.IsInfix cut (joined left ps raw))
    (refused : CodeC10Intervals.check codes keys es idle texts cut = false) :
    screen bs fs codes keys es idle texts left ps raw = false := by
  apply Bool.eq_false_iff.mpr
  intro pass
  rw [CodeC10Intervals.narrow (screened pass).intervals hit] at refused
  contradiction

end SoraSwap.CodeC10DlmmPackets
