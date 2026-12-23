/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10IntervalOutput
import SoraSwap.N3xIntent

/-!
Additional response policy for the three n3x hub writers. Determine every
field from the route, including zero quantities and the claim recipient.
The native receipt must independently authenticate this ticket. Use the
complete assembled response, including native and guest bytes.
-/
namespace SoraSwap.CodeC10HubPrivacy
open N3xIntent (Route route named)
open CodeC10IntervalOutput (Hidden hidden)
open CodeC10ArgumentOutput (patterns clear representations selected covers Field actual)
open CodeC10Intervals (starts)
open AssetIntent (Ticket)
open AssetValues (Value Values)
open IdSyntax (Profile)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)
open ClientEcho (utf8)

def Matches (t : Ticket) (r : Route) :=
  t.contract = "n3x.n3x_hub" ∧ t.root = r.name ∧ t.signature = r.signature ∧
  t.fields "entrypoint" = some t.method ∧ t.fields "contract_address" = some t.address ∧
  AssetPayload.read t.signature (t.fields "payload") = some t.args

instance (t : Ticket) (r : Route) : Decidable (Matches t r) := by
  unfold Matches
  infer_instance

def collect (p : Profile) (d : UInt16) (c : Codecs) (t : Ticket) : Option (List Bytes) := do
  let r ← route t.root
  guard (Matches t r)
  let vs ← AssetValues.decode t.args t.signature.params
  patterns p d c vs r.signature.keys

def screen (p : Profile) (d : UInt16) (c : Codecs) (t : Ticket) (raw : Bytes) :=
  (collect p d c t).any fun ns => starts (clear ns) raw

def Private (p : Profile) (d : UInt16) (c : Codecs) (t : Ticket) (raw : Bytes) :=
  ∃ r vs, Matches t r ∧ AssetValues.decode t.args t.signature.params = some vs ∧
    ∀ key ∈ r.signature.keys, ∃ v wire,
      vs.lookup key = some v ∧ t.args.lookup key = some v.text ∧ v.text ≠ "" ∧
      MixedAtom.Verified p d v wire ∧ Hidden (representations c v wire) raw

variable {p : Profile} {d : UInt16} {c : Codecs} {t : Ticket} {r : Route} {vs : Values}
  {raw bs view part wire : Bytes} {keys : List String} {key value form : String}

private theorem sufficient
    (ready : ∀ k ∈ keys, ∃ v wire, vs.lookup k = some v ∧ v.text ≠ "" ∧
      MixedAtom.Verified p d v wire ∧ Hidden (representations c v wire) raw) :
    ∃ ns, patterns p d c vs keys = some ns ∧ Hidden ns raw := by
  induction keys with
  | nil => exact ⟨[],rfl,fun _ h => by contradiction⟩
  | cons k ks ih =>
    obtain ⟨v,b,get,nonempty,verified,first⟩ := ready k List.mem_cons_self
    obtain ⟨ns,got,rest⟩ := ih fun key mem => ready key (List.mem_cons_of_mem _ mem)
    refine ⟨representations c v b ++ ns,?_,fun needle mem =>
      (List.mem_append.mp mem).elim (first needle) (rest needle)⟩
    simp [patterns,get,nonempty,verified.stored,got,guard]

theorem screened : screen p d c t raw = true ↔ Private p d c t raw := by
  simp only [screen,Option.any_eq_true,hidden]
  constructor
  · rintro ⟨ns,checked,safe⟩
    simp only [collect,bind,Option.bind_eq_some_iff] at checked
    obtain ⟨r,_,_,test,vs,typed,complete⟩ := checked
    simp [guard] at test
    refine ⟨r,vs,test,typed,?_⟩
    intro k mem
    obtain ⟨v,b,get,ne,enc,inside⟩ := selected complete mem
    obtain ⟨_,text,parsed⟩ := AssetValues.field typed get
    exact ⟨v,b,get,text,ne,(MixedAtom.exact parsed).mp enc,fun a hit => safe a (inside a hit)⟩
  · rintro ⟨r,vs,ok,typed,safe⟩
    have name : route t.root = some r := by rw [ok.2.1,named]
    have ready : ∀ k ∈ r.signature.keys, ∃ v wire, vs.lookup k = some v ∧ v.text ≠ "" ∧
        MixedAtom.Verified p d v wire ∧ Hidden (representations c v wire) raw := by
      intro k mem
      obtain ⟨v,b,get,_,rest⟩ := safe k mem
      exact ⟨v,b,get,rest⟩
    obtain ⟨ns,checked,protectedBytes⟩ := sufficient ready
    exact ⟨ns,by simp [collect,name,ok,typed,guard,checked],protectedBytes⟩

theorem matching (h : Matches t r) :
    (t.args.map Prod.fst).Nodup ∧
      (∀ k, (∃ s, (k,s) ∈ t.args) ↔ k ∈ r.signature.keys) ∧
      (∀ k s, t.args.lookup k = some s ↔ (k,s) ∈ t.args) := by
  obtain ⟨_,_,sig,_,_,read⟩ := h
  rw [sig] at read
  have sane : r.signature.keys.Nodup ∧ ∀ k ∈ r.signature.keys, ':' ∉ BodyCodec.quote k := by
    cases r <;> decide +kernel
  obtain ⟨distinct,every,_⟩ := AssetPayload.exact_fields sane.1 sane.2 read
  exact ⟨distinct,every,fun _ _ => AssetPayload.lookup sane.1 sane.2 read⟩

theorem complete (ok : screen p d c t raw = true) :
    (t.args.map Prod.fst).Nodup ∧
    (∀ k, (∃ s, (k,s) ∈ t.args) ↔ k ∈ t.signature.keys) ∧
    ∀ k s, (k,s) ∈ t.args → ∃ v wire,
      (⟨k,v.kind⟩ : AssetABI.Param) ∈ t.signature.params ∧ v.text = s ∧ s ≠ "" ∧
      MixedAtom.Verified p d v wire ∧ Hidden (representations c v wire) raw := by
  obtain ⟨r,vs,h,typed,safe⟩ := screened.mp ok
  obtain ⟨distinct,keys,lookup⟩ := matching h
  refine ⟨distinct,by rw [h.2.2.1]; exact keys,?_⟩
  intro k s mem
  obtain ⟨v,b,get,text,rest⟩ := safe k ((keys k).mp ⟨s,mem⟩)
  cases Option.some.inj (((lookup k s).mpr mem).symm.trans text)
  exact ⟨v,b,(AssetValues.field typed get).1,rfl,rest⟩

theorem installed {n : Nat} {run : CodeC10Exposure.Run n CodeC10HostFrame.Word}
    {a : AssetPermit.Approval n} {j : CodeC10GuestCalls.Invocation} {e : CodeC10ArgumentBrowser.Seed}
    {delivery : BrowserSubmission.Delivery (run.p.context a.ticket.key)}
    (ok : screen p d c a.ticket raw = true)
    (typed : AssetValues.decode a.ticket.args a.ticket.signature.params = some vs)
    (bound : CodeC10ArgumentBrowser.Bound p d delivery a.ticket vs e j)
    (present : key ∈ a.ticket.signature.keys) :
    ∃ v wire, Field p d j a.ticket vs key v wire ∧ Hidden (representations c v wire) raw := by
  obtain ⟨r,_,matchTicket,typed',safe⟩ := screened.mp ok
  cases Option.some.inj (typed.symm.trans typed')
  rw [matchTicket.2.2.1] at present
  obtain ⟨v,b,get,_,ne,verified,hiddenBytes⟩ := safe key present
  exact ⟨v,b,actual (r := run) (a := a) typed bound get ne verified.stored,hiddenBytes⟩

theorem blockedText
    (member : (key,value) ∈ t.args) (nonempty : form ≠ "")
    (encoded : form = value ∨ form = c.jsonEscape value ∨ form = c.urlQuote value ∨
      form = c.base64 value)
    (cut : List.IsInfix bs raw) (seen : CurlRelease.Reading bs view)
    (fragment : List.IsInfix part view) (exposed : List.IsInfix (utf8 form) part) :
    screen p d c t raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨v,b,_,rfl,_,_,safe⟩ := (complete ok).2.2 key value member
  exact safe _ (covers nonempty encoded) bs cut view part seen fragment exposed

theorem blockedWire {v : Value}
    (typed : AssetValues.decode t.args t.signature.params = some vs)
    (arg : vs.lookup key = some v)
    (encoded : MixedAtom.encode p d (NumericRecord.atom v) = some wire)
    (cut : List.IsInfix bs raw) (seen : CurlRelease.Reading bs view)
    (fragment : List.IsInfix part view) (exposed : List.IsInfix wire part) :
    screen p d c t raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨r,_,h,typed',safe⟩ := screened.mp ok
  cases Option.some.inj (typed.symm.trans typed')
  have hit : key ∈ t.signature.keys :=
    List.mem_map.mpr ⟨_,(AssetValues.field typed arg).1,rfl⟩
  rw [h.2.2.1] at hit
  obtain ⟨_,_,get,_,_,enc,excluded⟩ := safe key hit
  cases Option.some.inj (arg.symm.trans get)
  cases Option.some.inj (encoded.symm.trans enc.stored)
  exact excluded _ List.mem_cons_self bs cut view part seen fragment exposed

theorem missing (declared : key ∈ t.signature.keys)
    (absent : t.args.lookup key = none) : screen p d c t raw = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨_,_,h,_,safe⟩ := screened.mp ok
  rw [h.2.2.1] at declared
  obtain ⟨_,_,_,hit,_⟩ := safe key declared
  cases absent.symm.trans hit

end SoraSwap.CodeC10HubPrivacy
