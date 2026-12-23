/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentPayment

/-! Offline output policy for individually named fields of the posted
writer call. Resolve names against the entry state. Do not silently omit
an unknown value or an envelope that cannot be reconstructed. -/
namespace SoraSwap.CodeC10ArgumentOutput
open CodeC10ArgumentPayment (Paid)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestSequence (Part)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open CodeC10Guest (execute current)
open IdSyntax (Profile)
open NoritoChecksum (Bytes)
open ResponseTokens (Codecs forms)
open AssetValues (Value Values)
open AssetIntent (Ticket)
open ClientEcho (Credentials utf8)
open MultiSigner (events Call)
open PostedHistory (posted batch)

def representations (c : Codecs) (v : Value) (wire : Bytes) :=
  wire :: (((forms c v.text).filter fun s => !s.isEmpty).map utf8)

def patterns (p : Profile) (d : UInt16) (c : Codecs) (vs : Values) :
    List String → Option (List Bytes)
  | [] => some []
  | key :: keys => do
    let v ← vs.lookup key
    guard (v.text ≠ "")
    let wire ← MixedAtom.encode p d (NumericRecord.atom v)
    let rest ← patterns p d c vs keys
    return representations c v wire ++ rest

def clear (ns : List Bytes) (raw : Bytes) :=
  (List.range (raw.length+1)).all fun i =>
    let before := raw.take i
    let decoded := OutputEscapes.decode before
    ns.all fun needle =>
      decide (¬List.IsInfix needle before ∧ ¬List.IsInfix needle decoded)

variable {n : Nat} {p : Profile} {d : UInt16} {c : Codecs} {vs : Values} {keys : List String}
  {key : String} {ns : List Bytes} {raw wire : Bytes} {v : Value}

theorem selected (ok : patterns p d c vs keys = some ns) (hit : key ∈ keys) :
    ∃ v wire, vs.lookup key = some v ∧ v.text ≠ "" ∧
      MixedAtom.encode p d (NumericRecord.atom v) = some wire ∧
      ∀ needle ∈ representations c v wire, needle ∈ ns := by
  induction keys generalizing ns with
  | nil => contradiction
  | cons name keys ih =>
    simp only [patterns,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
    obtain ⟨x,get,_,ne,b,enc,rs,rest,rfl⟩ := ok
    simp [guard] at ne
    rcases List.mem_cons.mp hit with rfl | tail
    · exact ⟨x,b,get,ne,enc,fun _ mem => List.mem_append_left _ mem⟩
    obtain ⟨y,w,idx,good,eq,mem⟩ := ih rest tail
    exact ⟨y,w,idx,good,eq,fun _ h => List.mem_append_right _ (mem _ h)⟩

theorem excludes (clean : clear ns raw) {needle bs : Bytes}
    (member : needle ∈ ns) (earlier : List.IsPrefix bs raw) :
    ¬List.IsInfix needle bs ∧ ¬List.IsInfix needle (OutputEscapes.decode bs) := by
  obtain ⟨suffix,rfl⟩ := earlier
  have hit := List.all_eq_true.mp clean bs.length (List.mem_range.mpr (by simp; omega))
  have pass := of_decide_eq_true (List.all_eq_true.mp hit needle member)
  simpa using pass

theorem covers {s : String} (nonempty : s ≠ "")
    (form : s = v.text ∨ s = c.jsonEscape v.text ∨ s = c.urlQuote v.text ∨ s = c.base64 v.text) :
    utf8 s ∈ representations c v wire := by
  refine List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨s,?_,rfl⟩))
  simp [forms,nonempty,form]

def read (p : Profile) (d : UInt16) (j : Invocation) (r : Run n Word) := do
  let [b] := posted r.s r.xs | none
  let (k,req) ← b.tag
  let t ← WriterBody.restore r.d.users k req
  let state ← execute j.ctx j.root j.regs j.mem 0
  let fields ← CodeC10ArgumentRecord.restore p d t.signature.params (current state) state.space.mem
  return (t,fields)

def release (p : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (c : Codecs) (credentials : Credentials) (idle : List Nat) (texts keys : List String)
    (left right : List Part) : Option Bytes := do
  let (_,fields) ← read p d j r
  let ns ← patterns p d c fields keys
  let raw ← CodeC10GuestSequence.check c credentials (events r.xs) idle texts
    (left ++ .guest j :: right)
  guard (clear ns raw)
  return raw

variable {j : Invocation} {r : Run n Word} {call : Call n} {a : AssetPermit.Approval n}
  {req : CanonicalRequest.Accepted} {e : CodeC10ArgumentBrowser.Seed}
  {delivery : BrowserSubmission.Delivery (r.p.context a.ticket.key)}

theorem loaded (one : posted r.s r.xs = [batch call]) (id : call.tag = some (a.ticket.key,req))
    (paid : Paid p d e j r call a req delivery) :
    ∃ vs, read p d j r = some (a.ticket,vs) ∧
      AssetValues.decode a.ticket.args a.ticket.signature.params = some vs ∧
      CodeC10ArgumentBrowser.Bound p d delivery a.ticket vs e j := by
  obtain ⟨vals,typed,recovered,bound⟩ := paid.fields
  have tag : (batch call).tag = some (a.ticket.key,req.val) := by rw [batch,id]; rfl
  refine ⟨vals,?_,typed,bound⟩
  simp only [read,one,tag,paid.ticket,Option.bind_eq_bind,Option.bind_some]
  obtain ⟨s,ran,decoded⟩ := Option.bind_eq_some_iff.mp recovered
  simp [ran,decoded]

def Field (p : Profile) (d : UInt16) (j : Invocation) (t : Ticket)
    (vs : Values) (key : String) (v : Value) (wire : Bytes) :=
  vs.lookup key = some v ∧ t.args.lookup key = some v.text ∧ v.text ≠ "" ∧
  (⟨key,v.kind⟩ : AssetABI.Param) ∈ t.signature.params ∧
  MixedAtom.Verified p d v wire ∧
  ∃ i w, vs[i]? = some (key,v) ∧
    CodeC10WordMemory.load j.mem ((j.regs 10).toNat + 8*i) = w ∧
    CodeC10ArgumentBytes.envelope j.mem w.toNat = some wire

theorem actual (typed : AssetValues.decode a.ticket.args a.ticket.signature.params = some vs)
    (bound : CodeC10ArgumentBrowser.Bound p d delivery a.ticket vs e j)
    (get : vs.lookup key = some v) (ne : v.text ≠ "")
    (enc : MixedAtom.encode p d (NumericRecord.atom v) = some wire) :
    Field p d j a.ticket vs key v wire := by
  obtain ⟨l,h,eq,_⟩ := List.lookup_eq_some_iff.mp get
  have mem : (key,v) ∈ vs := by rw [eq]; simp
  obtain ⟨i,hit⟩ := List.getElem?_of_mem mem
  obtain ⟨_,_,_,_,_,_,⟨o,count,rfl,live⟩,_⟩ := bound
  obtain ⟨text,w,b,_,_,word,envelope,verified⟩ := live.field i key v hit
  cases Option.some.inj (verified.stored.symm.trans enc)
  exact ⟨get,text,ne,(AssetValues.field typed get).1,verified,i,w,hit,word,envelope⟩

def Guarded (p : Profile) (d : UInt16) (j : Invocation) (r : Run n Word) (t : Ticket) :=
  ∃ vs, read p d j r = some (t,vs) ∧ AssetValues.decode t.args t.signature.params = some vs ∧
    ∀ c k idle texts keys left right raw,
      release p d j r c k idle texts keys left right = some raw →
      CodeC10GuestSequence.check c k (events r.xs) idle texts (left ++ .guest j :: right) =
        some raw ∧
      (∀ bs, List.IsPrefix bs raw → PrivateCoverage.Protected (r.p.secret t.key) bs ∧
        ∀ view part, CurlRelease.Reading bs view → List.IsInfix part view →
          ∀ word, SignerSpelling.Spelling (r.p.secret t.key) word → ¬ List.IsInfix word part) ∧
      ∀ key ∈ keys, ∃ v wire, Field p d j t vs key v wire ∧
        ∀ needle ∈ representations c v wire, ∀ bs, List.IsPrefix bs raw →
          ¬List.IsInfix needle bs ∧ ¬List.IsInfix needle (OutputEscapes.decode bs)

theorem guarded (one : posted r.s r.xs = [batch call]) (id : call.tag = some (a.ticket.key,req))
    (paid : Paid p d e j r call a req delivery)
    (used : CredentialBinding.Uses (events r.xs) a.ticket.key) :
    Guarded p d j r a.ticket := by
  obtain ⟨vals,opened,typed,bound⟩ := loaded one id paid
  refine ⟨vals,opened,typed,?_⟩
  intro c k idle texts keys left right raw pass
  simp only [release,opened,bind,pure,Option.bind_some,Option.bind_eq_some_iff] at pass
  obtain ⟨needles,selectedNames,bs,scanned,_,safe,eq⟩ := pass
  cases Option.some.inj eq
  simp [guard] at safe
  refine ⟨scanned,fun _ earlier => CodeC10GuestSequence.secrets scanned earlier (.inl used),?_⟩
  intro key hit
  obtain ⟨v,b,got,nonempty,enc,covered⟩ := selected selectedNames hit
  exact ⟨v,b,actual typed bound got nonempty enc,
    fun needle member _ earlier => excludes safe (covered needle member) earlier⟩

variable {credentials : Credentials} {idle : List Nat} {texts : List String}
  {left right : List Part} {t : Ticket}

theorem missing (ok : Guarded p d j r t) (hit : key ∈ keys)
    (absent : t.args.lookup key = none) :
    release p d j r c credentials idle texts keys left right = none := by
  cases h : release p d j r c credentials idle texts keys left right with
  | none => rfl
  | some raw =>
    obtain ⟨_,_,_,pass⟩ := ok
    obtain ⟨_,_,field,_⟩ := (pass _ _ _ _ _ _ _ _ h).2.2 key hit
    have found := field.2.1
    rw [absent] at found
    contradiction

theorem text (ok : Guarded p d j r t) (hit : key ∈ keys)
    (pass : release p d j r c credentials idle texts keys left right = some raw)
    {value form : String} (signed : t.args.lookup key = some value) (nonempty : form ≠ "")
    (encoded : form = value ∨ form = c.jsonEscape value ∨ form = c.urlQuote value ∨
      form = c.base64 value) {bs : Bytes} (earlier : List.IsPrefix bs raw) :
    ¬List.IsInfix (utf8 form) bs ∧ ¬List.IsInfix (utf8 form) (OutputEscapes.decode bs) := by
  obtain ⟨_,_,_,good⟩ := ok
  obtain ⟨_,_,field,exclude⟩ := (good _ _ _ _ _ _ _ _ pass).2.2 key hit
  cases Option.some.inj (field.2.1.symm.trans signed)
  exact exclude _ (covers nonempty encoded) _ earlier

theorem binary (ok : Guarded p d j r t) (hit : key ∈ keys)
    (pass : release p d j r c credentials idle texts keys left right = some raw) :
    ∃ vs v wire, read p d j r = some (t,vs) ∧ Field p d j t vs key v wire ∧
      ∀ bs, List.IsPrefix bs raw →
        ¬List.IsInfix wire bs ∧ ¬List.IsInfix wire (OutputEscapes.decode bs) := by
  obtain ⟨vs,loaded,_,good⟩ := ok
  obtain ⟨v,b,field,exclude⟩ := (good _ _ _ _ _ _ _ _ pass).2.2 key hit
  exact ⟨vs,v,b,loaded,field,exclude b (List.mem_cons_self ..)⟩

end SoraSwap.CodeC10ArgumentOutput
