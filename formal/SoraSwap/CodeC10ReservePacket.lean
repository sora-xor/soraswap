/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ReserveTrace

/-! Read the final transfer with the principal memory policy. Keep the
encoded operands for comparing the initial guest table and both scalar
records with the bytes actually loaded by the C10 transfer decoder. -/
namespace SoraSwap.CodeC10ReservePacket
open CodeC10StateTrace (Edge Reached)
open CodeC10GuestCalls (Invocation)
open CodeC10ReserveTrace (Route)
open CodeC10PrincipalBatch (Policy frame)
open CodeC10PrincipalFrame (issue inputs fields)
open CodeC10PrincipalValue (Context Meaning)
open CodeC10ArgumentBytes (envelope)
open CodeC10Guest (current)
open CodeC10GuestQueue (Window)
open NoritoChecksum (Bytes)

structure Packet where
  source : Bytes
  destination : Bytes
  asset : Bytes
  amount : Bytes

def slot (x : Edge) (i : Nat) :=
  envelope x.before.space.mem (current x.before i).toNat

def window (x : Edge) : Window := ⟨x.id,current x.before⟩
def scope (j : Invocation) (m : Policy) (x : Edge) :=
  frame ⟨j,CodeC10StateTrace.visit x⟩ m x.before

def load (x : Edge) : Option Packet := do
  return ⟨← slot x 10,← slot x 11,← slot x 12,← slot x 13⟩

variable {n : Nat} {j : Invocation} {m : Policy} {xs : List Edge} {x : Edge}
  {p : Packet} {c : Context n} {src dst : Fin n} {asset q : Nat}

def actual (j : Invocation) (m : Policy) (c : Context n) (x : Edge) := do
  let r ← issue c (scope j m x) (window x)
  guard (r.home = none ∧ r.dataspace = none)
  return r.op

def capture (j : Invocation) (m : Policy) (c : Context n) (o : Ledger.Op n) : Option Packet := do
  let xs ← CodeC10ReserveTrace.check j
  let x ← xs[14]?
  let p ← load x
  guard (CodeC10ArgumentStart.arguments j.regs j.mem = some [p.amount])
  guard (actual j m c x = some o)
  return p

structure Loaded (x : Edge) (p : Packet) : Prop where
  source : slot x 10 = some p.source
  destination : slot x 11 = some p.destination
  asset : slot x 12 = some p.asset
  amount : slot x 13 = some p.amount

theorem loaded (ok : load x = some p) : Loaded x p := by
  simp only [load,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨_,s,_,d,_,a,_,q,rfl⟩ := ok
  exact ⟨s,d,a,q⟩

theorem raw {v : CodeC10HostFrame.Value n} {i : Nat} {bs : Bytes}
    (hit : slot x i = some bs)
    (ok : (CodeC10PrincipalFrame.decoder c (scope j m x) (current x.before)).read
      (current x.before i) = some v) : Meaning c bs v := by
  simp only [CodeC10PrincipalFrame.decoder,CodeC10PrincipalValue.read,bind,
    Option.bind_eq_some_iff] at ok
  obtain ⟨_,_,a,read,_,_,meaning⟩ := ok
  have same : slot x i = some a := read
  cases Option.some.inj (same.symm.trans hit)
  exact CodeC10PrincipalValue.canonical meaning

structure Decoded (c : Context n) (p : Packet) (src dst : Fin n) (a q : Nat) : Prop where
  sender : Meaning c p.source (.account src)
  recipient : Meaning c p.destination (.account dst)
  coin : Meaning c p.asset (.asset a)
  units : Meaning c p.amount (.amount q)

theorem decode (hit : Loaded x p) (id : x.id = 0x2c)
    (ok : actual j m c x = some ⟨asset,.transfer src dst q⟩) :
    inputs (scope j m x) (window x) ∧
    fields c (scope j m x) (window x) ⟨⟨asset,.transfer src dst q⟩,none,none⟩ ∧
    Decoded c p src dst asset q := by
  simp only [actual,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨⟨o,h,d⟩,sent,_,clean,rfl⟩ := ok
  simp [guard] at clean
  obtain ⟨rfl,rfl⟩ := clean
  have ⟨safe,values⟩ := CodeC10PrincipalFrame.accepted sent
  refine ⟨safe,values,?_⟩
  simp only [issue,window,id,CodeC10HostFrame.decode,bind,pure,Option.bind_eq_some_iff,
    Option.some.injEq,CodeC10HostFrame.Request.mk.injEq,Ledger.Op.mk.injEq,
    Ledger.Action.transfer.injEq] at sent
  obtain ⟨_,_,s,one,t,two,a,three,qty,four,_,_,⟨rfl,rfl,rfl,rfl⟩,_,_⟩ := sent
  unfold CodeC10HostFrame.Decoder.account at one two
  unfold CodeC10HostFrame.Decoder.asset at three
  unfold CodeC10HostFrame.Decoder.amount at four
  simp only [bind,Option.bind_eq_some_iff] at one two three four
  obtain ⟨v,read,eq⟩ := one
  obtain ⟨w,read',eq'⟩ := two
  obtain ⟨y,assetRead,assetEq⟩ := three
  obtain ⟨z,amountRead,amountEq⟩ := four
  cases v <;> try contradiction
  cases w <;> try contradiction
  cases y <;> try contradiction
  cases z <;> try contradiction
  cases Option.some.inj eq
  cases Option.some.inj eq'
  cases Option.some.inj assetEq
  cases Option.some.inj amountEq
  exact ⟨raw hit.source read,raw hit.destination read',raw hit.asset assetRead,
    raw hit.amount amountRead⟩

structure Issued (j : Invocation) (m : Policy) (c : Context n) (p : Packet)
    (src dst : Fin n) (a q : Nat) : Prop where
  call : ∃ xs x, Route j xs ∧ xs[14]? = some x ∧ x.cut = 82 ∧ x.id = 0x2c ∧
    Reached j x ∧ Loaded x p ∧ inputs (scope j m x) (window x) ∧
    fields c (scope j m x) (window x) ⟨⟨a,.transfer src dst q⟩,none,none⟩
  argument : CodeC10ArgumentStart.arguments j.regs j.mem = some [p.amount]
  decoded : Decoded c p src dst a q

theorem issued (ok : capture j m c ⟨asset,.transfer src dst q⟩ = some p) :
    Issued j m c p src dst asset q := by
  simp only [capture,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨ys,pass,v,hit,_,wire,_,arg,_,sent,rfl⟩ := ok
  simp [guard] at arg sent
  have good := CodeC10ReserveTrace.route pass
  obtain ⟨e,at14,cut,id,reached,_⟩ := CodeC10ReserveTrace.transfer good
  have eq := Option.some.inj (at14.symm.trans hit)
  subst v
  have data := loaded wire
  obtain ⟨allowed,typed,exact⟩ := decode data id sent
  exact ⟨⟨ys,e,good,at14,cut,id,reached,data,allowed,typed⟩,arg,exact⟩

end SoraSwap.CodeC10ReservePacket
