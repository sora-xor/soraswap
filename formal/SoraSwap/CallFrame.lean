/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CallArtifact
import SoraSwap.IdentifierBody

/-! Bare compact ContractInvocation and Executable.ContractCall. String spellings and code bytes are retained exactly. The optional record has its own count. -/
namespace SoraSwap.CallFrame

open NoritoChecksum (Bytes little)
open CompactField (pack split short separated)
open ClientEcho (utf8)

structure Call where
  address : String
  code : Bytes
  entrypoint : String
  arguments : Option Bytes
  deriving DecidableEq, Repr

def counted (bs : Bytes) := little 8 bs.length ++ bs

def option : Option Bytes → Bytes
  | none => [0]
  | some bs => 1 :: pack (counted bs)

def argument (bs : Bytes) : Option Bytes :=
  if bs.head? = some 1 then some ((split (bs.drop 1)).1.drop 8) else none

def invocation (x : Call) :=
  pack (pack (utf8 x.address)) ++ (pack x.code ++
    (pack (pack (utf8 x.entrypoint)) ++ pack (option x.arguments)))

def executable (x : Call) := little 4 1 ++ pack (invocation x)

def unframe (raw : Bytes) := (split (raw.drop 4)).1

def read (bs : Bytes) : Option Call := do
  let a := split bs
  let h := split a.2
  let e := split h.2
  let r := split e.2
  let address ← IdentifierBody.string a.1
  let method ← IdentifierBody.string e.1
  return ⟨address,h.1,method,argument r.1⟩

def Bounded (xs : Option Bytes) := (xs.map List.length).getD 0 ≤ 4659

instance (xs : Option Bytes) : Decidable (Bounded xs) := by unfold Bounded; infer_instance

def Fits (x : Call) :=
  x.code.length = 32 ∧ Bounded x.arguments ∧ (invocation x).length < 16384

instance (x : Call) : Decidable (Fits x) := by unfold Fits; infer_instance

def parse (raw : Bytes) : Option Call := do
  let x ← read (unframe raw)
  if Fits x ∧ executable x = raw then some x else none

variable {x y : Call} {raw : Bytes} {args : Option Bytes}

theorem counted_length (bs : Bytes) : (counted bs).length = 8 + bs.length := by
  rw [counted,List.length_append,NoritoChecksum.length]

theorem option_limit (ok : Bounded args) : (option args).length ≤ 4670 := by
  cases args with
  | none => decide
  | some bs =>
    change bs.length ≤ 4659 at ok
    have h := short (counted bs)
    rw [counted_length] at h
    rw [option,List.length_cons]
    omega

theorem argument_back (ok : Bounded args) : argument (option args) = args := by
  cases args with
  | none => rfl
  | some bs =>
    change bs.length ≤ 4659 at ok
    have len : (counted bs).length < 16384 := by rw [counted_length]; omega
    have cut : (counted bs).drop 8 = bs := List.drop_left' (NoritoChecksum.length _ _)
    change some ((split (pack (counted bs))).1.drop 8) = some bs
    rw [IdentifierBody.unpack len]; exact congrArg some cut

theorem length (x : Call) : (invocation x).length ≤
    (utf8 x.address).length + x.code.length + (utf8 x.entrypoint).length + (option x.arguments).length + 12 := by
  have a := short (utf8 x.address)
  have b := short (pack (utf8 x.address))
  have c := short x.code
  have d := short (utf8 x.entrypoint)
  have e := short (pack (utf8 x.entrypoint))
  have f := short (option x.arguments)
  simp only [invocation,List.length_append]
  omega

theorem room (size : x.code.length = 32) (args : Bounded x.arguments)
    (targets : (utf8 x.address).length + (utf8 x.entrypoint).length ≤ 11669) :
    Fits x := by
  have lim := option_limit args
  have total := length x
  exact ⟨size,args,by omega⟩

theorem parts (ok : Fits x) :
    (utf8 x.address).length < 16384 ∧ (pack (utf8 x.address)).length < 16384 ∧
    (utf8 x.entrypoint).length < 16384 ∧ (pack (utf8 x.entrypoint)).length < 16384 := by
  have le (bs : Bytes) : bs.length ≤ (pack bs).length := by
    rw [pack,List.length_append]; omega
  have a := le (utf8 x.address)
  have b := le (pack (utf8 x.address))
  have c := le (utf8 x.entrypoint)
  have d := le (pack (utf8 x.entrypoint))
  have h := ok.2.2
  simp only [invocation,List.length_append] at h
  omega

theorem recovered (ok : Fits x) : read (invocation x) = some x := by
  obtain ⟨a,b,c,d⟩ := parts ok
  have code : x.code.length < 16384 := by rw [ok.1]; decide
  have args : (option x.arguments).length < 16384 := Nat.lt_of_le_of_lt (option_limit ok.2.1) (by decide)
  simp only [read,invocation,separated b,separated code,separated d,IdentifierBody.unpack args,
    IdentifierBody.decoded a,IdentifierBody.decoded c,argument_back ok.2.1,Option.bind_eq_bind,Option.bind_some]
  rfl

theorem inside (ok : Fits x) : unframe (executable x) = invocation x := by
  have cut : (executable x).drop 4 = pack (invocation x) :=
    List.drop_left' (NoritoChecksum.length _ _)
  rw [unframe,cut,IdentifierBody.unpack ok.2.2]

theorem exact : parse raw = some x ↔ Fits x ∧ executable x = raw := by
  constructor
  · intro yes
    obtain ⟨_,_,check⟩ := Option.bind_eq_some_iff.mp yes
    split at check
    · cases check; assumption
    · contradiction
  · rintro ⟨ok,rfl⟩
    rw [parse,inside ok,recovered ok]
    exact ite_eq_left ⟨ok,rfl⟩

theorem unique (a : Fits x) (b : Fits y) : executable x = executable y ↔ x = y := by
  constructor
  · intro eq
    exact Option.some.inj ((exact.mpr ⟨a,eq⟩).symm.trans (exact.mpr ⟨b,rfl⟩))
  · rintro rfl; rfl

end SoraSwap.CallFrame
