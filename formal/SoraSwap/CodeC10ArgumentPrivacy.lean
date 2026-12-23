/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ArgumentBrowser
import SoraSwap.CodeC10GuestIsolation

/-! Bytes replaced by the pointer copies and the argument table may be
arbitrary on entry. Padding outside those writes is observable and must
agree. Untouched result bytes and stack are protected by the guest. -/
namespace SoraSwap.CodeC10ArgumentPrivacy
open CodeC10ArgumentHeap (Output Cursor scatter)
open CodeC10ArgumentStart (input bank memory start results install)
open CodeC10ArgumentRecord (rows)
open CodeC10ArgumentBrowser (Seed launch prepare)
open CodeC10ArgumentWords (write outside independent)
open CodeC10FrameAccess (floor)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestIsolation (Same)
open CodeC10Region (Memory)
open NoritoChecksum (Bytes)

def Replaced (o : Output) (xs : List Bytes) (i : Nat) :=
  (start o ≤ i ∧ i < start o + 8*o.words.length) ∨
    ∃ (j : Nat) (raw : Bytes) (w : CodeC10BytePC.Word), xs[j]? = some raw ∧ o.words[j]? = some w ∧
      w.toNat ≤ i ∧ i < w.toNat + raw.length

def Agree (o : Output) (count : Nat) (xs : List Bytes) (m n : Memory) :=
  ∀ i, i < floor → ¬(results o ≤ i ∧ i < results o + 8*count) →
    ¬Replaced o xs i → m i = n i

variable {o z : Output} {xs : List Bytes} {m n : Memory} {c : Cursor} {count : Nat}

theorem overwritten (a : install c m xs count = some o)
    (b : install c n xs count = some z) (words : z.words = o.words) (same : start z = start o)
    {i : Nat} (hit : Replaced o xs i) : memory o i = memory z i := by
  rcases hit with place | ⟨j,raw,w,get,key,lo,hi⟩
  · rw [memory,memory,same,words]
    exact independent _ _ _ _ _ place.1 place.2
  obtain ⟨u,left,_,bytes,_⟩ := CodeC10ArgumentStart.copied a get
  obtain ⟨v,right,_,bytes',_⟩ := CodeC10ArgumentStart.copied b get
  rw [words] at right
  cases Option.some.inj (left.symm.trans key)
  cases Option.some.inj (right.symm.trans key)
  have lt : i-w.toNat < raw.length := by omega
  have eq := (bytes.2.2.2.2 _ lt).2.2.trans (bytes'.2.2.2.2 _ lt).2.2.symm
  rwa [Nat.add_sub_of_le lo] at eq

theorem paired (a : install c m xs count = some o) (agree : Agree o count xs m n) :
    ∃ z, install c n xs count = some z ∧ z.words = o.words ∧ z.cursor = o.cursor ∧
    ∀ i, i < floor → ¬(results o ≤ i ∧ i < results o + 8*count) → memory o i = memory z i := by
  obtain ⟨valid,go,room⟩ := CodeC10ArgumentStart.accepted.mp a
  obtain ⟨out,done,words,cursor,eq⟩ := CodeC10ArgumentHeap.replace go n
  have b : install c n xs count = some out := by
    refine CodeC10ArgumentStart.accepted.mpr ⟨valid,done,?_⟩
    simpa only [CodeC10ArgumentStart.room,results,words,cursor] using room
  have same : start out = start o := by rw [start,start,words,cursor]
  refine ⟨out,b,words,cursor,?_⟩
  intro i lt notResult
  by_cases hit : Replaced o xs i
  · exact overwritten a b words same hit
  have gap : i < start o ∨ start o + 8*o.words.length ≤ i := by
    have no : ¬(start o ≤ i ∧ i < start o + 8*o.words.length) := fun h => hit (.inl h)
    omega
  rw [memory,memory,same,words,outside _ _ _ _ gap,outside _ _ _ _ gap]
  exact eq _ (agree i lt notResult hit)

variable {e : Seed} {arg : Option Bytes} {j : Invocation}

theorem pairInputs (a : install e.cursor e.mem (rows arg) count = some o)
    (agree : Agree o count (rows arg) e.mem n) :
    ∃ z, install e.cursor n (rows arg) count = some z ∧
      bank z count e.regs = bank o count e.regs ∧
      Same (input o count e.regs e.source e.ctx e.root e.steps)
           (input z count e.regs e.source e.ctx e.root e.steps) := by
  obtain ⟨out,b,words,cursor,same⟩ := paired a agree
  have regs : bank out count e.regs = bank o count e.regs := by
    unfold bank start results
    rw [words,cursor]
  refine ⟨out,b,regs,?_⟩
  rw [input,input,regs]
  apply Same.replace
  intro f init
  have tables := CodeC10ArgumentStart.entered (ctx := e.ctx) (r := e.root) (b := e.regs) a init
  obtain ⟨beginArg,endArg,_,_,_,_⟩ := CodeC10Region.extent tables.1
  obtain ⟨beginRes,endRes,_,_,_,_⟩ := CodeC10Region.extent tables.2.1
  refine ⟨?_,?_⟩
  · intro i lt gap
    apply same i lt
    simp [CodeC10Region.inside] at gap
    omega
  · intro i hit
    simp [CodeC10Region.inside] at hit
    obtain ⟨valid,placed,room⟩ := CodeC10ArgumentStart.accepted.mp a
    have pack := CodeC10ArgumentHeap.packed valid placed
    have len := pack.count
    have h := CodeC10ArgumentStart.layout pack.valid room
    apply same
    · unfold floor; omega
    · omega

def Allowed (e : Seed) (arg : Option Bytes) (n : Memory) :=
  ∀ s o, CodeC10Directory.lookup e.ctx.image.file (e.root.address/4) = some s →
    install e.cursor e.mem (rows arg) s.results = some o → Agree o s.results (rows arg) e.mem n

theorem launched (ok : launch e arg = some j) (safe : Allowed e arg n) :
    ∃ k, launch {e with mem := n} arg = some k ∧ Same j k := by
  obtain ⟨s,key,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨o,go,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f,init,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj eq
  obtain ⟨v,b,regs,paired⟩ := pairInputs go (safe s o key go)
  refine ⟨_,?_,paired⟩
  exact Option.bind_eq_some_iff.mpr ⟨s,key,Option.bind_eq_some_iff.mpr
    ⟨v,b,Option.bind_eq_some_iff.mpr ⟨f,by simpa only [input,regs] using init,rfl⟩⟩⟩

theorem prepared {p d users k} {c : SignedCalls.Context} {del : BrowserSubmission.Delivery c}
    (ok : prepare p d users k del e = some j)
    (safe : ∀ call, CodeC10ArgumentBrowser.unpack del.exchange.localPayload = some call →
      Allowed e call.arguments n) :
    ∃ other, prepare p d users k del {e with mem := n} = some other ∧ Same j other ∧
      j.done = other.done ∧ j.calls = other.calls := by
  obtain ⟨ticket,t,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,root,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨_,checked,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨call,payload,run⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨other,next,eq⟩ := launched run (safe call payload)
  refine ⟨other,?_,eq,CodeC10GuestIsolation.outputs eq⟩
  exact Option.bind_eq_some_iff.mpr ⟨ticket,t,Option.bind_eq_some_iff.mpr ⟨_,root,
    Option.bind_eq_some_iff.mpr ⟨_,checked,Option.bind_eq_some_iff.mpr ⟨call,payload,next⟩⟩⟩⟩

end SoraSwap.CodeC10ArgumentPrivacy
