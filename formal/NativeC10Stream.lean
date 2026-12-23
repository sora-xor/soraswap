/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Hub
import SoraSwap.CodeC10IntervalChecks

/-! Verify the final byte stream before publishing several responses
together. Each receipt contributes its own policy. A fragment may cross
any number of boundaries, including the middle of a quoted escape. -/
namespace SoraSwap.NativeC10Stream
open SigningFiles (Bytes)
open NativeC10ReceiptOutput (Plan Released)
open NativeC10ChildReceipt (Pair)
open NativeC10Privacy (View)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open CodeC10Intervals (starts check)
open CodeC10IntervalOutput (signed gather Hidden hidden subset)
open CodeC10ArgumentOutput (patterns clear representations Field)
open CodeC10DeliveryOutput (Internal needles)
open CodeC10DeliveryPacket (collect Completed)
open CodeC10HubTransition (Evidence)
open CodeC10HubProtection (screen Private Safe recordsSafe)
open MultiSigner (events)
open AssetIntent (Ticket)
open ClientEcho (utf8)

structure Row where
  n : Nat
  codec : StateCell.Codec
  call : Pair
  run : Run n Word
  policy : Plan n
  fuel : Nat
  hub : Option Evidence
  bytes : Bytes

def inspect (a : Row) (raw : Bytes) : Bool :=
  let p := a.codec.profile
  let d := a.codec.network
  let k := a.policy
  NativeC10ReceiptOutput.matchesRead k a.bytes &&
  check k.forms k.credentials (events a.run.xs) k.idle k.texts raw &&
  (signed a.run).any fun (tag,vs) =>
    (patterns p d k.forms vs k.keys).any fun fields =>
    (gather p a.fuel a.call.2.children).any fun children =>
    starts (clear (fields ++ children.flatMap (needles p d k.forms))) raw &&
    match a.hub with
    | none => !(tag.contract == "n3x.n3x_hub" && (N3xIntent.route tag.root).isSome)
    | some proofs => screen a.codec k.forms tag proofs raw

def combine {α : Type} (output : α → Bytes) (test : α → Bytes → Bool)
    (rows : List α) : Option Bytes :=
  let raw := rows.flatMap output
  if rows.all (fun a => test a raw) then some raw else none

def publish := combine Row.bytes inspect

variable {rows : List Row} {a : Row} {raw bs view part : Bytes} {t : Ticket}

theorem approved :
    publish rows = some raw ↔ raw = rows.flatMap Row.bytes ∧ ∀ a ∈ rows, inspect a raw = true := by
  simp only [publish,combine]
  split <;> rename_i h <;> rw [List.all_eq_true] at h
  · exact ⟨fun e => ⟨(Option.some.inj e).symm,by rw [← Option.some.inj e]; exact h⟩,
      fun e => congrArg some e.1.symm⟩
  · constructor
    · intro bad; contradiction
    · rintro ⟨rfl,all⟩
      exact (h all).elim

theorem readback (ok : publish rows = some raw) :
    (∀ a ∈ rows, ∀ read ∈ a.policy.reads, read.1 = true) ∧
    CodeC10Slices.captured (rows.flatMap fun a => a.policy.reads) = raw := by
  have valid : ∀ a ∈ rows, (∀ read ∈ a.policy.reads, read.1 = true) ∧
      CodeC10Slices.captured a.policy.reads = a.bytes := by
    intro a hit
    have h := (approved.mp ok).2 a hit
    simp only [inspect,Bool.and_eq_true] at h
    simpa only [NativeC10ReceiptOutput.matchesRead,Bool.and_eq_true,List.all_eq_true,
      decide_eq_true_eq] using h.1.1
  refine ⟨fun a h => (valid a h).1,?_⟩
  rw [(approved.mp ok).1]
  clear ok
  induction rows with
  | nil => rfl
  | cons a rest ih =>
    have this := (valid a List.mem_cons_self).2
    have tail := ih fun b h => valid b (List.mem_cons_of_mem _ h)
    simp only [List.flatMap_cons,CodeC10Slices.captured,List.map_append,List.flatten_append]
    unfold CodeC10Slices.captured at this tail
    rw [this,tail]

structure Protected (a : Row) (t : Ticket) (raw : Bytes) : Prop where
  credentials : check a.policy.forms a.policy.credentials (events a.run.xs)
    a.policy.idle a.policy.texts raw = true
  arguments : ∃ vs,
    CodeC10ArgumentOutput.read a.codec.profile a.codec.network a.call.1 a.run = some (t,vs) ∧
    AssetValues.decode t.args t.signature.params = some vs ∧
    ∀ key ∈ a.policy.keys, ∃ v wire,
      Field a.codec.profile a.codec.network a.call.1 t vs key v wire ∧
      Hidden (representations a.policy.forms v wire) raw
  children : ∀ u, Internal u a.call.2.children → ∃ ks xs,
    CodeC10DeliverySchema.plan u.source.name = some ks ∧
    collect a.codec.profile u ks = some xs ∧ Completed a.codec.profile u ks xs ∧
    ∀ w ∈ xs, Hidden (needles a.codec.profile a.codec.network a.policy.forms w) raw
  mandatory : t.contract = "n3x.n3x_hub" → (N3xIntent.route t.root).isSome → a.hub.isSome
  state : ∀ ps, a.hub = some ps → Private a.codec a.policy.forms t ps raw

variable {tr : View a.n}

def Receipt (a : Row) (tr : View a.n) (t : Ticket) :=
  Released a.codec.profile a.codec.network a.call a.run tr a.policy t a.bytes

theorem protectedRow (pass : inspect a raw = true)
    (one : Receipt a tr t) : Protected a t raw := by
  obtain ⟨_,_,_,_,_,_,safe⟩ := one.stream
  obtain ⟨vs,read,typed,values⟩ := safe.arguments
  simp only [inspect,Bool.and_eq_true,CodeC10IntervalOutput.restored read typed,
    Option.any_some,Option.any_eq_true,hidden] at pass
  obtain ⟨⟨_,checked⟩,fields,found,children,collected,absent,hub⟩ := pass
  refine ⟨checked,⟨vs,read,typed,?_⟩,?_,?_,?_⟩
  · intro key mem
    obtain ⟨v,wire,field,_⟩ := values key mem
    obtain ⟨_,_,atKey,_,encoded,covered⟩ := CodeC10ArgumentOutput.selected found mem
    cases Option.some.inj (atKey.symm.trans field.1)
    cases Option.some.inj (encoded.symm.trans field.2.2.2.2.1.stored)
    exact ⟨_,_,field,subset absent fun _ m => List.mem_append_left _ (covered _ m)⟩
  · intro u mem
    obtain ⟨ks,xs,chosen,loaded,done,all⟩ := CodeC10IntervalOutput.child collected mem
    refine ⟨ks,xs,chosen,loaded,done,?_⟩
    intro w member
    exact subset absent fun _ m => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨w,all w member,m⟩)
  · intro owner writer
    cases eq : a.hub with
    | none => simp [eq,owner,writer] at hub
    | some _ => rfl
  · intro ps present
    rw [present] at hub
    exact CodeC10HubProtection.screened.mp hub

theorem protectedStream (ok : publish rows = some raw) (hit : a ∈ rows)
    (one : Receipt a tr t) : Protected a t raw :=
  protectedRow ((approved.mp ok).2 a hit) one

theorem signerFor (secured : Protected a t raw)
    (one : Receipt a tr t) (cut : List.IsInfix bs raw)
    (seen : CurlRelease.Reading bs view) (piece : List.IsInfix part view) :
    let key := a.run.p.secret t.key
    PrivateCoverage.Protected key bs ∧
    (∀ word, SignerSpelling.Spelling key word → ¬ List.IsInfix word part) ∧
    ∀ user pwd, a.policy.credentials.login = some (user,pwd) → pwd ≠ "" →
      ¬ List.IsInfix (utf8 pwd) part := by
  have scan := secured.credentials
  have used := (CodeC10Intervals.safe scan cut).1 _ (.inl one.signer)
  exact ⟨used.1,used.2 _ _ seen piece,fun _ _ logged nonempty =>
    CodeC10Intervals.password scan cut seen piece logged nonempty⟩

theorem signer (ok : publish rows = some raw) (hit : a ∈ rows)
    (one : Receipt a tr t) (cut : List.IsInfix bs raw)
    (seen : CurlRelease.Reading bs view) (piece : List.IsInfix part view) :
    let key := a.run.p.secret t.key
    PrivateCoverage.Protected key bs ∧
    (∀ word, SignerSpelling.Spelling key word → ¬ List.IsInfix word part) ∧
    ∀ user pwd, a.policy.credentials.login = some (user,pwd) → pwd ≠ "" →
      ¬ List.IsInfix (utf8 pwd) part :=
  signerFor (protectedStream ok hit one) one cut seen piece

theorem snapshots {ps : Evidence} {src : CodeC10ReturnAccess.Source}
    {b e : StatePoint.Store} {access : CodeC10HubBook.Access a.n} {auth : Ledger.Admit a.n}
    {q : Nat} {x : CodeC10HubQuote.Quote a.n}
    (ok : publish rows = some raw) (hit : a ∈ rows) (one : Receipt a tr t)
    (supplied : a.hub = some ps)
    (entry : CodeC10HubReceipt.Attached a.codec src a.call.1 a.run
      b e ps access a.policy.forms t auth a.bytes q x) :
    Private a.codec a.policy.forms t ps raw ∧
    Safe t.address b raw ∧ Safe t.address e raw := by
  have both := (protectedStream ok hit one).state ps supplied
  exact ⟨both,recordsSafe both entry.entry.state.initial (.inl rfl),
    recordsSafe both entry.entry.state.final (.inr rfl)⟩

open CodeC10IntervalChecks (people codecs token)
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def sample (x : Bytes × String) (raw : Bytes) :=
  check codecs (token x.2) (p := people) [] [] [x.2] raw

def left : Bytes × String := (utf8 "\\u00","A")
def right : Bytes × String := (utf8 "41","B")

theorem boundaries :
    combine Prod.fst sample [left] = some left.1 ∧
    combine Prod.fst sample [right] = some right.1 ∧
    combine Prod.fst sample [left,right] = none ∧
    combine Prod.fst sample [right,left] = some (right.1 ++ left.1) ∧
    combine Prod.fst sample [(utf8 "A","Q"),(utf8 "B","AB")] = none ∧
    combine Prod.fst sample [(utf8 "AD","Q"),(utf8 "B","AB")] = some (utf8 "ADB") := by
  decide +kernel

end SoraSwap.NativeC10Stream
