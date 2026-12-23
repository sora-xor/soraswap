/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DeliveryTree
import SoraSwap.IdentifierSamples

/-! Synthetic completed packets and caller-visible return stores.
The router tuple uses the same source pointer for both assets and
again for both integers. Publication must still allocate six slots. -/
namespace SoraSwap.CodeC10DeliveryChecks
open CodeC10DeliverySchema (Kind plan)
open CodeC10DeliveryPacket (Boundary slots)
open CodeC10DeliveryValue (typed pointer capture)
open CodeC10DeliveryWrite (check)
open CodeC10Region (Memory Store)
open CodeC10MemoryPort (Space single fetch writes)
open CodeC10FrameAccess (Frame)
open CodeC10WordMemory (put store)
open CodeC10ControlStep (Bank)
open CodeC10BytePC (Word)
open CodeC10ArgumentHeap (Cursor copy)
open NoritoChecksum (Bytes)
open IdentifierSamples (profile)

set_option maxRecDepth 8192
set_option exponentiation.threshold 512

private def asset := IdentifierFrame.envelope (.asset
  [0,17,34,51,68,85,70,119,136,153,170,187,204,221,238,255])
private def account := IdentifierFrame.envelope (.account ([4,1] ++ List.replicate 48 17))
private def fee := NumericFrame.envelope ⟨.integer,1,0⟩
private def qty := NumericFrame.envelope ⟨.quantity,25,0⟩
private def blob := PointerEnvelope.wrap 6 [2,3,4]
private def kinds : List Kind := [.asset,.asset,.integer,.account,.blob,.integer]
private def rows := [asset,asset,fee,account,blob,fee]

example : plan "dlmm.dlmm_router.router_config" = some kinds ∧
    plan "dlmm.dlmm_pool.quote_exact_in" = some [.quantity] ∧
    plan "launchpad.liquidity_executor.executor_config" =
      some [.blob,.asset,.asset,.account,.account,.account,.account,.integer] ∧
    plan "unknown" = none := by decide +kernel

private def old : Memory := fun _ => 0xa5

private def childMem :=
  copy (copy (copy (copy old 0x110000 asset) 0x110080 fee) 0x110100 account) 0x110200 blob

private def packet : Store :=
  ⟨⟨0x100000,0x100030⟩,CodeC10ArgumentWords.write old 0
    [0x110000,0x110000,0x110080,0x110100,0x110200,0x110080]⟩

private theorem captured :
    capture profile (fun i => some (childMem i)) (slots packet) 0 kinds = some rows := by
  decide +kernel

-- A writable caller stack with its own separate root result reservation.
private def frame : Frame := ⟨⟨0x30ff00,0x310000⟩,⟨0,0⟩,⟨0x100000,0x100008⟩,1⟩
private def initial : Space := ⟨[CodeC10MemoryView.fresh frame],old⟩
private def cursor : Cursor := ⟨0x100040,0x200000⟩
private def regs (a n : Nat) : Bank
  | 0 => 0
  | 14 => BitVec.ofNat 64 a
  | 15 => BitVec.ofNat 64 n
  | _ => 77

private def envelope (a : Nat) (bs : Bytes) : Store :=
  ⟨⟨a,a+bs.length⟩,fun i => (bs[i]?.getD 0).toBitVec⟩

private def observe (b : Bank) (ws : List Store) (s : Space) : Boundary :=
  ⟨b,ws,b,single s,fetch s⟩

private def publish (c : Cursor) (a : Nat) (ws : List Store) (ks : List Kind)
    (xs : List Bytes) := do
  let s ← writes initial ws
  check profile c (observe (regs a ks.length) ws s) ks xs

-- The starts are rounded up to multiples of eight. The final cursor
-- records the unrounded end of the last integer.
private def addresses : List Word :=
  [0x200000,0x200070,0x2000e0,0x200138,0x2001c8,0x2001f8]

private def tupleWrites :=
  List.zipWith (fun (w : Word) xs => envelope w.toNat xs) addresses rows ++
    (addresses.zipIdx.map fun (w,i) => store (0x100010+8*i) w)

example :
    ((capture profile (fun i => some (childMem i)) (slots packet) 0 kinds).bind
      (publish cursor 0x100010 tupleWrites kinds)).map (fun o => (o.words,o.cursor)) =
        some (addresses,⟨0x100040,0x20024c⟩) := by
  rw [captured]
  decide +kernel

-- Even equal asset bytes at both addresses cannot justify reusing
-- the first pointer in the second caller slot.
example : (publish cursor 0x100010 (tupleWrites ++ [store 0x100018 0x200000])
    kinds rows).isNone := by decide +kernel

example : typed profile .quantity qty ∧ ¬typed profile .integer qty ∧
    ¬typed profile .quantity fee ∧ ¬typed profile .account asset ∧
    ¬typed profile .asset account ∧ ¬typed profile .blob account ∧
    ¬typed profile .blob (blob.set 2 2) ∧ ¬typed profile .blob (blob.set 7 9) := by
  decide +kernel

-- These TLVs have the right nominal tags and matching digests. The
-- payloads still need canonical scalar frames and valid identifiers.
example : ¬typed profile .quantity (PointerEnvelope.wrap 16 [25]) ∧
    ¬typed profile .asset (IdentifierFrame.envelope (.asset [0,1])) ∧
    ¬typed profile .account (IdentifierFrame.envelope (.account (List.replicate 50 0))) ∧
    typed profile .blob (PointerEnvelope.wrap 6 []) := by decide +kernel

-- Blob results can exceed the 336-byte limit used for argument scalars.
private def longBlob := PointerEnvelope.wrap 6 (List.replicate 300 23)
example : longBlob.length = 339 ∧
    pointer profile (fun i => some (copy old 0x110000 longBlob i)) .blob 0x110000 =
      some longBlob ∧
    pointer profile (fun i => some (copy old 0x110000 (PointerEnvelope.header 6 0x100000) i))
      .blob 0x110000 = none := by decide +kernel

-- Missing a zero header byte must fail even though replacing it by zero
-- would still give a canonical envelope.
example : childMem 0x110003 = 0 ∧
    pointer profile (fun i => if i = 0x110003 then none else some (childMem i))
      .asset 0x110000 = none ∧
    pointer profile (fun i => some (copy old 0 asset i)) .asset 0 = none ∧
    capture profile (fun i => some (childMem i)) (fun _ => none) 0 kinds = none := by
  decide +kernel

private def one (a : Nat) (data : Bytes) :=
  [envelope 0x200000 data,store a 0x200000]

private def result (c : Cursor) (a : Nat) (ws : List Store) :=
  publish c a ws [.quantity] [qty]

-- The heap table ends exactly at the allocator cursor. The stack
-- result occupies the last initialized word of the active frame.
example : (result cursor 0x100038 (one 0x100038 qty)).isSome ∧
    (result cursor 0x30fff8 (one 0x30fff8 qty)).isSome ∧
    (result cursor 0x100040 (one 0x100040 qty)).isNone ∧
    (result cursor 0x100011 (one 0x100011 qty)).isNone := by decide +kernel

-- Replacing the whole envelope with an equally long valid quantity
-- must also fail the child-to-parent byte comparison.
private def other := NumericFrame.envelope ⟨.quantity,26,0⟩
example : typed profile .quantity other ∧ other.length = qty.length ∧
    (result cursor 0x100038 (one 0x100038 other)).isNone ∧
    (result cursor 0x100038 (one 0x100038 (qty.set 2 2))).isNone := by decide +kernel

-- Full INPUT forces a heap spill. The aligned allocation takes 88 bytes.
private def spill (a : Nat) :=
  result ⟨a,0x210000⟩ 0x100038 [envelope a qty,store 0x100038 (BitVec.ofNat 64 a)]
example : (spill 0x1fffa8).map (fun o => (o.words,o.cursor)) =
      some ([0x1fffa8],⟨0x200000,0x210000⟩) ∧
    (spill 0x1fffb0).isNone := by decide +kernel

-- Hold the post-call observations fixed while varying the reported
-- register bank or just the write list. This isolates the checks from
-- incidental changes to the visible value.
private def live : Boundary :=
  let ws := one 0x100038 qty
  observe (regs 0x100038 1) ws ((writes initial ws).getD initial)

private def accepted (b : Boundary) := (check profile cursor b [.quantity] [qty]).isSome

example : accepted live ∧
    ¬accepted {live with after := put live.after 10 0x100038} ∧
    ¬accepted {live with after := put live.after 14 0x100030} ∧
    ¬accepted {live with after := put live.after 31 0} ∧
    ¬accepted {live with before := regs 0x100038 2, after := regs 0x100038 2} := by
  decide +kernel

private def tableWord := store 0x100038 0x200000
private def shorter : Store := {tableWord with range := ⟨0x100038,0x10003f⟩}

-- Two adjacent writes cover the envelope. Leaving one byte out of
-- either the pointer slot or the envelope must fail even when the
-- two caller read ports would still return all the expected bytes.
example : accepted {live with stores :=
      [envelope 0x200000 (qty.take 3),envelope 0x200003 (qty.drop 3),tableWord]} ∧
    ¬accepted {live with stores :=
      [envelope 0x200000 (qty.take 3),envelope 0x200004 (qty.drop 4),tableWord]} ∧
    ¬accepted {live with stores := [envelope 0x200000 qty,shorter]} := by decide +kernel

-- The previous word is in allocated writable heap. It is outside
-- both the result slot and the single new envelope.
private def extra := live.stores ++ [store 0x100030 0]

example : (writes initial extra).isSome ∧
    (result cursor 0x100038 extra).isNone ∧
    ¬accepted {live with read := fun _ => none} ∧
    ¬accepted {live with port := fun i => if i = 0x200003 then none else live.port i} := by
  decide +kernel

end SoraSwap.CodeC10DeliveryChecks
