/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SwapFees

/-!
Refine the two projections of swap_plan by one traversal with a checked
64-entry fill buffer. Only the initialized prefix is visible. A slot is
one complete four-field record. See FILL_BUFFER.md for the scope.
-/
namespace SoraSwap.FillBuffer

open SwapExecution (Pool Write record writes keys posted execute)
open SwapArithmetic.Projection (offer plan inputTick)

structure Buffer where
  count : Nat
  slots : Nat → Option Write

abbrev Memory := Nat → Option Write

def empty (memory : Memory) : Buffer := ⟨0,memory⟩

def push (b : Buffer) (w : Write) : Option Buffer :=
  if b.count < 64 then
    some ⟨b.count + 1,fun i => if i = b.count then some w else b.slots i⟩
  else none

def read (b : Buffer) (i : Nat) :=
  if i < b.count ∧ i < 64 then b.slots i else none

def load (b : Buffer) : Nat → Nat → Option (List Write)
  | _, 0 => some []
  | i, n + 1 => do
    let w ← read b i
    return w :: (← load b (i+1) n)

def Fits (b : Buffer) (ws : List Write) : Prop :=
  b.count = ws.length ∧ b.count ≤ 64 ∧ ∀ i, read b i = ws[i]?

theorem empty_fits (memory : Memory) : Fits (empty memory) [] := by
  simp [Fits,empty,read]

variable {b t : Buffer} {ws : List Write}

theorem full (count : b.count = 64) (w : Write) : push b w = none := by
  simp [push,count]

theorem append (ok : Fits b ws) (space : ws.length < 64) (w : Write) :
    ∃ t, push b w = some t ∧ Fits t (ws ++ [w]) ∧
      ∀ i, i ≠ ws.length → t.slots i = b.slots i := by
  obtain ⟨count,_,slots⟩ := ok
  rw [push,ite_eq_left (show b.count < 64 by omega)]
  refine ⟨_,rfl,⟨by simp [count],by simp [count]; omega,?_⟩,?_⟩
  · intro i
    by_cases lt : i < ws.length
    · rw [List.getElem?_append_left lt,← slots]
      simp [read,count,lt,Nat.ne_of_lt lt,show i < ws.length + 1 by omega]
    · rw [List.getElem?_append_right (by omega)]
      by_cases last : i = ws.length
      · simp [read,count,last,space]
      · have beyond : ws.length + 1 ≤ i := by omega
        rw [List.getElem?_eq_none (by simp; omega)]
        simp [read,count,Nat.not_lt.mpr beyond]
  · intro i ne
    simp [count,ne]

private theorem recover (ws : List Write) (i : Nat)
    (hit : ∀ j, j < ws.length → read b (i+j) = ws[j]?) :
    load b i ws.length = some ws := by
  induction ws generalizing i with
  | nil => rfl
  | cons w rest ih =>
    have head : read b i = some w := by simpa using hit 0 (by simp)
    have tail := ih (i+1) (by
      intro j lt
      rw [show i + 1 + j = i + (j+1) by omega]
      simpa using hit (j+1) (by simpa))
    simp [load,head,tail]

theorem exact_reads (ok : Fits b ws) : load b 0 b.count = some ws := by
  rw [ok.1]
  exact recover ws 0 (fun j _ => by simpa using ok.2.2 j)

/-- One visit always consumes one place in the scan budget, while only
    a strictly positive debit and output add a record. -/
def walk (p : Pool) : List Int → Nat → Buffer → Option (Nat × Nat × Buffer)
  | [], left, buf => some (left,0,buf)
  | k :: ks, left, buf => do
    let (used,paid) := offer p.cfg (p.read k) left
    if 0 < used ∧ 0 < paid then
      let next ← push buf (record p k used paid)
      let (remaining,total,last) ← walk p ks (left - used) next
      return (remaining,paid + total,last)
    else walk p ks left buf

theorem walk_refines (p : Pool) (ks : List Int) (amount : Nat)
    (ok : Fits b ws) (room : ws.length + ks.length ≤ 64) :
    ∃ t, walk p ks amount b =
      some ((plan p.cfg (ks.map p.read) amount).remaining,
            (plan p.cfg (ks.map p.read) amount).output,t) ∧
      Fits t (ws ++ writes p ks amount) := by
  induction ks generalizing b ws amount with
  | nil => exact ⟨b,rfl,by simpa [writes]⟩
  | cons k ks ih =>
    simp only [List.length_cons] at room
    rw [walk,List.map_cons,plan,writes]
    cases offer p.cfg (p.read k) amount with
    | mk used paid =>
      by_cases trade : 0 < used ∧ 0 < paid
      · obtain ⟨next,step,stored,_⟩ :=
          append ok (by omega) (record p k used paid)
        obtain ⟨last,tail,done⟩ :=
          ih (amount-used) stored (by simp; omega)
        refine ⟨last,?_,?_⟩ <;> simp [trade,step,tail] at done ⊢
        exact done
      · simpa [trade] using ih amount ok (by omega)

private theorem visits (p : Pool) (budget : Nat) (bins : List Int) (amount : Nat) :
    (SwapExecution.scan p budget bins amount).length ≤ budget := by
  induction budget generalizing bins amount with
  | zero => simp [SwapExecution.scan]
  | succ n ih =>
    cases bins with
    | nil => simp [SwapExecution.scan]
    | cons k ks =>
      rw [SwapExecution.scan]
      split
      · cases offer p.cfg (p.read k) amount with
        | mk gross paid =>
          simp only [List.length_cons,Nat.succ_le_succ_iff]
          repeat' first | exact ih _ _ | exact Nat.zero_le _ | split
      · simp

/-- Push capacity is established before imposing the trade's success
    condition. In particular, a slippage failure cannot hide an overflow. -/
theorem planned (p : Pool) (amount : Nat) (memory : Memory) :
    ∃ t, walk p (keys p amount) amount (empty memory) =
        some ((plan p.cfg ((keys p amount).map p.read) amount).remaining,
              (plan p.cfg ((keys p amount).map p.read) amount).output,t) ∧
      Fits t (posted p amount) :=
  walk_refines p (keys p amount) amount (empty_fits memory)
    (by simpa [keys] using (Nat.le_trans
      (visits p p.limit (BinIndex.candidates p.ids p.active p.step) amount) p.bounds.2))

/-- The tuple handed to swap_direction, or projected onto its second
    component by quote_exact_in. -/
def build (p : Pool) (amount minOut : Nat) (full : Bool) (memory : Memory) :
    Option (Nat × Nat × Buffer) := do
  if Pricing.down amount 1 (inputTick p.cfg) ≠ amount then none else
    let (left,paid,buf) ← walk p (keys p amount) amount (empty memory)
    let used := amount - left
    if used > 0 ∧ (full = true → used = amount) ∧ paid ≥ minOut then
      some (used,paid,buf)
    else none

theorem result (p : Pool) (amount minOut : Nat) (full : Bool) (memory : Memory) :
    ∃ t, Fits t (posted p amount) ∧
      build p amount minOut full memory =
        (execute p amount minOut full).map fun x => (x.1,x.2,t) := by
  obtain ⟨t,eq,fit⟩ := planned p amount memory
  refine ⟨t,fit,?_⟩
  by_cases aligned : Pricing.down amount 1 (inputTick p.cfg) = amount
  · simp [build,aligned,eq,execute,SwapArithmetic.Projection.run]
  · simp [build,aligned,execute,SwapArithmetic.Projection.run]

theorem quote (p : Pool) (amount minOut : Nat) (full : Bool) (memory : Memory) :
    (build p amount minOut full memory).map (fun x => x.2.1) =
      (execute p amount minOut full).map Prod.snd := by
  obtain ⟨_,_,eq⟩ := result p amount minOut full memory
  rw [eq,Option.map_map]
  rfl

def unpack (built : Option (Nat × Nat × Buffer)) :
    Option (Nat × Nat × List Write) := do
  let (used,paid,buf) ← built
  return (used,paid,← load buf 0 buf.count)

/-- Even arbitrary stale memory, including slots holding old fees,
    leaves the debit, payout and entire ordered write sequence unchanged. -/
theorem unpacked (p : Pool) (amount minOut : Nat) (full : Bool) (memory : Memory) :
    unpack (build p amount minOut full memory) =
      (execute p amount minOut full).map fun x => (x.1,x.2,posted p amount) := by
  obtain ⟨t,fit,eq⟩ := result p amount minOut full memory
  rw [eq]
  cases execute p amount minOut full <;> simp [unpack,exact_reads fit]

/-- The last traded key is updated once per loaded record. -/
def cursor (initial : Int) (ws : List Write) :=
  ws.foldl (fun _ w => w.key) initial

theorem last_key (initial : Int) (ws : List Write) :
    cursor initial ws = ((ws.map Write.key).getLast?).getD initial := by
  induction ws generalizing initial with
  | nil => rfl
  | cons w ws ih =>
    change cursor w.key ws = _
    rw [ih]
    cases ws <;> simp [List.getLast?]

def applyFees (p : Pool) (s : SwapFees.Inventory) (ws : List Write) : SwapFees.Inventory :=
  fun k => SwapFees.replay p.cfg.baseInput k ws (s k)

variable {p : Pool} {memory : Memory} {amount minOut used paid : Nat} {complete : Bool}

theorem decoded
    (ok : unpack (build p amount minOut complete memory) = some (used,paid,ws)) :
    execute p amount minOut complete = some (used,paid) ∧ ws = posted p amount := by
  rw [unpacked] at ok
  obtain ⟨⟨u,v⟩,decision,same⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj same |>.imp_right Prod.mk.inj
  exact ⟨decision,rfl⟩

/-- A successful readback determines the cursor, both reserves and
    the entire set of fee updates, including untargeted slots. -/
theorem writes_exact (valid : BinIndex.Valid p.ids p.active p.step)
    (ok : unpack (build p amount minOut complete memory) = some (used,paid,ws)) :
    (ws.map Write.key).Nodup ∧
    BinIndex.Valid p.ids (cursor p.active ws) p.step ∧
    (∀ k, SwapExecution.replay k ws (p.read k) = SwapExecution.postBin p amount k) ∧
    ∀ s, applyFees p s ws = SwapFees.post p amount s := by
  obtain ⟨out,rfl⟩ := decoded ok
  have found := SwapExecution.execution valid out
  obtain ⟨k,last,still⟩ := found.cursor
  exact ⟨found.unique,by rw [last_key,last]; exact still,fun _ => rfl,fun _ => rfl⟩

theorem settlement {n : Nat} {before after : Ledger.State n} {auth : Ledger.Admit n}
    {src dst : Ledger.Asset} {trader vault recipient : Fin n} {s : SwapFees.Inventory}
    (linked : SwapFees.Linked p s) (valid : BinIndex.Valid p.ids p.active p.step)
    (ok : unpack (build p amount minOut complete memory) = some (used,paid,ws))
    (different : src ≠ dst) (fromTrader : vault ≠ trader) (toRecipient : vault ≠ recipient)
    (committed : Ledger.run auth before
      (IndexedSwap.transfers src dst trader vault recipient used paid) = some after) :
    let dir := p.cfg.baseInput
    let final := applyFees p s ws
    after.balance src trader + used = before.balance src trader ∧
    after.balance dst recipient = before.balance dst recipient + paid ∧
    after.balance src vault + SwapFees.pot dir s ws =
      before.balance src vault + SwapExecution.deposits p amount + SwapFees.pot dir final ws ∧
    after.balance dst vault + paid = before.balance dst vault ∧
    SwapFees.pot (!dir) final ws = SwapFees.pot (!dir) s ws ∧
    (∀ w ∈ ws, SwapFees.AtWrite dir s final w) ∧
    ∀ asset, after.supply asset = before.supply asset := by
  obtain ⟨out,rfl⟩ := decoded ok
  obtain ⟨report,debit,_,_,receipt,supply,_⟩ :=
    SwapExecution.settlement valid out different fromTrader toRecipient committed
  obtain ⟨income,cost,other,_,each,_⟩ :=
    SwapFees.settlement linked valid out different fromTrader toRecipient committed
  rw [report.paidOut] at cost
  exact ⟨debit,receipt,income,cost,other,each,supply⟩

end SoraSwap.FillBuffer
