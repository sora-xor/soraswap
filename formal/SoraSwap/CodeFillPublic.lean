/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeFillProtection

/-!
Reconstruct the release from a market snapshot and a small set of trade
fields. No signer profile, request bytes, minimum, approval, delivery,
allocation, computed spend or payout is an input to this reconstruction.
Both histories must already contain an accepted payment.
-/
namespace SoraSwap.CodeFillPublic
open CodePublicFrame (Names)
open CodePoolSettlement (Result venue)
open CodePoolPrivacy (Chunks chunks projected)
open CodePoolApproval (caller enclose expected)
open CodeFillProtection (offsets diagnostic)
open CodeRouteAttribution (History Source)
open SwapExecution (posted deposits withdrawals fees)
open SwapIntent (Venue)
open CodePolicy (Loaded)
open CodeBinWalk (Trace)
open CodeBinTranscript (Row)

structure Trade where
  n : Nat
  market : Venue n
  via : Bool
  trader : Fin n
  amount : Nat
  names : Names n
  scope : String

def Trade.used (a : Trade) := deposits a.market.pool a.amount + fees a.market.pool a.amount

def Trade.paid (a : Trade) := withdrawals a.market.pool a.amount

def Trade.ops (a : Trade) : List (Ledger.Op a.n) :=
  let v := a.market
  let who := if a.via then v.router else a.trader
  let inner := IndexedSwap.transfers v.input v.output who v.vault who a.used a.paid
  if a.via then
    ⟨v.input,.transfer a.trader v.router a.amount⟩ :: inner ++
      [⟨v.output,.transfer v.router a.trader a.paid⟩]
  else inner

def Trade.render (a : Trade) : Chunks :=
  let ws := posted a.market.pool a.amount
  chunks a.names a.scope a.market.base a.ops ws a.paid ++
    offsets (List.range' 16 (4*ws.length) 8)

variable {p : SignerTimeline.Population} {n : Nat} {h : History p n} {s : Source p n}
  {x router : Loaded} {host : CodeBinEval.Host} {u z : SwapHistory.State n}
  {t : Trace} {rows : List Row}

def fields (h : History p n) (s : Source p n) (names : Names n) (scope : String) : Trade :=
  ⟨n,venue h s,s.route.via,s.amounts.trader,s.amounts.amount,names,scope⟩

theorem movements (paid : Result x router host h s u z t rows) (names : Names n) (scope : String) :
    (fields h s names scope).ops = s.call.inv.ops := by
  have same : enclose (venue h s) s.route s.amounts (expected (venue h s) s.route s.amounts) =
      s.call.inv.ops := paid.replay.ordered
  rw [← same]
  simp only [Trade.ops,fields,Trade.used,Trade.paid,paid.replayed.report.split,
    paid.replayed.report.paidOut,enclose,expected,CodePoolLedger.plan,caller]
  rfl

theorem rendered (paid : Result x router host h s u z t rows) (names : Names n) (scope : String) :
    projected h s names scope ++ diagnostic t = (fields h s names scope).render := by
  unfold Trade.render
  rw [movements paid]
  simp only [fields,Trade.paid,paid.replayed.report.paidOut,diagnostic,paid.replayed.writes]
  rfl

end SoraSwap.CodeFillPublic
