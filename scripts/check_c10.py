#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Generate Lean control-flow certificates for the current Iroha C10 bundle."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import struct
import tomllib

import asset_bindings
import c10_header
import check_asset_access as access
from check_code_flow import BITS, Proof, pack, propagate, review, witnesses
from contract_toolchain import load_project
from verify_contract_proofs import Images, MANIFEST, ROOT, Snapshot, contract_set, public_functions

PRELUDE = """import Lean
import SoraSwap.CodeC10Trace
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
open SoraSwap.CodeC10Image
"""


POOL = "dlmm.dlmm_pool"
POOL_THEOREMS = ("poolImage", "poolPrincipal", "poolArithmetic", "poolPosting", "poolPrivacy", "poolReject",
                 "poolKeys", "poolPlan", "poolQuote", "poolOrder", "poolRollback", "poolSettlement")
POOL_PROOF = """
theorem poolImage : SoraSwap.CodeC10Pool.Bundle compiled bundle :=
  SoraSwap.CodeC10Pool.verified (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

open SoraSwap in
theorem poolPrincipal {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    (m : CodePoolTable.Method) :
    ∀ id ∈ subjects, CodeC10Flow.Possible (text x.file) m.shape.root id ↔
      m.writer = true ∧ id = 0x2c :=
  CodeC10Pool.principal (poolImage.all x mem pool) m

open SoraSwap in
theorem poolArithmetic {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    (c : SwapArithmetic.Config) (v : SwapArithmetic.Snapshot) (limit payable : Nat) :
    CodePoolInverse.runFill x.file c v limit payable =
      some (SwapArithmetic.Projection.fill c v limit payable) :=
  CodeC10Pool.arithmetic (poolImage.all x mem pool) c v limit payable

open SoraSwap in
theorem poolPosting {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    {b : Nat} {m : FillHeap.Heap} {r : FillReader.Reg} {ws : List SwapExecution.Write}
    {d : Bool} {s : SwapFees.Inventory} (region : FillHeap.Allocated b) (ptr : r 6 = .raw b)
    (rep : FillHeap.Represents b m ws) (k : Int) (funds : CodeFillResult.Funded d s ws) :
    CodeFillRun.execute x.file d m r k s = some (CodeFillResult.expected d b 0 k s ws) ∧
      CodeFillBounds.Safe b ws (CodeFillResult.expected d b 0 k s ws) :=
  CodeC10Pool.posting (poolImage.all x mem pool) region ptr rep k funds

open SoraSwap in
theorem poolPrivacy {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    {b : Nat} {m n : FillHeap.Heap} {r t : FillReader.Reg} {ws : List SwapExecution.Write}
    (region : FillHeap.Allocated b) (p : r 6 = .raw b) (q : t 6 = .raw b)
    (a : FillHeap.Represents b m ws) (c : FillHeap.Represents b n ws)
    (dir : Bool) (k : Int) (s : SwapFees.Inventory) :
    CodeFillAttempt.observe x.file dir m r k s = CodeFillAttempt.observe x.file dir n t k s :=
  CodeC10Pool.independent (poolImage.all x mem pool) (poolImage.all x mem pool) region p q a c dir k s

open SoraSwap in
theorem poolReject {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    {b : Nat} {m : FillHeap.Heap} {r : FillReader.Reg} {pre tail : List SwapExecution.Write}
    {w : SwapExecution.Write} {s : SwapFees.Inventory} {d : Bool}
    (region : FillHeap.Allocated b) (ptr : r 6 = .raw b)
    (rep : FillHeap.Represents b m (pre ++ w :: tail))
    (funds : CodeFillResult.Funded d s pre) (fee : w.fee ≠ 0) (empty : (s w.key d).total = 0)
    (k : Int) :
    CodeFillAttempt.observe x.file d m r k s = some (List.range' (b+16) (4*(pre.length+1)) 8,none) :=
  CodeC10Pool.rejected (poolImage.all x mem pool) region ptr rep funds fee empty k

open SoraSwap in
theorem poolKeys : CodeC10PoolKeys.Secured compiled bundle :=
  CodeC10PoolKeys.secured poolImage (by decide +kernel)

open SoraSwap in
theorem poolPlan {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    {p : SwapExecution.Pool} {b : Nat} (region : FillHeap.Allocated b)
    (valid : BinIndex.Valid p.ids p.active p.step) (q m : Nat) (full : Bool) (old : FillHeap.Heap) :
    CodePlanExecution.plan x.file p b q m full old = (SwapExecution.execute p q m full).map fun z =>
      (CodePoolDebit.attach b z,CodePlanHeap.produce b old (SwapExecution.posted p q)) :=
  CodePlanExecution.exactFile (poolImage.all x mem pool).planner (poolImage.all x mem pool).arithmetic
    region valid q m full old

open SoraSwap in
theorem poolQuote {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
    {p : SwapExecution.Pool} {b : Nat} (region : FillHeap.Allocated b)
    (valid : BinIndex.Valid p.ids p.active p.step) (e : CodeQuoteEval.Inputs)
    (q m : Nat) (full : Bool) (old : FillHeap.Heap) :
    CodePoolEval.view x.file e (CodeC10PoolSwap.quotePlan x.file p b old) q
      (if p.cfg.baseInput then 1 else 0) m full =
      (SwapExecution.execute p q m full).map fun pair => ⟨[pair.2],[]⟩ :=
  CodeC10PoolSwap.quote (poolImage.all x mem pool) valid region e q m full old

section
open SoraSwap CodeC10PoolSwap
variable {x : Loaded} (mem : x ∈ compiled) (pool : x.file.owner = CodePoolABI.owner)
  {n : Nat} {e : CodeQuoteEval.Inputs} {v : SwapIntent.Venue n} {i : Fin n}
  {stock : SwapFees.Inventory} {b : Nat} (snap : CodePoolExecution.Snapshot v e i)
  (region : FillHeap.Allocated b) (linked : SwapFees.Linked v.pool stock)
include mem pool snap region linked

theorem poolOrder (q m : Nat) (full : Bool) (old : FillHeap.Heap) (r : FillReader.Reg) :
    prepare x.file e v b q m full old r stock = (SwapExecution.execute v.pool q m full).map fun pair =>
      (CodePoolLedger.plan v i q pair,cursor v.pool q,updated v.pool q stock) :=
  prepared (poolImage.all x mem pool) snap region linked q m full old r

theorem poolRollback {q m : Nat} {full : Bool} (old : FillHeap.Heap) (r : FillReader.Reg)
    (auth : Ledger.Admit n) (l : Ledger.State n)
    (failed : ∀ used paid, SwapExecution.execute v.pool q m full = some (used,paid) →
      Ledger.run auth l (transfers v i used paid) = none) :
    commit x.file e v b q m full old r stock auth l = (l,v.pool.active,stock) :=
  rollback (poolImage.all x mem pool) snap region linked old r auth l failed

theorem poolSettlement {q m used paid : Nat} {full : Bool} (old : FillHeap.Heap) (r : FillReader.Reg)
    {auth : Ledger.Admit n} {l next : Ledger.State n}
    (trade : SwapExecution.execute v.pool q m full = some (used,paid))
    (sent : Ledger.run auth l (transfers v i used paid) = some next) :
    commit x.file e v b q m full old r stock auth l =
      (next,cursor v.pool q,updated v.pool q stock) ∧
    SwapExecution.Report v.pool q m used paid full ∧
    next.balance v.input i + used = l.balance v.input i ∧
    next.balance v.input v.vault = l.balance v.input v.vault +
      (SwapExecution.deposits v.pool q + SwapExecution.fees v.pool q) ∧
    next.balance v.output v.vault + SwapExecution.withdrawals v.pool q = l.balance v.output v.vault ∧
    next.balance v.output i = l.balance v.output i + paid ∧
    (∀ asset, next.supply asset = l.supply asset) ∧
    ∀ asset, asset ≠ v.input → asset ≠ v.output → next.balance asset = l.balance asset :=
  settlement (poolImage.all x mem pool) snap region linked old r trade sent
end
"""


ROUTED_THEOREMS = ("routedSwaps", "routedChild", "routedCommit",
                   "dlmmPrograms", "dlmmHistories", "dlmmRelease", "dlmmSigners", "dlmmPayout")
ROUTED_PROOF = """
theorem routedSwaps : CodeC10RoutedSwap.Bound compiled targetCalls :=
  CodeC10RoutedSwap.bound poolImage routerTargets

section
open CodeC10RoutedSwap
variable {router pool : CodeC10Policy.Loaded}
  (rm : router ∈ compiled) (rn : router.file.owner = CodeC10RouteTable.owner)
  (pm : pool ∈ compiled) (pn : pool.file.owner = CodePoolABI.owner)
  {n : Nat} {e u : CodeQuoteEval.Inputs} {v : SwapIntent.Venue n} {i : Fin n}
  {b address q limit d : Nat} {x : Int} {m : CodeRouteTable.Method}
  {old : FillHeap.Heap} {reg : FillReader.Reg} {stock : SwapFees.Inventory}
  (outer : CodeRoutePool.Snapshot v e i address)
  (inner : CodePoolExecution.Snapshot v u v.router)
  (region : FillHeap.Allocated b) (linked : SwapFees.Linked v.pool stock)
  (write : m ≠ .direct) (direction : CodeRoutePrograms.side m x = CodeRoutePrograms.code v.base)
include rm rn pm pn outer inner region linked write direction

theorem routedChild {r : CodeRouteEval.Receipt}
    (done : CodeC10RouteEval.stage router.file e (answer pool.file u v address b old reg stock)
      d m q x limit = some r) :
    ∃ a, CodeC10PoolSwap.prepare pool.file u v b q limit true old reg stock =
        some (a,CodeC10PoolSwap.cursor v.pool q,CodeC10PoolSwap.updated v.pool q stock) ∧
      a.result = r.result ∧ CodeC10RoutePool.expand v address r.actions = some
        (⟨v.input,.transfer i v.router q⟩ :: a.ops ++
          [⟨v.output,.transfer v.router i r.result⟩]) :=
  child (routerTargets router rm rn).code (poolImage.all pool pm pn)
    outer inner region linked write direction done

theorem routedCommit (old : FillHeap.Heap) (reg : FillReader.Reg) (d q limit : Nat)
    (auth : Ledger.Admit n) (s : Ledger.State n) :
    commit router.file pool.file e u v address b old reg stock d m q x limit auth s =
      (if CodeRouteEval.Allowed e q (CodeRoutePrograms.code v.base) then
        (SwapExecution.execute v.pool q limit true).bind fun pair =>
          (Ledger.run auth s (Flows.route v.input v.output i v.router v.vault q pair.2)).map
            fun ledger => (ledger,CodeC10PoolSwap.cursor v.pool q,CodeC10PoolSwap.updated v.pool q stock)
      else none).getD (s,v.pool.active,stock) :=
  commitExact (routerTargets router rm rn).code (poolImage.all pool pm pn)
    outer inner region linked write direction
end

theorem dlmmPrograms : CodeC10DlmmReplay.Programs compiled targetCalls :=
  CodeC10DlmmReplay.programs routedSwaps (by decide +kernel)

theorem dlmmHistories : CodeC10DlmmReplay.Histories compiled targetCalls :=
  CodeC10DlmmReplay.histories dlmmPrograms

theorem dlmmRelease : CodeC10DlmmRelease.Certified compiled targetCalls :=
  CodeC10DlmmRelease.certified dlmmHistories poolKeys

theorem dlmmSigners : CodeC10DlmmOrigin.Traced compiled targetCalls :=
  CodeC10DlmmOrigin.traced linkedChain poolKeys dlmmRelease

theorem dlmmPayout : CodeC10DlmmPayout.Bound compiled targetCalls :=
  CodeC10DlmmPayout.bound dlmmSigners dlmmRelease
"""


EPOCH = "batch_amm.epoch_auction"
EPOCH_PROOF = """
theorem epochImage : SoraSwap.CodeEpochImage.Bundle compiled bundle :=
  SoraSwap.CodeEpochImage.verified (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

open SoraSwap in
theorem epochWindows : ∀ x ∈ compiled, x.file.owner = CodeEpochBlocks.owner →
    CodeEpochWindows.Checked x :=
  CodeEpochWindows.verified epochImage (by decide +kernel)

open SoraSwap in
theorem epochPacket {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {n : Nat} {auth : Ledger.Admit n} {start finish : Ledger.State n}
    {c : AuctionPosted.Manager n} {actor : Fin n} {r : AuctionPosted.Route} {op : Ledger.Op n}
    (selected : CodeEpochPosting.Selected c actor r op)
    (ran : Ledger.step auth start op = some finish) :
    CodeEpochPosting.Matched x.file auth start finish c actor r op :=
  CodeEpochPosting.matched (epochImage.all x mem owner) selected ran

open SoraSwap SoraSwap.AuctionPosted SoraSwap.MultiSigner in
theorem epochReceipt {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {n : Nat} {p : SignerTimeline.Population} {d : PostedHistory.Policy n}
    {s v : AuctionPosted.State n} {c : Manager n}
    {xs : List (MultiSigner.Step p n)} {before after : List (Row n)} {row : Row n}
    (directory : SharedSafety.Coherent (events xs))
    (accepted : SharedSafety.accept d.users s.ledger xs (WriterAudit.permits d) = true)
    (codec : ∀ key, p.fields key = BodyCodec.decode)
    (initial : Ready c s)
    (scanned : PostedHistory.scan (AuctionPosted.step d c) s
      (PostedHistory.posted s.ledger xs) = some v)
    (split : journal s.ledger xs = before ++ row :: after) :
    ∃ l call tail left right u w time approval req a b user id r i j delivery,
      WriterReceipt.Receipt d s.ledger xs before row after l call tail left right u w time approval req ∧
      SharedSafety.Protected xs approval.ticket.key ∧
      SharedSafety.Earliest l approval.ticket.key req j delivery ∧
      CodeEpochOrigins.Source (p := p) d c approval req user r id i j delivery ∧
      CodeEpochSigned.Paid c a b v approval.ticket user left row.op right r id i ∧
      CodeEpochReceipt.Called x call.inv.auth a b c user id row.op r i ∧
      CodeEpochRows.Batch x call.inv.auth a b v c approval.ticket user id left row.op right r i ∧
      ∀ codecs creds idle texts files,
        PrivateCoverage.scan codecs creds (events xs) idle texts files = true →
        CodeEpochOrigins.Protected xs approval.ticket.key j delivery codecs creds texts idle files :=
  CodeEpochRows.atRow (epochImage.all x mem owner) directory accepted codec initial scanned split

open SoraSwap in
theorem epochSubmit {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {n : Nat} {c : AuctionPosted.Manager n} {user : Fin n}
    {s v finish : AuctionPosted.State n} {r : AuctionPosted.Route} {t : AssetIntent.Ticket}
    {left right : List (Ledger.Op n)} {op : Ledger.Op n} {auth : Ledger.Admit n}
    {id side q limit : Nat}
    (signed : CodeEpochSigned.Paid c s v finish t user left op right r id (.submit side q limit))
    (paid : Ledger.step auth s.ledger op = some v.ledger)
    {main move : CodeEpochMachine.Host} (readHost : CodeEpochMachine.Host)
    (path : CodeEpochOrder.Agrees main (CodeEpochSubmit.replies (side == 1) (!s.book.free.isEmpty) true)
      (CodeEpochSubmit.submitted (side == 1) (!s.book.free.isEmpty)))
    (answers : CodeEpochMove.Answers move user c.pool.vault q) :
    r = .submit ∧ left = [] ∧ right = [] ∧
    CodeEpochPrincipal.Applied (CodeEpochBind.execute (CodeEpochBlocks.load x.file) c user q
      (.root .submit) main readHost move) auth s v op :=
  CodeEpochPrincipal.submit (epochImage.all x mem owner) signed paid readHost path answers

open SoraSwap in
theorem epochCancel {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {n : Nat} {c : AuctionPosted.Manager n} {user : Fin n}
    {s v finish : AuctionPosted.State n} {r : AuctionPosted.Route} {t : AssetIntent.Ticket}
    {left right : List (Ledger.Op n)} {op : Ledger.Op n} {auth : Ledger.Admit n} {id : Nat}
    (signed : CodeEpochSigned.Paid c s v finish t user left op right r id .cancel)
    (paid : Ledger.step auth s.ledger op = some v.ledger) :
    r = .cancel ∧ left = [] ∧ right = [] ∧
    ∃ cfg paused o j, c.phase = .active cfg paused ∧ s.book.lookup id = some (o,j) ∧
      o.owner = user ∧ o.slot.status = 1 ∧
      ∀ main readHost move : CodeEpochMachine.Host,
        CodeEpochOrder.Agrees main (CodeEpochCancel.replies o.slot.bid) (CodeEpochCancel.cancelled o.slot.bid) →
        CodeEpochOrder.Agrees readHost CodeEpochOrder.present CodeEpochOrder.amountLog →
        CodeEpochMove.Answers move c.pool.vault user (o.slot.amount * AuctionPosted.scale cfg o.slot.bid) →
        CodeEpochPrincipal.Applied (CodeEpochBind.execute (CodeEpochBlocks.load x.file) c user
          (o.slot.amount * AuctionPosted.scale cfg o.slot.bid) (.root .cancel) main readHost move)
          auth s v op :=
  CodeEpochPrincipal.cancel (epochImage.all x mem owner) signed paid

open SoraSwap in
theorem epochRefund {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {h : CodeEpochMachine.Host} (src : CodeEpochSettle.Source) (bid : Bool) (reason : CodeEpochSettle.Skip)
    (answers : CodeEpochOrder.Agrees h (CodeEpochSettle.replies src bid reason)
      (CodeEpochSettle.full src bid reason)) :
    CodeEpochMachine.invoke (CodeEpochBlocks.load x.file) (.root .settle) h =
      some (CodeEpochSettle.full src bid reason) :=
  CodeEpochSettle.replay (epochImage.all x mem owner) src bid reason answers

open SoraSwap in
theorem epochFirstFill {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {h : CodeEpochMachine.Host} (src : CodeEpochSettle.Source) (bid : Bool)
    (answers : CodeEpochOrder.Agrees h (CodeEpochFill.answers src bid true)
      (CodeEpochFill.filled src bid)) :
    CodeEpochMachine.invoke (CodeEpochBlocks.load x.file) (.root .settle) h =
      some (CodeEpochFill.filled src bid) :=
  CodeEpochFill.replay (epochImage.all x mem owner) src bid answers

open SoraSwap in
theorem epochIsolation {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    (p : CodeEpochIsolation.Path) {host : CodeEpochMachine.Host}
    (agrees : CodeEpochOrder.Agrees host p.replies p.result)
    (other : CodeEpochMachine.Cell) (apart : other ≠ .id) (new : CodeEpochMachine.Host) :
    CodeEpochMachine.invoke (CodeEpochBlocks.load x.file) p.frame
      (CodeEpochBoundary.replace other host new) =
    CodeEpochMachine.invoke (CodeEpochBlocks.load x.file) p.frame host :=
  CodeEpochBoundary.independent (epochImage.all x mem owner) p agrees other apart new

open SoraSwap in
theorem epochFields {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {ops : List CodeEpochFields.Operation} {t : CodeEpochFields.Store}
    (ran : CodeEpochFields.Reachable x ops t) :
    (ops.filterMap CodeEpochFields.submittedID).Nodup ∧
    (∀ a reuse, CodeEpochFields.Operation.submit a reuse ∈ ops → t a.id = a.row) ∧
    (∀ i k, (t i k).isSome →
      ∃ a reuse, CodeEpochFields.Operation.submit a reuse ∈ ops ∧ a.id = i ∧ t i = a.row) ∧
    (∀ i, (t i .owner).isSome → (t i .limit).isSome) :=
  CodeEpochFields.invariant (epochImage.all x mem owner) ran

open SoraSwap in
theorem epochRefundRow {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {n : Nat} {c : AuctionPosted.Manager n} {user : Fin n}
    {e : AuctionSettlement.Epoch} {o : AuctionSettlement.Slot} {pre : List AuctionSettlement.Slot}
    {main readHost first second : CodeEpochMachine.Host} {left right : List (Ledger.Op n)}
    {op : Ledger.Op n} (src : CodeEpochSettle.Source)
    (found : CodeEpochSigned.Located c user
      (CodeEpochSigned.lines c e o (AuctionSettlement.Projection.receipt o
        (AuctionSettlement.Projection.fill e o pre))) left op right)
    (path : CodeEpochOrder.Agrees main
      (CodeEpochSettle.replies src o.bid (CodeEpochRefund.reason e))
      (CodeEpochSettle.full src o.bid (CodeEpochRefund.reason e)))
    (read : CodeEpochOrder.Agrees readHost CodeEpochOrder.present CodeEpochOrder.amountLog)
    (different : c.pool.vault ≠ user)
    (noPay : CodeEpochMove.Answers first c.pool.vault user 0)
    (answer : CodeEpochMove.Answers second c.pool.vault user (CodeEpochRefund.amount e o))
    (skip : AuctionSettlement.Projection.skipped e o = true) :
    left = [] ∧ right = [] ∧
    CodeEpochRefund.execute (CodeEpochBlocks.load x.file) c user e o main readHost first second = some [op] :=
  CodeEpochRefund.located (epochImage.all x mem owner) src found path read different noPay answer skip

open SoraSwap SoraSwap.CodeEpochScanIsolation SoraSwap.CodeEpochPrefix in
theorem epochScanIsolation {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {s : Search} {a b : Answers} (first : Faithful s a) (same : Same s a b) :
    let body := CodeEpochBlocks.load x.file
    report body a = report body b ∧ scan body a = scan body b ∧
      (∀ i, i ∈ offsets (report body b) ↔ Reached s i) := by
  have checked := epochImage.all x mem owner
  obtain ⟨logs,_,result⟩ := isolated checked first same
  exact ⟨logs,result,fun _ => observed checked (faithful first same)⟩

open SoraSwap in
theorem epochSizing {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    (a : CodeEpochSizing.Helper) (host : CodeEpochMachine.Host) :
    CodeEpochMachine.invoke (CodeEpochBlocks.load x.file) a.frame host =
      if CodeEpochSizing.Answered host (CodeEpochSizing.prediction host a).log then
        some (CodeEpochSizing.prediction host a) else none :=
  CodeEpochSizing.complete (epochImage.all x mem owner) a host

open SoraSwap SoraSwap.CodeEpochInvoke in
theorem epochClose {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {now d key stop active status deadline : Nat} {m : CodeEpochExec.Memory} {t : AuctionScan.Table}
    {codes : Nat → Nat} {g : AuctionClose.Projection.Grid} {p : AuctionResume.Projection.Progress}
    {base quote : Bool} (native : Bool)
    (book : Auction m t codes g p key stop active status deadline base quote)
    (sound : Sound t g p stop) :
    CodeEpochClose.called x now d native m =
      some (answer m g key (AuctionResume.Projection.invoke t (CodeEpochTotals.sides codes) key stop
        active g p native status deadline now base quote)) :=
  CodeEpochClose.call_eq (epochImage.all x mem owner) native book sound

open SoraSwap SoraSwap.AuctionBook.Projection in
theorem epochEnds {x : Loaded} (mem : x ∈ compiled) (owner : x.file.owner = CodeEpochBlocks.owner)
    {n N d : Nat} {P : AuctionClose.Pool N} {t : AuctionScan.Table} {c : Config} {b : Book N}
    {origin initial : Ledger.State N} {m : CodeEpochExec.Memory}
    (history : AuctionBook.Reachable P c origin b initial) (indexed : AuctionScan.Indexed t c b [])
    (some_ : b.active ≠ 0) (run : CodeEpochClose.Runs x d t c b n m) :
    n ≤ 64 ∧ ∀ now ≥ c.deadline, ∀ native,
      (n < 64 ∧ ∃ q, CodeEpochClose.called x now d native m =
        some (.ok ([.raw 0],CodeEpochSearch.save m c.grid q))) ∨
      CodeEpochClose.called x now d native m = some (.ok ([.raw 0],CodeEpochInvoke.commit m c.grid c.epoch
        ⟨none,some (AuctionClose.Projection.compute c.grid (slots b),now),native⟩)) :=
  CodeEpochClose.ends (epochImage.all x mem owner) history indexed some_ run
"""


def service(word: int) -> int | None:
    return word & 0xffffff if word >> 24 == 0x60 else None


def signed(word: int, width: int) -> int:
    sign = 1 << (width - 1)
    return ((word & (2 * sign - 1)) ^ sign) - sign


def outgoing(pc: int, word: int) -> tuple[int, ...]:
    """Edges for witness search only. Lean checks the entire original text."""
    op = word >> 24
    if op in (0x48, 0x49) or service(word) == 4:
        return ()
    if 0x40 <= op <= 0x45:
        return pc + 1, pc + signed(word, 14)
    if op == 0x46:
        link = (word >> 19) & 31
        if link > 1:
            raise ValueError(f"unsupported link register at byte PC {pc * 4}")
        dst = pc + signed(word, 19)
        return (dst, pc + 1) if link else (dst,)
    if op in (0x4a, 0x4b):
        dst = pc + signed(word, 24)
        return (dst, pc + 1) if op == 0x4b else (dst,)
    return (pc + 1,)


def image(index: int, owner: str, raw: bytes) -> Proof:
    if not re.fullmatch(r"[a-z0-9_]+\.[a-z0-9_]+", owner):
        raise ValueError("invalid contract identifier")
    _, offset, methods = c10_header.parse(raw)
    words = [w for w, in struct.iter_unpack("<I", raw[offset:])]
    edges = [outgoing(i, word) for i, word in enumerate(words)]
    targets = {i: op for i, w in enumerate(words) if (op := service(w)) in BITS}
    flags = propagate(edges, [BITS.get(service(w), 0) for w in words])
    roots, routes = [], []
    count = 0
    for method, address in methods:
        start = address // 4
        proofs = witnesses(edges, targets, start)
        if sum(BITS[s] for s in proofs) != flags[start]:
            raise ValueError(f"{owner}.{method}: path and closure disagree")
        count += len(proofs)
        roots.append(f'⟨"{method}",{address},{flags[start]}⟩')
        routes.append("[" + ",".join(f"({s},{path})" for s, path in proofs.items()) + "]")
    i = index
    src = f"""
def raw{i} : File := ⟨"{owner}",{len(raw)},0x{raw[::-1].hex()},{offset}⟩
def roots{i} : List Root := [{','.join(roots)}]
def routes{i} : List Routes := [{','.join(routes)}]
def labels{i} : Nat := {pack(flags):#x}
theorem certified{i} : Certified raw{i} roots{i} :=
  certify labels{i} {(len(words) - 1).bit_length()} routes{i}
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
"""
    return Proof(src, [f"{owner}.{name}" for name, _ in methods], len(words), count)


def projection(images: Images, snapshot: Snapshot, nodes: dict[str, access.Function],
               compared: list[str]) -> tuple[str, str]:
    """Require the full certificate for every present specialized contract."""
    names: tuple[str, ...] = ()
    pool = POOL in images.files
    if pool:
        names += POOL_THEOREMS
    epoch = EPOCH in images.files
    if epoch:
        names += ("epochImage", "epochWindows", "epochPacket", "epochSubmit", "epochCancel",
                  "epochRefund", "epochFirstFill", "epochSizing", "epochReceipt", "epochScanIsolation",
                  "epochFields", "epochIsolation", "epochRefundRow", "epochClose", "epochEnds")
    imports = (
        *(["import SoraSwap.CodeC10PoolKeys", "import SoraSwap.CodeC10PoolSwap"] if pool else []),
        *(["import SoraSwap.CodeEpochBoundary", "import SoraSwap.CodeEpochWindows",
           "import SoraSwap.CodeEpochScanIsolation", "import SoraSwap.CodeEpochRows",
           "import SoraSwap.CodeEpochClose"] if epoch else []),
    )
    programs = (
        *([POOL_PROOF] if pool else []),
        *([EPOCH_PROOF] if epoch else []),
    )
    return instruction_projection(images, snapshot, nodes, compared, imports=imports,
                                  programs=programs, extra_theorems=names)


def instruction_projection(images: Images, snapshot: Snapshot, nodes: dict[str, access.Function],
                           compared: list[str], *, imports: tuple[str, ...] = (),
                           programs: tuple[str, ...] = (),
                           extra_theorems: tuple[str, ...] = ()) -> tuple[str, str]:
    """Compile the common control and role checks, with any accompanying program proofs."""
    proofs = [image(i, key, bytes.fromhex(file["artifact_hex"]))
              for i, (key, file) in enumerate(images.files.items())]
    labels = [m for proof in proofs for m in proof.methods]
    public = sorted(name for name, node in nodes.items() if node.kind != "private")
    if not proofs or sorted(labels) != public or sorted(compared) != public:
        raise ValueError("C10 entrypoints, public plans and function inventory disagree")
    n = len(proofs)
    forward = [public.index(m) for m in labels]
    backward = [labels.index(m) for m in public]
    names = tuple(f"certified{i}" for i in range(n)) + extra_theorems
    loaded = ",".join(f"⟨raw{i},roots{i},certified{i}⟩" for i in range(n))
    lines = [
        *imports,
        PRELUDE, *(proof.source for proof in proofs),
        *access.bundle_declarations(nodes, snapshot.origins()),
        "set_option maxRecDepth 65536", "set_option maxHeartbeats 60000000",
        "open SoraSwap.CodeC10Policy",
        f"def compiled : List Loaded := [{loaded}]",
        "theorem controlFlow : Verified compiled bundle :=",
        f"  verified checked {forward} {backward} (by decide +kernel) (by decide +kernel)",
        "theorem instructionCoverage : SoraSwap.CodeC10Trace.Coverage compiled bundle :=",
        "  SoraSwap.CodeC10Trace.coverage controlFlow (by decide +kernel)",
        "theorem instructionTrace : SoraSwap.CodeC10Trace.Result compiled bundle :=",
        "  SoraSwap.CodeC10Trace.verified instructionCoverage (by decide +kernel) (by decide +kernel) checked",
        *programs,
        access.theorem_audit((*names, "controlFlow", "instructionCoverage", "instructionTrace",
                              "checked", "allPaths", "exact_transfer", "exact_burn",
                              "exact_mint", "exact_register")),
    ]
    words = sum(p.words for p in proofs)
    paths = sum(p.paths for p in proofs)
    summary = (f"Lean checked {words} C10 instructions in {n} images, {len(labels)} entrypoints and "
               f"{paths} static paths to principal or cross-contract calls.")
    return "\n".join(lines), summary


def activations(source: str, images: Images) -> str:
    """Add the sparse facts, positive witnesses and ranks for the same files."""
    from check_c10_values import certificates as values
    from check_c10_ranks import certificates as ranks
    from check_c10_helpers import certificates as helpers
    from check_c10_issue import certificates as launch
    facts, fact_names = values(images)
    levels, rank_names = ranks(images)
    captures, capture_names = helpers(images)
    sale, sale_names = launch(images)
    return "\n".join([
        "import SoraSwap.CodeC10Locations", "import SoraSwap.CodeC10Prefixes",
        "import SoraSwap.CodeC10PrivateReads", "import SoraSwap.CodeC10N3xCaller",
        "import SoraSwap.CodeC10N3xDisclosure",
        "import SoraSwap.CodeC10N3xABI",
        "import SoraSwap.CodeC10N3xSites",
        "import SoraSwap.CodeC10N3xChecks",
        "import SoraSwap.CodeC10HostAudit",
        "import SoraSwap.CodeC10Upstream", "import SoraSwap.CodeC10Physical",
        "import SoraSwap.CodeC10ComputeFailure", "import SoraSwap.CodeC10RoutedSwap",
        "import SoraSwap.CodeC10DlmmJournal", "import SoraSwap.CodeC10Custody", source,
        "open SoraSwap", captures, facts, levels, sale,
        "theorem computedHelpers : CodeC10Computed.All compiled :=",
        "  CodeC10Computed.verified (by decide +kernel)",
        "theorem computeFailure : CodeC10ComputeFailure.All compiled :=",
        "  CodeC10ComputeFailure.verified computedHelpers (by decide +kernel)",
        "theorem computedCoverage : CodeC10Computed.Covered compiled :=",
        "  CodeC10Computed.covered verifiedWrites computedHelpers",
        "theorem routerPrograms : CodeC10RouteTable.All compiled :=",
        "  CodeC10RouteTable.verified (by decide +kernel)",
        "theorem routerTargets : CodeC10RouteLink.All compiled targetCalls :=",
        "  CodeC10RouteLink.checked linkedDispatch routerPrograms (by decide +kernel)",
        ROUTED_PROOF,
        "theorem typedReads : CodeC10Data.All compiled :=",
        "  CodeC10Data.verified (by decide +kernel)",
        "theorem validActivations : CodeC10Activation.Verified compiled :=",
        "  ⟨verifiedWrites, earlierValues, reachableValues, typedReads, activationRanks⟩",
        "theorem activatedWrites : CodeC10Activation.Covered compiled :=",
        "  CodeC10Activation.covered validActivations",
        "theorem privateReadOperands : CodeC10PrivateReads.Covered compiled :=",
        "  CodeC10PrivateReads.covered validActivations",
        "theorem n3xAuthority : CodeC10Authority.All compiled :=",
        "  CodeC10Authority.verified (by decide +kernel)",
        "theorem n3xAmounts : CodeC10N3xAmounts.All compiled :=",
        "  CodeC10N3xAmounts.verified validActivations n3xAuthority (by decide +kernel)",
        "theorem n3xAmountSites : ∃ x ∈ compiled, x.file.owner = CodeRecipes.hub ∧",
        "    ∀ s, CodeC10N3xAmounts.Verified x s :=",
        "  CodeC10N3xAmounts.covered n3xAmounts verifiedWrites",
        "theorem n3xCompute : CodeC10N3xCompute.All compiled :=",
        "  CodeC10N3xCompute.verified (by decide +kernel)",
        "theorem n3xPlan : CodeC10N3xPlan.Covered compiled :=",
        "  CodeC10N3xPlan.covered n3xCompute n3xAmountSites",
        "theorem n3xTrace : CodeC10N3xTrace.All compiled :=",
        "  CodeC10N3xTrace.verified (by decide +kernel)",
        "theorem n3xGuards : CodeC10N3xGuards.All compiled :=",
        "  CodeC10N3xGuards.verified (by decide +kernel)",
        "theorem n3xExecution : CodeC10N3xExecution.Covered compiled :=",
        "  CodeC10N3xExecution.covered validActivations n3xPlan n3xTrace n3xGuards (by decide +kernel)",
        "theorem n3xCaller : CodeC10N3xCaller.Covered compiled :=",
        "  CodeC10N3xCaller.covered n3xExecution (by decide +kernel)",
        "theorem n3xABI : CodeC10N3xABI.Covered compiled :=",
        "  CodeC10N3xABI.covered n3xCaller (by decide +kernel)",
        "theorem n3xSites : CodeC10N3xSites.Covered compiled :=",
        "  CodeC10N3xSites.covered n3xABI (by decide +kernel)",
        "theorem n3xChecks : CodeC10N3xChecks.Covered compiled :=",
        "  CodeC10N3xChecks.covered n3xSites (by decide +kernel)",
        "theorem imageCoverage : CodeC10Coverage.Verified compiled bundle targetCalls :=",
        "  ⟨deliveredWrites, validActivations, verifiedHelpers, computedHelpers,",
        "   routerTargets, registeredAsset, by decide +kernel⟩",
        "def operations : CodePhysical.Index := CodeC10Physical.index compiled targetCalls",
        "theorem physicalSites : CodeC10Physical.Result compiled bundle targetCalls operations",
        "    [34,4,3,1,targetCalls.flatten.length] :=",
        "  CodeC10Physical.verified deliveredWrites (by decide +kernel) (by decide +kernel)",
        "    (by decide +kernel)",
        "theorem upstreamInputs : CodeC10Upstream.Derives compiled :=",
        "  CodeC10Upstream.derives imageCoverage",
        "theorem custodySites : CodeC10Custody.Static compiled bundle targetCalls :=",
        "  CodeC10Custody.receipt imageCoverage",
        "theorem custodyEvents : CodeC10Custody.Captured compiled bundle targetCalls :=",
        "  CodeC10Custody.captured imageCoverage",
        "theorem protectedWrites : CodeC10Capture.Protects compiled bundle :=",
        "  CodeC10Capture.protects imageCoverage",
        "theorem publicDisclosure : CodeC10Exposure.Disclosure compiled bundle :=",
        "  CodeC10Exposure.disclosure imageCoverage",
        "theorem hostQueue : CodeC10HostAudit.Refinement compiled bundle :=",
        "  CodeC10HostAudit.refinement imageCoverage",
        "theorem locatedDisclosure : CodeC10Locations.Disclosure compiled bundle :=",
        "  CodeC10Locations.disclosure imageCoverage",
        "theorem protectedAppend : CodeC10Boundary.Composes compiled bundle :=",
        "  CodeC10Boundary.composes imageCoverage",
        "theorem protectedPartitions : CodeC10Scan.Partitions compiled bundle :=",
        "  CodeC10Scan.partitions imageCoverage",
        "theorem protectedReadback : CodeC10Readback.Disclosure compiled bundle :=",
        "  CodeC10Readback.disclosure protectedPartitions",
        "theorem protectedPrefixes : CodeC10Prefixes.Disclosure compiled bundle :=",
        "  CodeC10Prefixes.disclosure protectedReadback",
        access.theorem_audit((*capture_names, *fact_names, *rank_names, *sale_names,
                              "computedHelpers", "computeFailure", "computedCoverage",
                              "routerPrograms",
                              "routerTargets", *ROUTED_THEOREMS, "typedReads", "validActivations", "activatedWrites",
                              "privateReadOperands", "n3xAuthority", "n3xAmounts",
                              "n3xAmountSites", "n3xCompute", "n3xPlan", "n3xTrace", "n3xGuards",
                              "n3xExecution", "n3xCaller", "n3xABI", "n3xSites", "n3xChecks", "imageCoverage",
                              "physicalSites", "upstreamInputs", "custodySites", "custodyEvents",
                              "protectedWrites", "publicDisclosure", "hostQueue", "locatedDisclosure",
                              "protectedAppend", "protectedPartitions", "protectedReadback",
                              "protectedPrefixes")),
    ])


def predicate_mask(raw: bytes) -> str:
    """Suggest the zero tests and signed comparisons to recheck in Lean."""
    _, offset, _ = c10_header.parse(raw)
    zeros = 0
    signed_pairs = set()
    words = raw[offset:]
    for word, in struct.iter_unpack("<I", words):
        op, left, right = word >> 24, (word >> 19) & 31, (word >> 14) & 31
        if op in (0x40, 0x41) and right == 0:
            zeros |= 1 << left
        elif op == 0x43:
            signed_pairs.add((left, right))
    pairs = ",".join(f"({x},{y})" for x, y in sorted(signed_pairs))
    depth = (len(words) // 4 - 1).bit_length()
    return f"(⟨{zeros:#x},[{pairs}]⟩,{depth})"


def predicates(images: Images) -> str:
    masks = [predicate_mask(bytes.fromhex(f["artifact_hex"])) for f in images.files.values()]
    # Separate kernel reductions keep intermediate words local to one image.
    checks = tuple(f"branchCheck{i}" for i in range(len(masks)))
    rows = [
        f"theorem {name} : CodeC10Predicates.checkAll [⟨raw{i},roots{i},certified{i}⟩] "
        f"[{masks[i]}] := by decide +kernel"
        for i, name in enumerate(checks)
    ]
    return "\n".join([
        "open SoraSwap",
        f"def branchBounds : CodeC10Predicates.Bounds := [{','.join(masks)}]",
        *rows,
        "theorem branchPrivacy : CodeC10Predicates.Catalog compiled branchBounds := by",
        "  apply CodeC10Predicates.catalog",
        *(f"  apply CodeC10Predicates.combine {name}" for name in checks),
        "  rfl",
        access.theorem_audit((*checks, "branchPrivacy")),
    ])


def guest(images: Images) -> str:
    """Check instruction effects, literal loads and call shapes in the kernel."""
    checks = []
    rows = []
    for i, file in enumerate(images.files.values()):
        raw = bytes.fromhex(file["artifact_hex"])
        _, offset, _ = c10_header.parse(raw)
        depth = ((len(raw) - offset) // 4 - 1).bit_length()
        end = 96 + int.from_bytes(raw[79:87], "little")
        table = c10_header._fields(raw[96:end], 14)[9]
        count = int.from_bytes(table[:8], "little")
        checks.append(f"guestCheck{i}")
        rows.extend([
            f"theorem guestCheck{i} : CodeC10GuestCatalog.Complete raw{i} roots{i} {count} :=",
            f"  CodeC10GuestCatalog.complete (x := ⟨raw{i},roots{i},certified{i}⟩) "
            f"(depth := {depth}) (by decide +kernel)",
            f"theorem literalCheck{i} : CodeC10Pointers.check raw{i} = true := by decide +kernel",
        ])
    literal_checks = tuple(f"literalCheck{i}" for i in range(len(checks)))
    return "\n".join([
        "open SoraSwap",
        *rows,
        "theorem guestCatalog : CodeC10GuestCatalog.Catalog compiled := by",
        *(f"  apply CodeC10GuestCatalog.cons (x := ⟨raw{i},roots{i},certified{i}⟩) {name}"
          for i, name in enumerate(checks)),
        "  exact CodeC10GuestCatalog.empty",
        "theorem literalTables : CodeC10LiteralLoads.Tables compiled := by",
        *(f"  apply CodeC10LiteralLoads.cons (x := ⟨raw{i},roots{i},certified{i}⟩) {name}"
          for i, name in enumerate(literal_checks)),
        "  exact CodeC10LiteralLoads.empty",
        "theorem literalLoads : CodeC10LiteralLoads.Verified compiled :=",
        "  CodeC10LiteralLoads.verified guestCatalog literalTables",
        access.theorem_audit((*checks, "guestCatalog", *literal_checks, "literalTables", "literalLoads")),
    ])


def guest_assets() -> str:
    return "\n".join([
        "theorem guestAssets : CodeC10GuestAssets.Verified compiled bundle targetCalls :=",
        "  CodeC10GuestAssets.verified guestCatalog byteControl",
        "theorem resultDisclosure : CodeC10GuestDisclosure.Disclosure compiled :=",
        "  CodeC10GuestDisclosure.disclosure compiled",
        access.theorem_audit(("guestAssets", "resultDisclosure")),
    ])


def writer_arguments() -> str:
    """Check both embedded schemas in small, consecutive kernel reductions."""
    # NumericCoverage.inventory fixes the 87 writer signatures. Lean checks
    # that no signatures remain once the last interval has been consumed.
    starts = range(0, 87, 5)
    names = [f"writerInterval{i}" for i in starts]
    return "\n".join([
        "set_option maxHeartbeats 60000000",
        "set_option maxRecDepth 65536",
        *(f"theorem writerInterval{i} : CodeC10ArgumentCatalog.interval compiled {i} 5 := "
          "by decide +kernel" for i in starts),
        "theorem writerArguments : CodeC10ArgumentCatalog.Verified compiled := by",
        "  change CodeC10ArgumentCatalog.From compiled 0",
        *(f"  apply CodeC10ArgumentCatalog.nextInterval {name}" for name in names),
        "  exact CodeC10ArgumentCatalog.done (by decide +kernel)",
        *access.abi_declarations(),
        "theorem writerAdmission : CodeC10ArgumentAdmission.Available compiled bundle :=",
        "  CodeC10ArgumentAdmission.available abiChecked writerArguments linkedChain",
        access.theorem_audit((*names, "writerArguments", "abiChecked", "writerAdmission")),
    ])


def dispatch_schemas(prefix: str, module: str) -> str:
    """Bound kernel memory by splitting the dense call rows from empty ones."""
    groups = ((0, 3), (3, 2), (5, 1), (6, 13), (19, 1))
    names = [f"{prefix}Interval{i}" for i, _ in groups]
    return "\n".join([
        "set_option maxHeartbeats 60000000",
        "set_option maxRecDepth 65536",
        *(f"theorem {prefix}Interval{i} : {module}.interval compiled targetCalls {i} {n} := "
          "by decide +kernel" for i, n in groups),
        f"theorem {prefix}Schemas : {module}.Verified compiled targetCalls := by",
        "  refine ⟨by decide +kernel,?_⟩",
        *(f"  apply {module}.nextInterval {name}" for name in names),
        f"  exact {module}.done (by decide +kernel)",
        access.theorem_audit((*names, f"{prefix}Schemas")),
    ])


def child_arguments() -> str:
    return dispatch_schemas("child", "CodeC10ChildSchema")


def dlmm_invocation() -> str:
    return "\n".join([
        "theorem dlmmInvocation : CodeC10DlmmInvocation.Bound compiled bundle targetCalls :=",
        "  CodeC10DlmmInvocation.bound byteControl dlmmPrograms childSchemas linkedChain dlmmPayout",
        "theorem dlmmJournal : CodeC10DlmmJournal.Bound compiled bundle targetCalls :=",
        "  CodeC10DlmmJournal.bound dlmmInvocation",
        access.theorem_audit(("dlmmInvocation", "dlmmJournal")),
    ])


def child_results() -> str:
    return dispatch_schemas("delivery", "CodeC10DeliverySchema")


def outcomes(count: int) -> str:
    """Check public modes and outer nodes one image per kernel reduction."""
    names = [f"outcomeInterval{i}" for i in range(count)]
    return "\n".join([
        *(f"theorem {name} : CodeC10RollbackCatalog.interval compiled bundle {i} 1 := "
          "by decide +kernel" for i, name in enumerate(names)),
        "theorem outcomeCatalog : CodeC10RollbackCatalog.Verified compiled bundle := by",
        "  refine ⟨?_,by decide +kernel⟩",
        *(f"  apply CodeC10RollbackCatalog.nextInterval {name}" for name in names),
        "  exact CodeC10RollbackCatalog.done (by decide +kernel)",
        access.theorem_audit((*names, "outcomeCatalog")),
    ])


def guest_journal() -> str:
    """Order every successful write and check the complete child tree."""
    return "\n".join([
        "theorem guestJournal : CodeC10GuestJournal.Verified compiled bundle targetCalls :=",
        "  CodeC10GuestJournal.verified guestAssets",
        "theorem guestLedger : CodeC10GuestLedger.Verified compiled bundle targetCalls :=",
        "  CodeC10GuestLedger.verified guestJournal",
        "theorem guestIsolation : CodeC10GuestIsolation.Isolated compiled bundle targetCalls :=",
        "  CodeC10GuestIsolation.isolated compiled bundle targetCalls",
        "theorem guestConfidentiality : CodeC10GuestConfidentiality.Protected compiled bundle targetCalls :=",
        "  CodeC10GuestConfidentiality.protectedState compiled bundle targetCalls",
        "theorem sequenceDisclosure : CodeC10GuestSequence.Disclosure compiled :=",
        "  CodeC10GuestSequence.disclosure compiled",
        access.theorem_audit(("guestJournal", "guestLedger", "guestIsolation",
                              "guestConfidentiality", "sequenceDisclosure")),
    ])


def byte_control(images: Images) -> str:
    """Apply strict byte-PC replay to the same image, root and call tables."""
    return "\n".join([
        predicates(images),
        "theorem byteControl : CodeC10ByteAudit.Checked compiled bundle targetCalls :=",
        "  CodeC10ByteAudit.checked imageCoverage",
        "theorem frameReturns : CodeC10FrameReturn.Returns compiled :=",
        "  CodeC10FrameReturn.returns compiled",
        access.theorem_audit(("byteControl", "frameReturns")),
    ])


def verify(images: Images, snapshot: Snapshot, nodes: dict[str, access.Function],
           compared: list[str], root: Path, *,
           publication: tuple[Path, Path] | None = None) -> str:
    if EPOCH not in images.files:
        raise ValueError("missing epoch auction in complete C10 bundle")
    if POOL not in images.files:
        raise ValueError("missing DLMM pool in complete C10 bundle")
    from check_code_sources import source_aliases
    from check_c10_selectors import extend as selector_proof, manifests
    sidecars = manifests(images, snapshot, root)
    asset_bindings.check(snapshot, nodes)
    source_aliases(snapshot)
    source, summary = projection(images, snapshot, nodes, compared)
    source, selectors = selector_proof(source, images, snapshot, nodes)
    from check_c10_targets import extend
    source, targets = extend(source, images, nodes)
    from check_c10_writes import extend as writes
    source, operands = writes(source, images)
    source = "\n".join([
        "import SoraSwap.CodeC10Delivery", source,
        "theorem deliveredWrites : CodeC10Delivery.Verified compiled bundle targetCalls :=",
        "  ⟨linkedChain, verifiedWrites⟩",
        access.theorem_audit(("deliveredWrites",)),
    ])
    authority = "\n".join(["import SoraSwap.CodeC10RollbackTree",
                           "import SoraSwap.CodeC10DeliveryTree",
                           "import SoraSwap.CodeC10ChildIsolation",
                           "import SoraSwap.CodeC10ArgumentAdmission",
                           "import SoraSwap.CodeC10GuestConfidentiality",
                           "import SoraSwap.CodeC10GuestDisclosure",
                           "import SoraSwap.CodeC10GuestAssets",
                           "import SoraSwap.CodeC10LiteralLoads",
                           "import SoraSwap.CodeC10ByteAudit", "import SoraSwap.CodeC10Predicates",
                           "import SoraSwap.CodeC10FrameReturn",
                           activations(source, images), byte_control(images), guest(images), guest_assets(),
                           guest_journal(), writer_arguments(), child_arguments(),
                           dlmm_invocation(), child_results(),
                           outcomes(len(images.files))])
    if publication is None:
        access.check_bundle(authority, ROOT / "formal")
    else:
        from check_c10_publication import replay
        frames, iroha_lean = publication
        replay(authority, tuple(images.files), frames, iroha_lean, snapshot, nodes)
    if sidecars != manifests(images, snapshot, root):
        raise ValueError("C10 selector manifests changed during replay")
    asset_bindings.check(snapshot, nodes)
    return (f"{summary} {selectors} {targets} {operands} Lean checked 21 activation-based writes, "
            "15 transfer helpers, four DLMM router transfers and the launchpad registration and mint. "
            "Lean checked all literal extents, pointer checksums and guest literal loads. "
            "Lean linked reviewed rows and captured events to signer custody under the stated trace assumptions.")


def read_build(snapshot: Snapshot, root: Path) -> Images:
    sources = {p.relative_to(ROOT): data for p, data in snapshot.sources.items()}
    current = {p.relative_to(root): p.read_bytes() for p in (root / "contracts").rglob("*.ko")}
    if (root / MANIFEST).read_bytes() != snapshot.manifest or sources != current:
        raise ValueError("C10 build manifest or sources differ from the proof snapshot")
    return Images.read(tomllib.loads(snapshot.manifest.decode())["contracts"], root)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build-root", type=Path, default=ROOT)
    parser.add_argument("--iroha-root", type=Path, required=True)
    parser.add_argument("--publication-frames", type=Path,
                        help="also prove the C10 signing frames exported by c10_publication_vectors.rs")
    args = parser.parse_args()
    root = args.build_root.resolve()
    review(args.iroha_root.resolve())
    snapshot = Snapshot.read(ROOT)
    _, contracts = load_project(ROOT / MANIFEST)
    contract_set(snapshot.sources, contracts, tomllib.loads(snapshot.policy.decode()))
    images = read_build(snapshot, root)
    public = [f"{item['name']}.{fn}" for item in contracts
              for fn in public_functions(snapshot.sources[item['source']])]
    publication = None
    if args.publication_frames is not None:
        publication = (args.publication_frames.resolve(), args.iroha_root.resolve() / "formal/lean")
    summary = verify(images, snapshot, access.graph(snapshot), public, root, publication=publication)
    snapshot.verify_current(ROOT)
    if images != read_build(snapshot, root):
        raise ValueError("C10 artifacts changed during replay")
    review(args.iroha_root.resolve())
    print(summary)


if __name__ == "__main__":
    main()
