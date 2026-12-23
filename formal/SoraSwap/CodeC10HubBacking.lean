/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubBook

/-!
Reconstruct, instead of assuming, initial hub custody and cumulative
fee reconciliation. Test only the three collateral indices but include
all matching legs at each index. Unrelated vault assets are surplus.
-/
namespace SoraSwap.CodeC10HubBacking
open CodeC10HubBook (Data config snapshot Access hub required)
open N3xExecution.Projection (Config Book reserves)
open N3xExecution (Invariant)
open N3xLedger (Hub)
open N3xIntent (Snapshot)
open AssetInstruction (Resolution)
open MultiSigner (Directory)
open Ledger (State Admit)
open AssetIntent (Ticket)

variable {n : Nat} {ρ : Resolution n} {l : State n} {d : Data} {c : Config n}
    {a : Access n} {auth : Admit n} {users : Directory} {t : Ticket} {s : Snapshot n}

def paid (b : Book) := b.mintFees + b.redeemFees - reserves b

def consistent (h : Hub n) (b : Book) (l : State n) :=
  N3x.Covered h.ticks.a b.basket.a ∧ N3x.Covered h.ticks.b b.basket.b ∧
  N3x.Covered h.ticks.c b.basket.c ∧ b.basket.total ≤ N3x.weight b.basket ∧
  N3x.weight b.basket ≤ N3x.cap ∧ h.ticks.hub ∣ b.basket.total ∧
  l.supply h.token = b.basket.total ∧ b.tolerance ≤ 10000 ∧
  reserves b ≤ b.mintFees + b.redeemFees ∧
  ∀ coin ∈ [h.a,h.b,h.c], required h b coin ≤ l.balance coin h.vault

instance (h : Hub n) (b : Book) (l : State n) : Decidable (consistent h b l) := by
  unfold consistent N3x.Covered
  infer_instance

structure Configured (ρ : Resolution n) (l : State n) (d : Data) (c : Config n) : Prop where
  owner : ρ.account d.names.owner = some c.owner
  vault : ρ.account d.names.vault = some c.hub.vault
  usdt : ρ.asset d.names.usdt = some c.hub.a
  usdc : ρ.asset d.names.usdc = some c.hub.b
  kusd : ρ.asset d.names.kusd = some c.hub.c
  token : ρ.asset d.names.token = some c.hub.token
  scales : ∀ coin ∈ [c.hub.a,c.hub.b,c.hub.c,c.hub.token], ρ.storage.scale coin ≤ 28
  precision : c.hub.ticks =
    CodeC10HubBook.ticks ρ.storage.scale c.hub.a c.hub.b c.hub.c c.hub.token
  surplus : ∀ coin, c.hub.surplus coin =
    l.balance coin c.hub.vault - required c.hub d.book coin
  targets : c.target.a = d.terms.usdt.toNat ∧ c.target.b = d.terms.usdc.toNat ∧
    c.target.c = d.terms.kusd.toNat
  fees : c.mintBps = d.terms.mint.toNat ∧ c.redeemBps = d.terms.redeem.toNat
  valid : 0 ≤ d.terms.usdt ∧ 0 ≤ d.terms.usdc ∧ 0 ≤ d.terms.kusd ∧
    d.terms.usdt + d.terms.usdc + d.terms.kusd = 10000 ∧
    0 ≤ d.terms.mint ∧ d.terms.mint < 10000 ∧ 0 ≤ d.terms.redeem ∧ d.terms.redeem < 10000

theorem configured (ok : config ρ l d = some c) : Configured ρ l d c := by
  simp only [config,bind,Option.bind_eq_some_iff] at ok
  obtain ⟨boss,owner,v,vault,x,usdt,y,usdc,z,kusd,tok,token,_,scales,found⟩ := ok
  simp [guard] at scales
  obtain ⟨o,h,tx,ty,tz,m,r,valid⟩ := N3xExecution.configured found
  refine ⟨o.symm ▸ owner,?_,?_,?_,?_,?_,?_,?_,?_,⟨tx,ty,tz⟩,⟨m,r⟩,valid⟩
  · rw [h]; exact vault
  · rw [h]; exact usdt
  · rw [h]; exact usdc
  · rw [h]; exact kusd
  · rw [h]; exact token
  · rw [h]; simpa [hub] using scales
  · rw [h]; rfl
  · rw [h]; intro coin; rfl

theorem invariant (cfg : Configured ρ l d c) (ok : consistent c.hub d.book l) :
    Invariant c d.book l (paid d.book) := by
  obtain ⟨x,y,z,back,cap,tick,supply,tol,fees,held⟩ := ok
  refine ⟨⟨⟨x,y,z,back,cap,tick⟩,supply,?_⟩,tol,Nat.sub_add_cancel fees⟩
  intro coin
  rw [cfg.surplus]
  apply Eq.symm
  apply Nat.sub_add_cancel
  by_cases live : coin ∈ [c.hub.a,c.hub.b,c.hub.c]
  · exact held coin live
  · simp at live
    simp [required,N3xLedger.totalAt,Ne.symm live.1,Ne.symm live.2.1,Ne.symm live.2.2]

structure Ready (ρ : Resolution n) (users : Directory) (t : Ticket) (a : Access n)
    (auth : Admit n) (l : State n) (d : Data) (s : Snapshot n) : Prop where
  settings : Configured ρ l d s.cfg
  current : s.state = d.book
  trader : ρ.account (users t.key).account = some s.ctx.actor
  initialized : s.ctx.initialized = true
  permission : s.ctx.assetOps = a.assetOps s.ctx.actor
  readable : s.ctx.readable = a.readable
  grant : s.ctx.auth = auth
  custody : Invariant s.cfg s.state l (paid s.state)

theorem ready (ok : snapshot ρ users t a auth l d = some s)
    (pass : consistent s.cfg.hub s.state l) : Ready ρ users t a auth l d s := by
  simp only [snapshot,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨cfg,h,who,trader,rfl⟩ := ok
  exact ⟨configured h,rfl,trader,rfl,rfl,rfl,rfl,invariant (configured h) pass⟩

end SoraSwap.CodeC10HubBacking
