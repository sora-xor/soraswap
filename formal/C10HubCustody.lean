/- SPDX-License-Identifier: Apache-2.0 -/
import C10NativeScope
import C10HubCaller

/-!
Bind the last attached n3x receipt to the closing native ledger.
Count a shared collateral definition once, aggregating all its legs.
The resulting bound is in nominal common units. No separation of
the hub token from the collateral definitions is assumed.
-/
namespace HubNativeCustody
open SoraSwap
open NativeC10WriterHistory (Linked paired)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeC10ReceiptOutput (Plan Released)
open NativeC10ChildReceipt (Pair)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step ledger)
open PostedHistory (Batch batch)
open CodeC10Privacy (Packet)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open NativeScope (Scope agrees Exact)
open CodeC10Exposure (Run ops)
open CodeC10HostFrame (Word)
open CodeC10HubQuote (Quote Posted closing)
open CodeC10HubTransition (Evidence)
open CodeC10HubReceipt (Attached)
open CodeC10HubBacking (paid)
open N3xExecution.Projection (reserves)
open N3xLedger (Hub totalAt)
open Ledger (Asset)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {s pre z : Ledger.State n} {x : Quote n} {row : Row} {ev : Evidence} {b : Batch n}
  {l : Iroha.Ledger}

structure Receipt (chain : UInt16) (row : Row) (ev : Evidence) (b : Batch n)
    (pre z : Ledger.State n) (x : Quote n) : Prop where
  attached : ∃ (r : Run n Word) (pair : Pair) (plan : Plan n),
    ∃ profile fuel call approval tr source left right access q,
      row = ⟨n,⟨profile,chain⟩,pair,r,plan,fuel,some ev,row.bytes⟩ ∧
      pre = r.s ∧ z = ledger r.s r.xs ∧ b = batch call ∧
      PostedHistory.lookup r.d b = some approval ∧ ops r = b.ops ∧
      Released profile chain pair r tr plan approval.ticket row.bytes ∧
      Attached ⟨profile,chain⟩ source pair.1 r left right ev access plan.forms
        approval.ticket call.inv.auth row.bytes q x ∧
      x.plan.result = some q ∧ 0 < q
  operations : x.plan.ops = b.ops
  posted : Posted x pre z (closing x)
  surplus : ∀ coin, let h := x.venue.cfg.hub
    h.surplus coin = pre.balance coin h.vault - CodeC10HubBook.required h x.previous.book coin

private theorem empty
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s w v steps ts bs ps rows)
    (noneLeft : rows = []) : steps = [] ∧ bs = [] := by
  cases history
  · exact ⟨rfl,rfl⟩
  · contradiction

theorem last
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s w v steps ts bs ps rows)
    (hit : rows.getLast? = some row) (marked : row.hub = some ev) :
    ∃ b pre x, bs.getLast? = some b ∧ Receipt chain row ev b pre (ledger s steps) x := by
  induction history with
  | nil => contradiction
  | @cons ctx hist states i limit d w v z run xs tr caps names lit cs rs log call a req
      tail rest bs packets rows profile pair plan hub raw fuel record net released bound more ih =>
    by_cases done : rows = []
    · subst rows
      obtain ⟨rfl,rfl⟩ := empty more rfl
      cases Option.some.inj hit
      change hub = some ev at marked
      subst hub
      obtain ⟨source,left,right,access,q,x,attached⟩ := bound ev rfl
      have posted := record.receipt.browser
      have quoted := attached.entry.state.quote
      rw [List.append_nil]
      refine ⟨batch call,run.s,x,rfl,?_,quoted.operations.trans posted.operations,attached.posted,
        quoted.configured.settings.surplus⟩
      exact ⟨run,pair,plan,profile,fuel,call,a,tr,source,left,right,access,q,rfl,rfl,rfl,rfl,
        posted.approved,posted.operations,released,attached,quoted.amount,quoted.positive⟩
    · have rem : bs ≠ [] := by
        intro empty
        exact done (List.length_eq_zero_iff.mp ((paired more).2.1.trans (by rw [empty]; rfl)))
      rw [List.getLast?_cons_of_ne_nil done] at hit
      rw [List.getLast?_cons_of_ne_nil rem,SharedSeries.ledger_append]
      exact ih hit

/-- If the invocation is in the compiled catalog and the site check passes,
the ordered service occurrences pair with this very batch. -/
theorem Receipt.sites (h : Receipt chain row ev b pre z x)
    (mem : row.call.1.image ∈ compiled) (pass : HubCaller.confirm row.call.1 x = true) :
    ∃ cs, row.call.1.calls = some cs ∧
      HubCaller.actual row.call.1 cs = HubCaller.expected x ∧
      (HubCaller.actual row.call.1 cs).zip b.ops = HubCaller.sites x := by
  obtain ⟨r,pair,plan,profile,fuel,call,a,tr,source,left,right,access,q,eq,_,_,_,_,actions,
    _,attached,_⟩ := h.attached
  rw [eq] at mem pass ⊢
  obtain ⟨cs,path⟩ := HubCaller.matched mem attached pass
  exact ⟨cs,path.trace,path.schedule,actions ▸ path.paired⟩

def scope (x : Quote n) : Scope n :=
  let h := x.venue.cfg.hub
  ⟨[h.token,h.a,h.b,h.c],[(h.a,h.vault),(h.b,h.vault),(h.c,h.vault)]⟩

/-- Enumerate each participating asset definition once. -/
def coins (h : Hub n) : List Asset :=
  if h.a = h.b then if h.b = h.c then [h.a] else [h.a,h.c]
  else if h.a = h.c ∨ h.b = h.c then [h.a,h.b] else [h.a,h.b,h.c]

theorem distinct (m : Layout n) (h : Hub n) :
    ((coins h).map fun a => m.key a h.vault).Nodup := by
  unfold coins
  split
  · rename_i e
    split <;> simp_all
  · split <;> simp_all

private theorem sumAt (h : Hub n) (u f : Asset → Nat) (a b c : Nat)
    (each : ∀ coin ∈ [h.a,h.b,h.c], f coin = u coin + totalAt h coin a b c) :
    ((coins h).map f).sum = ((coins h).map u).sum + (a + b + c) := by
  have x := each h.a (by simp)
  have y := each h.b (by simp)
  have z := each h.c (by simp)
  by_cases ab : h.a = h.b
  · by_cases bc : h.b = h.c
    · simp [coins,ab,bc,totalAt] at z ⊢
      exact z
    · simp [coins,ab,bc,Ne.symm bc,totalAt] at y z ⊢
      omega
  · by_cases ac : h.a = h.c
    · have bc : h.b ≠ h.c := by rw [← ac]; exact Ne.symm ab
      simp [coins,ac,bc,Ne.symm bc,totalAt] at y z ⊢
      omega
    · by_cases bc : h.b = h.c
      · simp [coins,ac,bc,Ne.symm ac,totalAt] at x z ⊢
        omega
      · simp [coins,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc,totalAt] at x y z ⊢
        omega

structure Coverage (m : Layout n) (x : Quote n) (pre z : Ledger.State n)
    (l : Iroha.Ledger) : Prop where
  exact : Exact m (scope x) z l
  supply : ∀ coin ∈ (scope x).supplies,
    l.supply (m.id coin) + Accounting.sumFor coin Ledger.destroyed x.plan.ops =
    pre.supply coin + Accounting.sumFor coin Ledger.issued x.plan.ops
  tokens : let b := x.plan.book.basket
    l.supply (m.id x.venue.cfg.hub.token) = b.total ∧ b.total ≤ N3x.weight b
  fees : paid x.venue.state + N3xExecution.collected x.input x.plan + reserves x.plan.book =
    x.plan.book.mintFees + x.plan.book.redeemFees
  vault : let h := x.venue.cfg.hub
    let b := x.plan.book.basket
    ∀ coin ∈ [h.a,h.b,h.c], l.amount (m.key coin h.vault) =
      h.surplus coin + totalAt h coin b.a.basket b.b.basket b.c.basket +
        totalAt h coin b.a.fees b.b.fees b.c.fees
  aggregate : let h := x.venue.cfg.hub
    let held := ((coins h).map fun coin => l.amount (m.key coin h.vault)).sum
    let extra := ((coins h).map h.surplus).sum
    held = extra + N3x.weight x.plan.book.basket + reserves x.plan.book ∧
    extra + l.supply (m.id h.token) + reserves x.plan.book ≤ held

theorem covered (posted : Posted x pre z (closing x)) (native : Exact m (scope x) z l) :
    Coverage m x pre z l := by
  let h := x.venue.cfg.hub
  let t := x.plan.book.basket
  have bound := posted.maintained.custody
  have a : t.a.custody = t.a.basket + t.a.fees := bound.valid.a.1
  have b : t.b.custody = t.b.basket + t.b.fees := bound.valid.b.1
  have c : t.c.custody = t.c.basket + t.c.fees := bound.valid.c.1
  have token : l.supply (m.id h.token) = t.total :=
    (native.supply h.token (by simp [scope,h])).trans bound.supply
  have held (coin : Asset) (mem : coin ∈ [h.a,h.b,h.c]) :
      l.amount (m.key coin h.vault) = h.surplus coin +
        totalAt h coin t.a.custody t.b.custody t.c.custody := by
    apply Eq.trans (native.balance coin h.vault ?_) (bound.balance coin)
    simpa [scope,h] using mem
  refine ⟨native,?_,⟨token,bound.valid.backed⟩,posted.maintained.fees,?_,?_⟩
  · intro coin mem
    rw [native.supply coin mem]
    exact (Accounting.exact_batch coin h.vault
      (N3xExecution.executed.mp posted.settled.executed).2).2
  · dsimp only
    intro coin mem
    change l.amount (m.key coin h.vault) = h.surplus coin +
      totalAt h coin t.a.basket t.b.basket t.c.basket + totalAt h coin t.a.fees t.b.fees t.c.fees
    rw [held coin mem,a,b,c]
    unfold totalAt
    split <;> split <;> split <;> omega
  · have sum := sumAt h h.surplus (fun coin => l.amount (m.key coin h.vault))
      t.a.custody t.b.custody t.c.custody held
    have enough : t.total ≤ N3x.weight t := bound.valid.backed
    dsimp only
    rw [sum,token]
    change _ = ((coins h).map h.surplus).sum + N3x.weight t +
      (t.a.fees + t.b.fees + t.c.fees) ∧
      ((coins h).map h.surplus).sum + t.total + (t.a.fees + t.b.fees + t.c.fees) ≤ _
    unfold N3x.weight at enough ⊢
    constructor <;> omega

/-- The check on the tagged journal is necessary and sufficient for
the exact native endpoints and basket backing of this posted quote. -/
theorem endpoints
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s w v steps ts bs ps rows)
    (final : bs.getLast? = some b) (receipt : Receipt chain row ev b pre (ledger s steps) x) :
    agrees m (scope x) ts = true ↔ Coverage m x pre (ledger s steps) v.numeric.ledger := by
  have span := (paired history).1
  have done := NativeC10Conservation.closing span (by intro h; rw [h] at final; contradiction)
  have iff := NativeScope.endpoints (g := scope x) done (NativeC10Conservation.extra span)
  exact ⟨fun ok => covered receipt.posted (iff.mp ok),fun h => iff.mpr h.exact⟩

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s w v steps ts bs ps rows)
    (hit : rows.getLast? = some row) (marked : row.hub = some ev) :
    ∃ b pre x, bs.getLast? = some b ∧ Receipt chain row ev b pre (ledger s steps) x ∧
      (agrees m (scope x) ts = true ↔ Coverage m x pre (ledger s steps) v.numeric.ledger) := by
  obtain ⟨b,pre,x,final,receipt⟩ := last history hit marked
  exact ⟨b,pre,x,final,receipt,endpoints history final receipt⟩

open Lean in
run_elab do
  for name in #[`HubNativeCustody.last, `HubNativeCustody.Receipt.sites,
      `HubNativeCustody.distinct, `HubNativeCustody.covered,
      `HubNativeCustody.endpoints, `HubNativeCustody.secured] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end HubNativeCustody
