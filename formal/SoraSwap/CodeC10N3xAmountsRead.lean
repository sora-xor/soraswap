/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetMagnitude
import SoraSwap.CodeC10N3xPublicLog

/-!
Recover the committed N3x journal from its public quantities. The cap
bounds net basket holdings. Unclaimed fees may build up across many
cycles, so we bound them separately by the collateral held by the vault.
Equality of structured logs needs just the displayed names.
-/
namespace SoraSwap.CodeC10N3xAmountsRead
open N3xExecution.Projection
open N3xExecution (Invariant)
open N3xLedger (Hub move send)
open CodeC10N3xJournal (Snapshot Attempt run applied applyCall update)
open CodeC10N3xCaller (Certified)
open CodeC10N3xPublicLog (Readable frame publication channels)
open CodeC10N3xDisclosure (packet History combine)
open CodeC10Policy (Loaded)
open CodeQuoteEval (Scales)
open CodePublicFrame (Reader Names render)
open Ledger (Asset Op State)
open LedgerScale (AtScale amount)
open AssetNumber (magnitude quantity)

set_option exponentiation.threshold 512

variable {n : Nat} {x : Loaded} {c : Config n} {sc : Nat → Option Nat}
  {s : Snapshot n} {xs : List (Attempt n)} {op : Op n} {names : Names n} {r : Reader n}
  {b : Book} {ctx : Context n} {input : Input n} {paid : Nat} {p : Plan n}
  {l m : State n}

/-- Match the tick of CodeQuoteEval. Missing scale means 28. Saturating
natural subtraction gives tick one for any larger scale as well. -/
def digits (sc : Nat → Option Nat) (asset : Asset) := min ((sc asset).getD 28) 28

theorem tick (sc : Nat → Option Nat) (asset : Asset) :
    LedgerScale.tick (digits sc) asset = CodeQuoteEval.tick ((sc asset).getD 28) := by
  unfold LedgerScale.tick digits CodeQuoteEval.tick
  congr 1
  omega

def collateral (h : Hub n) := [(h.a,h.ticks.a),(h.b,h.ticks.b),(h.c,h.ticks.c)]

/-- The hub supply already has the basket bound. Other collateral
supplies cannot increase in a hub journal. There is no bound on
cumulative fees paid or on the number of calls. -/
structure Capacity (c : Config n) (l : State n) : Prop where
  backed : Ledger.Backed l
  supply : ∀ coin t, (coin,t) ∈ collateral c.hub → coin ≠ c.hub.token →
    l.supply coin < 2^511 * t

theorem Capacity.ofSafe (precision : Scales c sc) (safe : LedgerScale.Safe (digits sc) l) :
    Capacity c l := by
  refine ⟨safe.backed,?_⟩
  intro coin t member _
  have bound := safe.capacity coin
  rw [LedgerScale.limit,tick] at bound
  simp only [collateral,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at member
  rcases member with (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
  · rwa [precision.a] at bound
  · rwa [precision.b] at bound
  · rwa [precision.third] at bound

private theorem noIssue (coin : Asset) (h : Hub n) (src dst : Fin n) (a b d : Nat) :
    Accounting.sumFor coin Ledger.issued (send h src dst a b d) = 0 := by
  unfold send move
  split <;> split <;> split <;> simp [Accounting.sumFor,Ledger.issued]

private theorem noMint (ready : prepare c ctx b input = some p)
    (coin : Asset) (different : coin ≠ c.hub.token) :
    Accounting.sumFor coin Ledger.issued p.ops = 0 := by
  cases input <;> rw [prepare] at ready <;> split at ready <;> try contradiction
  all_goals cases ready
  · simp only [depositPlan,N3xLedger.append,noIssue]
    simp [Accounting.sumFor,Ne.symm different]
  · simp only [burnPlan,N3xLedger.append,noIssue]
    simp [Accounting.sumFor,Ledger.issued]
  · exact noIssue ..
  · rfl

theorem Capacity.preserves (before : Capacity c l)
    (ran : execute c ctx b l input = some (p,m)) : Capacity c m := by
  obtain ⟨prep,posted⟩ := N3xExecution.executed.mp ran
  have backed := Ledger.batch_preserves ctx.auth p.ops before.backed
  rw [Ledger.commit,posted] at backed
  refine ⟨backed,?_⟩
  intro coin t mem diff
  have supply := (Accounting.exact_batch coin ctx.actor posted).2
  rw [noMint prep coin diff] at supply
  exact Nat.lt_of_le_of_lt (by omega) (before.supply coin t mem diff)

def Fits (sc : Nat → Option Nat) (op : Op n) :=
  AtScale (digits sc op.asset) (amount op.action)

private theorem underCap {q t : Nat} (pos : 0 < t) (bound : q ≤ N3x.cap) :
    q < 2^511 * t :=
  Nat.lt_of_le_of_lt bound (Nat.lt_of_lt_of_le (by decide : N3x.cap < 2^511)
    (Nat.le_mul_of_pos_right _ pos))

private theorem scaled {coin : Asset} {t q : Nat}
    (kind : CodeQuoteEval.tick ((sc coin).getD 28) = t) (aligned : t ∣ q)
    (small : q < 2^511 * t) : AtScale (digits sc coin) q := by
  apply LedgerScale.atScale (sc := digits sc) (a := coin) (Nat.min_le_right ..)
  · rwa [tick,kind]
  · rwa [LedgerScale.limit,tick,kind]

private theorem moveFits {coin : Asset} {src dst : Fin n} {q : Nat}
    (good : AtScale (digits sc coin) q) (mem : op ∈ move coin src dst q) : Fits sc op := by
  unfold move at mem
  split at mem
  · rw [List.mem_singleton] at mem
    rw [mem]
    exact good
  · contradiction

private theorem sendFits {src dst : Fin n} {a b d : Nat} {h : Hub n}
    (one : AtScale (digits sc h.a) a) (two : AtScale (digits sc h.b) b)
    (three : AtScale (digits sc h.c) d) (mem : op ∈ send h src dst a b d) : Fits sc op := by
  rcases List.mem_append.mp mem with earlier | third
  · exact (List.mem_append.mp earlier).elim (moveFits one) (moveFits two)
  · exact moveFits three third


private theorem payoutFits {coin : Asset} {leg : N3x.Leg} {q supply t rate : Nat}
    (kind : CodeQuoteEval.tick ((sc coin).getD 28) = t) (pos : 0 < t)
    (backing : leg.basket ≤ N3x.cap) (live : 0 < supply) (burn : q ≤ supply) :
    AtScale (digits sc coin) (N3xLedger.payout leg q supply rate t) := by
  have limit : N3x.gross leg q supply t ≤ leg.basket :=
    Pricing.proportional_bound leg.basket burn live pos
  have precise : t ∣ N3x.gross leg q supply t :=
    (Pricing.floor_spec _ _ _ live pos).2.2
  apply scaled kind
  · exact Nat.dvd_sub precise (Nat.dvd_mul_left _ _)
  · apply underCap pos
    unfold N3xLedger.payout N3x.contribution
    omega

/-- Each fee is covered by the actual vault balance for that collateral,
including when several legs have the same asset identifier. -/
private theorem feeFits {coin : Asset} {t : Nat} {leg : N3x.Leg}
    (prior : Invariant c b l paid) (capacity : Capacity c l)
    (kind : CodeQuoteEval.tick ((sc coin).getD 28) = t) (pos : 0 < t)
    (used : (coin,t) ∈ collateral c.hub) (covered : N3x.Covered t leg)
    (included : leg.custody ≤ l.balance coin c.hub.vault) :
    AtScale (digits sc coin) leg.fees := by
  have supported := LedgerScale.balance_bound capacity.backed coin c.hub.vault
  have bound : l.supply coin < 2^511 * t := by
    by_cases hub : coin = c.hub.token
    · rw [hub,prior.custody.supply]
      exact underCap pos (Nat.le_trans prior.custody.valid.backed prior.custody.valid.bounded)
    exact capacity.supply coin t used hub
  apply scaled kind covered.2.2
  have eq := covered.1
  omega

/-- Deposits and redemptions use the quoted cap and tick checks alone.
The additional ledger assumption is needed only for claims on reserves. -/
theorem prepared (precision : Scales c sc) (prior : Invariant c b l paid)
    (funds : ∀ dst, input = .claimFees dst → Capacity c l)
    (ready : prepare c ctx b input = some p) (mem : op ∈ p.ops) : Fits sc op := by
  have valid := prior.custody.valid
  obtain ⟨ta,tb,tc,th⟩ := c.hub.ticks.positive
  cases input <;> rw [prepare] at ready <;> split at ready <;> try contradiction
  all_goals cases ready
  · rename_i a u d checked
    obtain ⟨_,_,da,db,dc,ca,cb,cc,net,_⟩ := N3xExecution.mint_quote.mp checked.2.2.1
    rcases List.mem_append.mp mem with sent | mint
    · exact sendFits (scaled precision.a da (underCap ta ca))
        (scaled precision.b db (underCap tb cb)) (scaled precision.third dc (underCap tc cc)) sent
    rw [List.mem_singleton] at mint
    rw [mint]
    have ticked := Pricing.floor_spec (N3x.netIn c.hub.ticks a u d c.mintBps) 1
      c.hub.ticks.hub (by decide) th
    exact scaled precision.token ticked.2.2 (underCap th (by simp only [amount,minted]; omega))
  · rename_i q checked
    obtain ⟨_,_,live,_,le,dq⟩ := N3xExecution.burn_quote.mp checked.2.2.1
    rcases List.mem_append.mp mem with burn | sent
    · rw [List.mem_singleton] at burn
      rw [burn]
      exact scaled precision.token dq (underCap th (Nat.le_trans le
        (Nat.le_trans valid.backed valid.bounded)))
    have bounded := valid.bounded
    unfold N3x.weight at bounded
    exact sendFits
      (payoutFits (leg := b.basket.a) precision.a ta (by omega) live le)
      (payoutFits (leg := b.basket.b) precision.b tb (by omega) live le)
      (payoutFits (leg := b.basket.c) precision.third tc (by omega) live le) sent
  · have cap := funds _ rfl
    exact sendFits
      (feeFits prior cap precision.a ta (by simp [collateral]) valid.a
        (by rw [prior.custody.balance]; simp only [N3xLedger.totalAt,ite_true]; omega))
      (feeFits prior cap precision.b tb (by simp [collateral]) valid.b
        (by rw [prior.custody.balance]; simp only [N3xLedger.totalAt,ite_true]; omega))
      (feeFits prior cap precision.third tc (by simp [collateral]) valid.c
        (by rw [prior.custody.balance]; simp only [N3xLedger.totalAt,ite_true]; omega)) mem
  · contradiction

theorem journal (ok : Certified x) (precision : Scales c sc)
    (prior : Invariant c s.book s.ledger s.paid) (capacity : Capacity c s.ledger) :
    let out := run x.file c sc s xs
    Capacity c out.final.ledger ∧ ∀ op ∈ out.ops, Fits sc op := by
  induction xs generalizing s with
  | nil => exact ⟨capacity,by simp [run]⟩
  | cons a rest ih =>
    rw [run]
    cases h : applyCall x.file c sc s a with
    | none => exact ih prior capacity
    | some pair =>
      obtain ⟨p,m⟩ := pair
      have ran := applied ok precision h
      have ready := (N3xExecution.executed.mp ran).1
      obtain ⟨final,tail⟩ := ih (s := update s a p m)
        (N3xExecution.advances prior ran) (capacity.preserves ran)
      exact ⟨final,fun _ mem => (List.mem_append.mp mem).elim
        (prepared precision prior (fun _ _ => capacity) ready) (tail _)⟩

theorem amounts (ok : Certified x) (precision : Scales c sc)
    (prior : Invariant c s.book s.ledger s.paid) (capacity : Capacity c s.ledger)
    (mem : op ∈ (run x.file c sc s xs).ops) :
    quantity (magnitude (amount op.action)) = some (amount op.action) :=
  AssetMagnitude.atScale ((journal (xs := xs) ok precision prior capacity).2 op mem)


/-- A name resolution condition only for the identifiers on the wire. -/
def NamesMatch (r : Reader n) (names : Names n) (op : Op n) :=
  r.asset (names.asset op.asset) = some op.asset ∧
    match op.action with
    | .transfer src dst _ =>
      r.account (names.account src) = some src ∧ r.account (names.account dst) = some dst
    | .mint user _ | .burn user _ => r.account (names.account user) = some user
    | .registerOnce => True

theorem readable (labels : NamesMatch r names op) (fits : Fits sc op) :
    Readable r names op := by
  have parsed := AssetMagnitude.atScale fits
  obtain ⟨asset,action⟩ := op
  cases action with
  | registerOnce => exact ⟨labels.1,trivial⟩
  | transfer => exact ⟨labels.1,labels.2.1,labels.2.2,_,parsed⟩
  | mint | burn => exact ⟨labels.1,labels.2,_,parsed⟩

theorem restore (ok : Certified x) (precision : Scales c sc)
    (prior : Invariant c s.book s.ledger s.paid) (capacity : Capacity c s.ledger)
    (mem : op ∈ (run x.file c sc s xs).ops)
    (labels : NamesMatch r names op) (scope : String) :
    CodePublicFrame.recover r (publication (packet names scope op)) = some op ∧
    CodePublicFrame.recover r (frame (packet names scope op)) = some op := by
  have fit := (journal (xs := xs) ok precision prior capacity).2 op mem
  have principal := (CodeC10N3xPublicLog.replay (xs := xs) (s := s) ok precision).2 op mem
  rw [(channels names scope op).1,and_self]
  exact CodeC10N3xPublicLog.restore (readable labels fit) principal

theorem decode (ok : Certified x) (precision : Scales c sc)
    (prior : Invariant c s.book s.ledger s.paid) (capacity : Capacity c s.ledger)
    (labels : ∀ op ∈ (run x.file c sc s xs).ops, NamesMatch r names op) (scope : String) :
    let ops := (run x.file c sc s xs).ops
    CodePublicLog.decode r ((ops.map (packet names scope)).map frame) = some ops := by
  have fits := (journal (xs := xs) ok precision prior capacity).2
  exact CodeC10N3xPublicLog.decode (fun o mem => readable (labels o mem) (fits o mem))
    (CodeC10N3xPublicLog.replay ok precision).2

theorem reconstruct (ok : Certified x) (precision : Scales c sc)
    (prior : Invariant c s.book s.ledger s.paid) (capacity : Capacity c s.ledger)
    (labels : ∀ op ∈ (run x.file c sc s xs).ops, NamesMatch r names op) (scope : String) :
    let out := run x.file c sc s xs
    ∃ records qs, History x (out.ops.map (packet names scope)) records ∧
      records.mapM combine = some qs ∧ qs.map publication = qs.map frame ∧
      CodePublicLog.decode r (qs.map frame) = some out.ops ∧
      CodePublicLog.reconstruct r s.ledger (qs.map publication) = some out.final.ledger := by
  have fits := (journal (xs := xs) ok precision prior capacity).2
  exact CodeC10N3xPublicLog.reconstruct ok precision
    (fun o mem => readable (labels o mem) (fits o mem)) scope

private theorem resolved {α : Type} {f : α → String} {read : String → Option α}
    {a b : α} (ha : read (f a) = some a) (hb : read (f b) = some b) (eq : f a = f b) :
    a = b :=
  Option.some.inj (ha.symm.trans ((congrArg read eq).trans hb))

variable {other : Op n} {scope : String}

theorem distinct (left : NamesMatch r names op) (right : NamesMatch r names other)
    (same : packet names scope op = packet names scope other) : op = other := by
  have eq := congrArg frame same
  rw [(channels _ _ _).2,(channels _ _ _).2] at eq
  obtain ⟨a,first⟩ := op
  obtain ⟨d,second⟩ := other
  cases first <;> cases second <;>
    simp [render,AssetTrace.kind,CodeC10N3xBatch.extra] at eq <;> try contradiction
  all_goals dsimp only [NamesMatch] at left right
  · have coin := resolved left.1 right.1 eq
    rw [coin]
  · obtain ⟨src,dst,coin,qty⟩ := eq
    rw [resolved left.1 right.1 coin,resolved left.2.1 right.2.1 src,
      resolved left.2.2 right.2.2 dst,AssetMagnitude.injective qty]
  all_goals
    obtain ⟨user,coin,qty⟩ := eq
    rw [resolved left.1 right.1 coin,resolved left.2 right.2 user,
      AssetMagnitude.injective qty]

/-- Equality needs no numeric range assumptions. Printed decimal
strings remain injective even when a reader would reject the magnitude. -/
theorem exact {a b : List (Op n)}
    (left : ∀ op ∈ a, NamesMatch r names op)
    (right : ∀ op ∈ b, NamesMatch r names op) (scope : String) :
    a.map (packet names scope) = b.map (packet names scope) ↔ a = b := by
  refine ⟨?_,congrArg _⟩
  induction a generalizing b with
  | nil => simp
  | cons o rest ih =>
    cases b with
    | nil => simp
    | cons u tail =>
      intro eq
      obtain ⟨head,more⟩ := List.cons.inj eq
      rw [distinct (left _ List.mem_cons_self) (right _ List.mem_cons_self) head,
        ih (fun _ h => left _ (List.mem_cons_of_mem _ h))
          (fun _ h => right _ (List.mem_cons_of_mem _ h)) more]

end SoraSwap.CodeC10N3xAmountsRead
