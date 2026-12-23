/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xLedger

/-!
The N3X hub after decoding quantities into nonnegative units of 10⁻²⁸.
Assume faithful, stable scale lookups, exact representable arithmetic and
authenticated context. Each operation is atomic, including the reserve
reset that precedes the transfers in claim_fees. Custody in each Leg is
ghost state, not an additional on-chain balance.
-/
namespace SoraSwap.N3xExecution
open N3x N3xLedger

variable {n : Nat}

namespace Projection

structure Config (n : Nat) where
  hub : Hub n
  owner : Fin n
  target : Target
  mintBps : Nat
  redeemBps : Nat
  mintBound : mintBps < 10000
  redeemBound : redeemBps < 10000

def configure (h : Hub n) (actor : Fin n) (a b c m r : Int) : Option (Config n) :=
  if valid : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 10000 ∧
      0 ≤ m ∧ m < 10000 ∧ 0 ≤ r ∧ r < 10000 then
    some ⟨h,actor,⟨a.toNat,b.toNat,c.toNat,by omega⟩,m.toNat,r.toNat,by omega,by omega⟩
  else none

structure Context (n : Nat) where
  actor : Fin n
  initialized : Bool
  assetOps : Bool
  readable : Ledger.Asset → Bool
  auth : Ledger.Admit n

structure Book where
  basket : N3x.State
  mintFees : Nat
  redeemFees : Nat
  tolerance : Nat

def emptyBook : Book := ⟨initial,0,0,0⟩

inductive Input (n : Nat) where
  | deposit (a b c : Nat)
  | burn (q : Nat)
  | claimFees (recipient : Fin n)
  | tolerance (bps : Int)

structure Plan (n : Nat) where
  book : Book
  ops : List (Ledger.Op n)
  result : Option Nat

def scales (h : Hub n) (ctx : Context n) :=
  ctx.readable h.a && ctx.readable h.b && ctx.readable h.c && ctx.readable h.token

def minted (c : Config n) (x y z : Nat) :=
  Pricing.down (netIn c.hub.ticks x y z c.mintBps) 1 c.hub.ticks.hub

def onTarget (c : Config n) (s : Book) (x y z : Nat) :=
  let after := mint c.hub.ticks s.basket x y z c.mintBps
  if distance after c.target ≤ s.tolerance * weight after then true
  else if weight s.basket = 0 then false
  else decide (distance after c.target * weight s.basket ≤ distance s.basket c.target * weight after)

def quoteMint (c : Config n) (ctx : Context n) (s : Book) (x y z : Nat) : Option Nat :=
  let u := c.hub.ticks
  if ctx.initialized ∧ scales c.hub ctx ∧ u.a ∣ x ∧ u.b ∣ y ∧ u.c ∣ z ∧
      x ≤ cap ∧ y ≤ cap ∧ z ≤ cap ∧ weight s.basket + netIn u x y z c.mintBps ≤ cap ∧
      onTarget c s x y z then some (minted c x y z)
  else none

def amounts (c : Config n) (s : Book) (q : Nat) : Nat × Nat × Nat :=
  let b := s.basket
  let u := c.hub.ticks
  (payout b.a q b.total c.redeemBps u.a, payout b.b q b.total c.redeemBps u.b,
    payout b.c q b.total c.redeemBps u.c)

def sum (p : Nat × Nat × Nat) := p.1 + p.2.1 + p.2.2

def quoteAssets (c : Config n) (ctx : Context n) (s : Book) (q : Nat) :=
  if ctx.initialized ∧ scales c.hub ctx ∧ 0 < s.basket.total ∧ 0 < q ∧
      q ≤ s.basket.total ∧ c.hub.ticks.hub ∣ q then some (amounts c s q)
  else none

def quoteRedeem (c : Config n) (ctx : Context n) (s : Book) (q : Nat) :=
  (quoteAssets c ctx s q).map sum

def reserves (s : Book) := s.basket.a.fees + s.basket.b.fees + s.basket.c.fees

def depositPlan (c : Config n) (s : Book) (a : Fin n) (x y z : Nat) : Plan n :=
  let h := c.hub
  let u := h.ticks
  let charges := fee x c.mintBps u.a + fee y c.mintBps u.b + fee z c.mintBps u.c
  ⟨{s with basket := mint u s.basket x y z c.mintBps, mintFees := s.mintFees + charges},
    send h a h.vault x y z ++ [⟨h.token,.mint a (minted c x y z)⟩], some (minted c x y z)⟩

def burnPlan (c : Config n) (s : Book) (a : Fin n) (q : Nat) : Plan n :=
  let h := c.hub
  let u := h.ticks
  let p := amounts c s q
  let charge := fun l t => fee (gross l q s.basket.total t) c.redeemBps t
  let charges := charge s.basket.a u.a + charge s.basket.b u.b + charge s.basket.c u.c
  ⟨{s with basket := redeem u s.basket q c.redeemBps, redeemFees := s.redeemFees + charges},
    [⟨h.token,.burn a q⟩] ++ send h h.vault a p.1 p.2.1 p.2.2, some (sum p)⟩

def claimPlan (h : Hub n) (s : Book) (toAccount : Fin n) : Plan n :=
  ⟨{s with basket := claim s.basket},
    send h h.vault toAccount s.basket.a.fees s.basket.b.fees s.basket.c.fees, some (reserves s)⟩

def prepare (c : Config n) (ctx : Context n) (s : Book) : Input n → Option (Plan n)
  | .deposit x y z =>
    if ctx.assetOps ∧ ctx.actor ≠ c.hub.vault ∧
        quoteMint c ctx s x y z = some (minted c x y z) ∧ 0 < minted c x y z
    then some (depositPlan c s ctx.actor x y z) else none
  | .burn q =>
    if ctx.assetOps ∧ ctx.actor ≠ c.hub.vault ∧
        quoteRedeem c ctx s q = some (sum (amounts c s q)) ∧ 0 < sum (amounts c s q)
    then some (burnPlan c s ctx.actor q) else none
  | .claimFees recipient =>
    if ctx.assetOps ∧ ctx.initialized ∧ ctx.actor = c.owner ∧ recipient ≠ c.hub.vault ∧ 0 < reserves s
    then some (claimPlan c.hub s recipient) else none
  | .tolerance bps =>
    if ctx.assetOps ∧ ctx.initialized ∧ ctx.actor = c.owner ∧ 0 ≤ bps ∧ bps ≤ 10000
    then some ⟨{s with tolerance := bps.toNat},[],none⟩ else none

def execute (c : Config n) (ctx : Context n) (s : Book) (l : Ledger.State n) (k : Input n) :
    Option (Plan n × Ledger.State n) := do
  let p ← prepare c ctx s k
  let m ← Ledger.run ctx.auth l p.ops
  return (p,m)

def commit (c : Config n) (ctx : Context n) (s : Book) (l : Ledger.State n) (k : Input n) :=
  (execute c ctx s l k).getD (⟨s,[],none⟩,l)

end Projection
open Projection

variable {c : Config n} {ctx : Context n} {s : Book} {l m : Ledger.State n}
  {k : Input n} {p : Plan n} {x y z q : Nat}

theorem configured {h : Hub n} {a : Fin n} {u v w f g : Int}
    (ok : configure h a u v w f g = some c) :
    c.owner = a ∧ c.hub = h ∧ c.target.a = u.toNat ∧ c.target.b = v.toNat ∧
      c.target.c = w.toNat ∧ c.mintBps = f.toNat ∧ c.redeemBps = g.toNat ∧
      0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 10000 ∧ 0 ≤ f ∧ f < 10000 ∧ 0 ≤ g ∧ g < 10000 := by
  unfold configure at ok
  split at ok
  · next h => cases ok; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,h⟩
  · contradiction

theorem target_iff :
    onTarget c s x y z = true ↔
    Within (mint c.hub.ticks s.basket x y z c.mintBps) c.target s.tolerance 1 ∨
      (0 < weight s.basket ∧ ∀ a d, 0 < d → Within s.basket c.target a d →
        Within (mint c.hub.ticks s.basket x y z c.mintBps) c.target a d) := by
  rw [← extracted_test]
  unfold onTarget
  dsimp only
  change _ ↔ (if distance (mint c.hub.ticks s.basket x y z c.mintBps) c.target ≤
    s.tolerance * weight (mint c.hub.ticks s.basket x y z c.mintBps) then True else
    if weight s.basket = 0 then False else
    distance (mint c.hub.ticks s.basket x y z c.mintBps) c.target * weight s.basket ≤
      distance s.basket c.target * weight (mint c.hub.ticks s.basket x y z c.mintBps))
  split <;> simp

theorem down_pos {amount divisor tick : Nat} (hd : 0 < divisor) (ht : 0 < tick) :
    0 < Pricing.down amount divisor tick ↔ tick * divisor ≤ amount := by
  obtain ⟨lo,hi,aligned⟩ := Pricing.floor_spec amount divisor tick hd ht
  constructor
  · intro pos
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd pos aligned)) lo
  · intro ge
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, Nat.zero_add] at hi
    exact Nat.not_lt.mpr ge hi

theorem mint_pos : 0 < minted c x y z ↔
    c.hub.ticks.hub ≤ netIn c.hub.ticks x y z c.mintBps := by
  rw [minted,down_pos (by decide) c.hub.ticks.positive.2.2.2,Nat.mul_one]

/-- A valid fee cannot consume a positive gross amount. -/
theorem net_pos {amount rate tick : Nat} (ht : 0 < tick) (bps : rate < 10000) :
    0 < contribution amount rate tick ↔ 0 < amount := by
  unfold contribution fee
  constructor
  · omega
  · intro pos
    have lo := (Pricing.floor_spec (amount * rate) 10000 tick (by decide) ht).1
    have lt := Nat.mul_lt_mul_of_pos_left bps pos
    omega

theorem pays {leg : Leg} {tick rate supply : Nat} (ht : 0 < tick) (hs : 0 < supply)
    (bps : rate < 10000) :
    0 < payout leg q supply rate tick ↔ tick * supply ≤ leg.basket * q := by
  rw [payout, net_pos ht bps, gross, down_pos hs ht]

/-- An exact threshold in whole ticks. A quote may be zero even when
    the caller can fund a positive burn. -/
theorem redemption_pos (hs : 0 < s.basket.total) :
    0 < sum (amounts c s q) ↔
      c.hub.ticks.a * s.basket.total ≤ s.basket.a.basket * q ∨
      c.hub.ticks.b * s.basket.total ≤ s.basket.b.basket * q ∨
      c.hub.ticks.c * s.basket.total ≤ s.basket.c.basket * q := by
  obtain ⟨ta,tb,tc,_⟩ := c.hub.ticks.positive
  rw [← pays ta hs c.redeemBound, ← pays tb hs c.redeemBound, ← pays tc hs c.redeemBound]
  simp only [sum,amounts]
  omega

theorem full_pos (h : Valid c.hub.ticks s.basket) (hs : 0 < s.basket.total) :
    0 < sum (amounts c s s.basket.total) := by
  rw [redemption_pos hs]
  have backed := h.backed
  unfold weight at backed
  have one : 0 < s.basket.a.basket ∨ 0 < s.basket.b.basket ∨ 0 < s.basket.c.basket := by omega
  rcases one with ha | hb | hc
  · exact .inl (Nat.mul_le_mul_right _ (Nat.le_of_dvd ha h.a.2.1))
  · exact .inr (.inl (Nat.mul_le_mul_right _ (Nat.le_of_dvd hb h.b.2.1)))
  · exact .inr (.inr (Nat.mul_le_mul_right _ (Nat.le_of_dvd hc h.c.2.1)))

theorem executed : execute c ctx s l k = some (p,m) ↔
    prepare c ctx s k = some p ∧ Ledger.run ctx.auth l p.ops = some m := by
  unfold execute
  simp [Option.bind_eq_some_iff]

theorem mint_quote : quoteMint c ctx s x y z = some (minted c x y z) ↔
    ctx.initialized ∧ scales c.hub ctx ∧ c.hub.ticks.a ∣ x ∧ c.hub.ticks.b ∣ y ∧
      c.hub.ticks.c ∣ z ∧ x ≤ cap ∧ y ≤ cap ∧ z ≤ cap ∧
      weight s.basket + netIn c.hub.ticks x y z c.mintBps ≤ cap ∧ onTarget c s x y z := by
  simp [quoteMint]

theorem burn_quote : quoteRedeem c ctx s q = some (sum (amounts c s q)) ↔
    ctx.initialized ∧ scales c.hub ctx ∧ 0 < s.basket.total ∧ 0 < q ∧
      q ≤ s.basket.total ∧ c.hub.ticks.hub ∣ q := by
  simp [quoteRedeem,quoteAssets]

theorem deposit_iff : execute c ctx s l (.deposit x y z) = some (p,m) ↔
    (ctx.assetOps ∧ ctx.actor ≠ c.hub.vault ∧
      quoteMint c ctx s x y z = some (minted c x y z) ∧ 0 < minted c x y z) ∧
    depositPlan c s ctx.actor x y z = p ∧ Ledger.run ctx.auth l p.ops = some m := by
  simp [executed,prepare,and_assoc]

theorem burn_iff : execute c ctx s l (.burn q) = some (p,m) ↔
    (ctx.assetOps ∧ ctx.actor ≠ c.hub.vault ∧
      quoteRedeem c ctx s q = some (sum (amounts c s q)) ∧ 0 < sum (amounts c s q)) ∧
    burnPlan c s ctx.actor q = p ∧ Ledger.run ctx.auth l p.ops = some m := by
  simp [executed,prepare,and_assoc]

theorem claim_iff {a : Fin n} : execute c ctx s l (.claimFees a) = some (p,m) ↔
    (ctx.assetOps ∧ ctx.initialized ∧ ctx.actor = c.owner ∧ a ≠ c.hub.vault ∧ 0 < reserves s) ∧
    claimPlan c.hub s a = p ∧ Ledger.run ctx.auth l p.ops = some m := by
  simp [executed,prepare,and_assoc]

theorem tolerance_iff {bps : Int} : execute c ctx s l (.tolerance bps) = some (p,m) ↔
    (ctx.assetOps ∧ ctx.initialized ∧ ctx.actor = c.owner ∧ 0 ≤ bps ∧ bps ≤ 10000) ∧
    (⟨{s with tolerance := bps.toNat},[],none⟩ : Plan n) = p ∧ l = m := by
  rw [executed]
  simp only [prepare]
  split
  · next h => simp only [Option.some.injEq,h,true_and]; constructor
              · rintro ⟨rfl,ran⟩; exact ⟨rfl,Option.some.inj ran⟩
              · rintro ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · next h => simp [h]

theorem authorized (ok : execute c ctx s l k = some (p,m)) :
    ctx.assetOps ∧ ctx.initialized := by
  cases k with
  | deposit =>
    obtain ⟨⟨auth,_,quote,_⟩,_⟩ := deposit_iff.mp ok
    exact ⟨auth,(mint_quote.mp quote).1⟩
  | burn =>
    obtain ⟨⟨auth,_,quote,_⟩,_⟩ := burn_iff.mp ok
    exact ⟨auth,(burn_quote.mp quote).1⟩
  | claimFees => exact ⟨(claim_iff.mp ok).1.1,(claim_iff.mp ok).1.2.1⟩
  | tolerance => exact ⟨(tolerance_iff.mp ok).1.1,(tolerance_iff.mp ok).1.2.1⟩

theorem refinement (ok : execute c ctx s l k = some (p,m)) :
    Call ctx.auth c.hub s.basket l p.book.basket m := by
  cases k with
  | deposit x y z =>
    obtain ⟨⟨_,sep,quote,_⟩,rfl,ran⟩ := deposit_iff.mp ok
    obtain ⟨_,_,dx,dy,dz,_,_,_,room,_⟩ := mint_quote.mp quote
    exact .deposit ctx.actor sep.symm x y z c.mintBps c.mintBound dx dy dz room ran
  | burn q =>
    obtain ⟨⟨_,sep,quote,_⟩,rfl,ran⟩ := burn_iff.mp ok
    obtain ⟨_,_,pos,_,le,aligned⟩ := burn_quote.mp quote
    exact .redeem ctx.actor sep.symm q c.redeemBps c.redeemBound aligned pos le ran
  | claimFees a =>
    obtain ⟨⟨_,_,_,sep,_⟩,rfl,ran⟩ := claim_iff.mp ok
    exact .collect a sep.symm ran
  | tolerance =>
    obtain ⟨_,rfl,rfl⟩ := tolerance_iff.mp ok
    exact .unchanged

theorem no_replay {a : Fin n} (ok : execute c ctx s l (.claimFees a) = some (p,m))
    (next : Context n) (recipient : Fin n) :
    p.result = some (reserves s) ∧ reserves p.book = 0 ∧
    execute c next p.book m (.claimFees recipient) = none := by
  obtain ⟨_,rfl,_⟩ := claim_iff.mp ok
  have reset : reserves (claimPlan c.hub s a).book = 0 := rfl
  exact ⟨rfl,reset,by simp [execute,prepare,reset]⟩

theorem zero_redemption (zero : quoteRedeem c ctx s q = some 0) :
    execute c ctx s l (.burn q) = none := by
  unfold execute
  have skip : prepare c ctx s (.burn q) = none := by
    rw [prepare]
    split
    · next h => have eq := Option.some.inj (zero.symm.trans h.2.2.1)
                exact False.elim ((Nat.ne_of_gt h.2.2.2) eq.symm)
    · rfl
  rw [skip]
  rfl

theorem full_burn (before : Bound c.hub s.basket l) (pos : 0 < s.basket.total)
    (ready : ctx.initialized) (defs : scales c.hub ctx) (auth : ctx.assetOps)
    (sep : ctx.actor ≠ c.hub.vault) :
    let b := s.basket.total
    let plan := burnPlan c s ctx.actor b
    (execute c ctx s l (.burn b) = some (plan,m) ↔ Ledger.run ctx.auth l plan.ops = some m) ∧
    0 < sum (amounts c s b) ∧ plan.book.basket.total = 0 ∧ weight plan.book.basket = 0 := by
  have pay := full_pos before.valid pos
  have quote := (burn_quote (s := s) (c := c) (ctx := ctx) (q := s.basket.total)).mpr
    ⟨ready,defs,pos,pos,Nat.le_refl _,before.valid.precise⟩
  refine ⟨⟨fun h => (burn_iff.mp h).2.2,fun ran => burn_iff.mpr ⟨⟨auth,sep,quote,pay⟩,rfl,ran⟩⟩,
    pay,Nat.sub_self _,?_⟩
  simp only [burnPlan,weight,redeem,full_release before.valid.a pos,full_release before.valid.b pos,
    full_release before.valid.c pos,Nat.zero_add]

theorem failure (reject : execute c ctx s l k = none) : commit c ctx s l k = (⟨s,[],none⟩,l) := by
  simp [commit,reject]

private theorem denied {auth : Ledger.Admit n} {left right : List (Ledger.Op n)}
    {op : Ledger.Op n} (pre : Ledger.run auth l left = some m)
    (fail : Ledger.step auth m op = none) : Ledger.run auth l (left ++ op :: right) = none := by
  induction left generalizing l with
  | nil => cases pre; simp [Ledger.run,fail]
  | cons x xs ih =>
    obtain ⟨mid,step,ran⟩ := Option.bind_eq_some_iff.mp pre
    simp [Ledger.run,step,ih ran]

theorem rollback {left right : List (Ledger.Op n)} {op : Ledger.Op n}
    (ready : prepare c ctx s k = some p) (split : p.ops = left ++ op :: right)
    (pre : Ledger.run ctx.auth l left = some m) (fail : Ledger.step ctx.auth m op = none) :
    execute c ctx s l k = none ∧ commit c ctx s l k = (⟨s,[],none⟩,l) := by
  have reject : execute c ctx s l k = none := by simp [execute,ready,split,denied pre fail]
  exact ⟨reject,failure reject⟩

/-- Total fees ever disbursed are accounted for separately from fees
    still held. A rejected claim has no return value and disburses zero. -/
def collected (k : Input n) (p : Plan n) :=
  match k with
  | .claimFees _ => p.result.getD 0
  | _ => 0

structure Invariant (c : Config n) (s : Book) (l : Ledger.State n) (paid : Nat) : Prop where
  custody : Bound c.hub s.basket l
  tolerance : s.tolerance ≤ 10000
  fees : paid + reserves s = s.mintFees + s.redeemFees

variable {paid : Nat}

theorem start (zero : l.supply c.hub.token = 0)
    (held : ∀ a, l.balance a c.hub.vault = c.hub.surplus a) :
    Invariant c emptyBook l 0 := ⟨N3xLedger.initial zero held,by decide,rfl⟩

theorem advances (prior : Invariant c s l paid) (ok : execute c ctx s l k = some (p,m)) :
    Invariant c p.book m (paid + collected k p) := by
  suffices h : p.book.tolerance ≤ 10000 ∧
      paid + collected k p + reserves p.book = p.book.mintFees + p.book.redeemFees from
    ⟨N3xLedger.preserves prior.custody (refinement ok),h.1,h.2⟩
  have ht := prior.tolerance
  have hf := prior.fees
  cases k with
  | deposit =>
    obtain ⟨_,rfl,_⟩ := deposit_iff.mp ok
    simp only [collected,depositPlan,reserves,mint,fund] at hf ⊢
    omega
  | burn =>
    obtain ⟨_,rfl,_⟩ := burn_iff.mp ok
    simp only [collected,burnPlan,reserves,redeem,release] at hf ⊢
    omega
  | claimFees =>
    obtain ⟨_,rfl,_⟩ := claim_iff.mp ok
    simp only [collected,claimPlan,Option.getD_some,reserves,claim,payFees] at hf ⊢
    omega
  | tolerance =>
    obtain ⟨⟨_,_,_,lo,hi⟩,rfl,_⟩ := tolerance_iff.mp ok
    simp only [collected,reserves] at hf ⊢
    omega

theorem preserved (prior : Invariant c s l paid) (ctx : Context n) (k : Input n) :
    let (p,m) := commit c ctx s l k
    Invariant c p.book m (paid + collected k p) := by
  unfold commit
  cases ok : execute c ctx s l k with
  | none =>
    cases k <;> exact prior
  | some pair =>
    obtain ⟨p,m⟩ := pair
    exact advances prior ok

/-- Principal charged to a particular account, including every leg that
    uses the same asset definition. Burns can coincide with a payout asset. -/
def charge (c : Config n) (ctx : Context n) (s : Book) (coin : Ledger.Asset)
    (who : Fin n) : Input n → Nat
  | .deposit x y z => if who = ctx.actor then totalAt c.hub coin x y z else 0
  | .burn q =>
    let a := amounts c s q
    (if c.hub.token = coin then if who = ctx.actor then q else 0 else 0) +
      (if who = c.hub.vault then totalAt c.hub coin a.1 a.2.1 a.2.2 else 0)
  | .claimFees _ =>
    if who = c.hub.vault then
      totalAt c.hub coin s.basket.a.fees s.basket.b.fees s.basket.c.fees else 0
  | .tolerance _ => 0

def receipt (c : Config n) (ctx : Context n) (s : Book) (coin : Ledger.Asset)
    (who : Fin n) : Input n → Nat
  | .deposit x y z =>
    (if who = c.hub.vault then totalAt c.hub coin x y z else 0) +
      (if c.hub.token = coin then if who = ctx.actor then minted c x y z else 0 else 0)
  | .burn q =>
    let a := amounts c s q
    if who = ctx.actor then totalAt c.hub coin a.1 a.2.1 a.2.2 else 0
  | .claimFees recipient =>
    if who = recipient then
      totalAt c.hub coin s.basket.a.fees s.basket.b.fees s.basket.c.fees else 0
  | .tolerance _ => 0

theorem balances (ok : execute c ctx s l k = some (p,m)) (coin : Ledger.Asset) (who : Fin n) :
    m.balance coin who + charge c ctx s coin who k =
    l.balance coin who + receipt c ctx s coin who k := by
  have eq := (Accounting.exact_batch coin who (executed.mp ok).2).1
  cases k with
  | deposit =>
    obtain ⟨_,rfl,_⟩ := deposit_iff.mp ok
    simp only [depositPlan,N3xLedger.append,outFlow,inFlow] at eq
    simpa [Accounting.sumFor,Ledger.debit,Ledger.credit,charge,receipt] using eq
  | burn =>
    obtain ⟨_,rfl,_⟩ := burn_iff.mp ok
    simp only [burnPlan,N3xLedger.append,outFlow,inFlow] at eq
    simpa [Accounting.sumFor,Ledger.debit,Ledger.credit,charge,receipt] using eq
  | claimFees =>
    obtain ⟨_,rfl,_⟩ := claim_iff.mp ok
    simp only [claimPlan,outFlow,inFlow] at eq
    exact eq
  | tolerance =>
    obtain ⟨_,_,rfl⟩ := tolerance_iff.mp ok
    rfl

/-- Any net principal loss outside custody is charged to the authenticated
    caller and comes from a deposit of the affected coin or an N3X burn. -/
theorem loss {coin : Ledger.Asset} {who : Fin n} (external : who ≠ c.hub.vault)
    (lost : (commit c ctx s l k).2.balance coin who < l.balance coin who) :
    ctx.initialized ∧ ctx.assetOps ∧ who = ctx.actor ∧
    ((∃ x y z, k = .deposit x y z ∧ 0 < totalAt c.hub coin x y z) ∨
      (∃ q, k = .burn q ∧ c.hub.token = coin ∧ 0 < q)) := by
  unfold commit at lost
  cases ok : execute c ctx s l k with
  | none => simp [ok] at lost
  | some pair =>
    obtain ⟨p,m⟩ := pair
    simp only [ok,Option.getD_some] at lost
    have eq := balances ok coin who
    have pos : 0 < charge c ctx s coin who k := by omega
    obtain ⟨auth,ready⟩ := authorized ok
    refine ⟨ready,auth,?_⟩
    cases k with
    | deposit x y z =>
      by_cases same : who = ctx.actor
      · exact ⟨same,.inl ⟨x,y,z,rfl,by simpa [charge,same] using pos⟩⟩
      · simp [charge,same] at pos
    | burn q =>
      by_cases same : who = ctx.actor
      · by_cases token : c.hub.token = coin
        · exact ⟨same,.inr ⟨q,rfl,token,(burn_quote.mp (burn_iff.mp ok).1.2.2.1).2.2.2.1⟩⟩
        · simp [charge,external,token] at pos
      · simp [charge,external,same] at pos
    | claimFees => simp [charge,external] at pos
    | tolerance => simp [charge] at pos

end SoraSwap.N3xExecution
