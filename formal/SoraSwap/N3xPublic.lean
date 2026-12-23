/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xClauses

/-!
Read N3X settlements directly from the generated public postconditions.
No successful run of the independent hub model is assumed. All quantities
are mathematical integers so decreases cannot truncate at zero.
-/
namespace SoraSwap.N3xPublic
open Ledger (Asset)

variable {n : Nat} {s t : View n} {actor party : Fin n} {x : Amounts} {q result : Int}

def Same (s t : View n) :=
  ((((t.vault = s.vault ∧ t.owner = s.owner) ∧ t.usdt = s.usdt) ∧
    t.usdc = s.usdc) ∧ t.kusd = s.kusd) ∧ t.token = s.token

def View.atCoin (s : View n) (coin : Asset) (x : Amounts) : Int :=
  (if coin = s.usdt then x.usdt else 0) + (if coin = s.usdc then x.usdc else 0) +
  (if coin = s.kusd then x.kusd else 0)

def View.custody (s : View n) (coin : Asset) :=
  s.atCoin coin s.basket + s.atCoin coin s.fees

def change (s t : View n) (coin : Asset) := t.custody coin - s.custody coin

def external (s t : View n) (party : Fin n) (coin : Asset) (who : Fin n) :=
  t.balance coin who - s.balance coin who -
  (if who = s.vault then change s t coin else 0) +
  (if who = party then change s t coin else 0)

/-- With the three collateral legs reconciled, only the counterparty's
    N3X balance can reflect a mint or burn. The query can miss that leg
    when the ledger posts it in a different balance partition. -/
structure Settlement (s t : View n) (party : Fin n) (quantity : Int) : Prop where
  config : Same s t
  distinct : party ≠ s.vault
  issued : t.total = s.total + quantity
  supply : ∀ coin, t.supply coin = s.supply coin + if coin = s.token then quantity else 0
  rows : ∀ coin who, external s t party coin who = 0 ∨
    (who = party ∧ coin = s.token) ∧ external s t party coin who = quantity

theorem deposit_qty (ok : Deposit s t actor x result) (coin : Asset) :
    change s t coin = s.atCoin coin x := by
  obtain ⟨⟨⟨⟨⟨_,_⟩,a⟩,b⟩,c⟩,_⟩ := ok.config
  have one := ok.first
  have two := ok.second
  have three := ok.third
  simp only [change,View.custody,View.atCoin,a,b,c]
  split <;> split <;> split <;> omega

theorem deposit (ok : Deposit s t actor x result) : Settlement s t actor result := by
  obtain ⟨⟨⟨⟨⟨vault,_⟩,a⟩,b⟩,c⟩,token⟩ := ok.config
  have sep : actor ≠ s.vault := vault ▸ ok.distinct
  refine ⟨ok.config,sep,ok.total,by simpa only [token] using ok.supplies,?_⟩
  intro coin who
  unfold external
  rw [deposit_qty ok]
  by_cases mint : coin = s.token
  · subst coin
    by_cases user : who = actor
    · subst who
      have row := ok.userToken
      simp only [token,a,b,c] at row
      simp only [View.atCoin,sep,↓reduceIte]
      rcases row with left | right
      · left; omega
      · right; exact ⟨⟨trivial,trivial⟩,by omega⟩
    left
    by_cases hit : who = s.vault
    · subst who
      have row := ok.vaultToken
      simp only [vault,token,a,b,c] at row
      simp only [View.atCoin,user,↓reduceIte]
      omega
    · have row := ok.otherToken who ⟨user,by rwa [vault]⟩
      simp only [token] at row
      simp [row,user,hit]
  left
  by_cases usd : coin = s.usdt
  · subst coin
    have row := ok.usdt who (by rwa [a,token])
    simp only [a,b,c,vault] at row
    by_cases user : who = actor <;> by_cases hit : who = s.vault <;>
      simp [View.atCoin,user,hit] at row ⊢ <;> omega
  by_cases usd' : coin = s.usdc
  · subst coin
    have row := ok.usdc who (by rwa [b,token])
    simp only [a,b,c,vault] at row
    by_cases user : who = actor <;> by_cases hit : who = s.vault <;>
      simp [View.atCoin,user,hit] at row ⊢ <;> omega
  by_cases kusd : coin = s.kusd
  · subst coin
    have row := ok.kusd who (by rwa [c,token])
    simp only [a,b,c,vault] at row
    by_cases user : who = actor <;> by_cases hit : who = s.vault <;>
      simp [View.atCoin,user,hit] at row ⊢ <;> omega
  have row := ok.outside who coin (by simp [a,b,c,token,usd,usd',kusd,mint])
  simp [View.atCoin,row,usd,usd',kusd]

def payout (s t : View n) : Amounts where
  usdt := s.basket.usdt + s.fees.usdt - (t.basket.usdt + t.fees.usdt)
  usdc := s.basket.usdc + s.fees.usdc - (t.basket.usdc + t.fees.usdc)
  kusd := s.basket.kusd + s.fees.kusd - (t.basket.kusd + t.fees.kusd)

theorem outflow (config : Same s t) (coin : Asset) :
    change s t coin = -s.atCoin coin (payout s t) := by
  obtain ⟨⟨⟨⟨⟨_,_⟩,a⟩,b⟩,c⟩,_⟩ := config
  simp only [change,View.custody,View.atCoin,a,b,c,payout]
  split <;> split <;> split <;> omega

theorem amounts (ok : Redeem s t actor q result) :
    let paid := payout s t
    0 ≤ paid.usdt ∧ 0 ≤ paid.usdc ∧ 0 ≤ paid.kusd ∧
    paid.usdt + paid.usdc + paid.kusd = result ∧ 0 < result := by
  have declines := ok.nonincrease
  have paid := ok.paid
  have released := ok.released
  simp only [payout]
  omega

theorem redeem (ok : Redeem s t actor q result) : Settlement s t actor (-q) := by
  obtain ⟨⟨⟨⟨⟨vault,_⟩,a⟩,b⟩,c⟩,token⟩ := ok.config
  refine ⟨ok.config,vault ▸ ok.distinct,by rw [ok.total,Int.sub_eq_add_neg],?_,?_⟩
  · intro coin
    rw [ok.supplies,token]
    split <;> omega
  intro coin who
  unfold external
  rw [outflow ok.config]
  have row := ok.balances who coin
  simp only [a,b,c,token,vault] at row
  have sep : actor ≠ s.vault := vault ▸ ok.distinct
  by_cases user : who = actor
  · subst who
    simp [View.atCoin,payout,sep] at row ⊢
    rcases row with eq | ⟨mint,eq⟩
    · left; omega
    · right; exact ⟨mint,by omega⟩
  left
  by_cases hit : who = s.vault
  · subst who
    simp [View.atCoin,payout,Ne.symm sep] at row ⊢
    omega
  simp [user,hit] at row ⊢
  omega

theorem claimed (ok : Fees s t actor party result) :
    actor = s.owner ∧ payout s t = s.fees ∧ t.fees = ⟨0,0,0⟩ ∧
    result = s.fees.usdt + s.fees.usdc + s.fees.kusd ∧ 0 < result := by
  obtain ⟨⟨⟨⟨⟨_,owner⟩,_⟩,_⟩,_⟩,_⟩ := ok.config
  obtain ⟨⟨⟨a,b⟩,c⟩,_⟩ := ok.retained
  obtain ⟨⟨x,y⟩,z⟩ := ok.cleared
  refine ⟨ok.owner.trans owner,?_,?_,ok.released,ok.positive⟩
  · rw [show s.fees = ⟨s.fees.usdt,s.fees.usdc,s.fees.kusd⟩ from rfl]
    simp only [payout,Amounts.mk.injEq]
    omega
  · change Amounts.mk t.fees.usdt t.fees.usdc t.fees.kusd = _
    rw [x,y,z]

theorem fees (ok : Fees s t actor party result) : Settlement s t party 0 := by
  obtain ⟨⟨⟨⟨⟨vault,_⟩,a⟩,b⟩,c⟩,_⟩ := ok.config
  refine ⟨ok.config,vault ▸ ok.distinct,by simpa using ok.retained.2,by simp [ok.supplies],?_⟩
  intro coin who
  left
  unfold external
  rw [outflow ok.config,(claimed ok).2.1]
  have row := ok.balances who coin
  simp only [a,b,c,vault] at row
  have sep : party ≠ s.vault := vault ▸ ok.distinct
  by_cases user : who = party
  · subst who
    simp [View.atCoin,sep] at row ⊢
    omega
  by_cases hit : who = s.vault
  · subst who
    simp [View.atCoin,Ne.symm sep] at row ⊢
    omega
  simp [user,hit] at row ⊢
  omega

/-- The part of supply outside the queried rows, expressed as a
    difference. This can be nonzero even for an honest execution. -/
def View.unseen (s : View n) (coin : Asset) :=
  s.supply coin - ((List.finRange n).map (s.balance coin)).sum

def visible (s t : View n) (party : Fin n) :=
  external s t party s.token party

theorem Settlement.choice (ok : Settlement s t party q) :
    visible s t party = 0 ∨ visible s t party = q :=
  (ok.rows s.token party).imp_right And.right

/-- Signed gross custody moves account for all simultaneous asset
    aliases. Any additional visible movement belongs to the party alone. -/
theorem Settlement.balance (ok : Settlement s t party q) (coin : Asset) (who : Fin n) :
    t.balance coin who = s.balance coin who +
      (if who = s.vault then change s t coin else 0) +
      (if who = party then
        (if coin = s.token then visible s t party else 0) - change s t coin else 0) := by
  have row := ok.rows coin who
  by_cases hit : who = party
  · subst who
    by_cases id : coin = s.token
    · subst coin
      simp [visible,external,ok.distinct]
      omega
    simp [external,ok.distinct,id] at row ⊢
    omega
  simp [external,hit] at row ⊢
  omega

theorem Settlement.vault (ok : Settlement s t party q) (coin : Asset) :
    t.balance coin t.vault - t.custody coin = s.balance coin s.vault - s.custody coin := by
  have cfg := ok.config
  rw [cfg.1.1.1.1.1,ok.balance]
  simp [Ne.symm ok.distinct,change]
  omega

theorem Settlement.other (ok : Settlement s t party q) (coin : Asset) {who : Fin n}
    (outside : who ≠ s.vault) (different : who ≠ party) :
    t.balance coin who = s.balance coin who := by
  simp [ok.balance,outside,different]

theorem Settlement.supply_gap (ok : Settlement s t party q) :
    t.supply t.token - t.total = s.supply s.token - s.total := by
  rw [ok.config.2,ok.supply,ok.issued]
  simp; omega

private theorem add_point (ids : List (Fin n)) (f : Fin n → Int) (who : Fin n) (x : Int)
    (unique : ids.Nodup) :
    (ids.map fun i => f i + if i = who then x else 0).sum =
      (ids.map f).sum + if who ∈ ids then x else 0 := by
  induction ids with
  | nil => simp
  | cons i ids ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    simp only [List.map_cons,List.sum_cons,ih tail,List.mem_cons]
    by_cases hit : i = who
    · subst i; simp [absent]; omega
    · simp [hit,Ne.symm hit]; omega

theorem Settlement.partitions (ok : Settlement s t party q) (coin : Asset) :
    t.unseen coin = s.unseen coin +
      if coin = s.token then q - visible s t party else 0 := by
  have unique : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj lt
    simp only [List.getElem_finRange]
    exact fun eq => (Nat.ne_of_lt lt) (congrArg Fin.val eq)
  unfold View.unseen
  rw [ok.supply,funext (ok.balance coin)]
  rw [add_point _ _ _ _ unique,add_point _ _ _ _ unique]
  simp only [List.mem_finRange,↓reduceIte]
  split <;> omega

/-- A stable balance outside the observed token rows is necessary and
    sufficient to assign the *entire* mint or burn to the queried party.
    Other assets need no partition assumption. -/
theorem Settlement.full (ok : Settlement s t party q) :
    (t.unseen s.token = s.unseen s.token) ↔
      ∀ coin who, t.balance coin who = s.balance coin who +
        (if who = s.vault then change s t coin else 0) +
        (if who = party then (if coin = s.token then q else 0) - change s t coin else 0) := by
  have book := ok.partitions s.token
  simp only [↓reduceIte] at book
  constructor
  · intro same coin who
    rw [ok.balance,show visible s t party = q by omega]
  · intro all
    have measured := ok.balance s.token party
    have expected := all s.token party
    simp only [↓reduceIte] at measured expected
    omega

theorem Settlement.separate (ok : Settlement s t party q)
    (updated : t.unseen s.token ≠ s.unseen s.token) :
    visible s t party = 0 ∧ t.unseen s.token = s.unseen s.token + q := by
  have book := ok.partitions s.token
  simp only [↓reduceIte] at book
  have choice := ok.choice
  omega

theorem Fees.once (ok : Fees s t actor party result) {z : View n} {other recipient : Fin n}
    {again : Int} : ¬ Fees t z other recipient again := by
  intro next
  have amount := next.released
  rw [(claimed ok).2.2.1] at amount
  have pos := next.positive
  simp at amount
  omega

/-- A record lists the caller, submitted amounts and result. For a fee
    claim the recipient may differ from the owner submitting the call. -/
inductive Action (n : Nat) where
  | mint (actor : Fin n) (inputs : Amounts) (issued : Int)
  | burn (actor : Fin n) (amount received : Int)
  | claim (owner recipient : Fin n) (paid : Int)

def Step (s t : View n) : Action n → Prop
  | .mint user x issued => Deposit s t user x issued
  | .burn user quantity paid => Redeem s t user quantity paid
  | .claim owner recipient paid => Fees s t owner recipient paid

def Action.counterparty : Action n → Fin n
  | .mint user .. | .burn user .. | .claim _ user _ => user

def Action.issued : Action n → Int
  | .mint _ _ issued => issued
  | .burn _ quantity _ => -quantity
  | .claim .. => 0

def Action.paid : Action n → Int
  | .claim _ _ amount => amount
  | _ => 0

/-- Maximum debit outside the vault, independent of where the token
    supply change was posted. Credits cannot increase the bound. -/
def charge (s : View n) (coin : Asset) (who : Fin n) : Action n → Int
  | .mint actor x _ => if who = actor then s.atCoin coin x else 0
  | .burn actor amount _ => if who = actor ∧ coin = s.token then amount else 0
  | .claim .. => 0

variable {act : Action n}

theorem Step.settled (ok : Step s t act) : Settlement s t act.counterparty act.issued := by
  cases act with
  | mint => exact deposit ok
  | burn => exact redeem ok
  | claim => exact fees ok

private theorem nonnegative (s : View n) (coin : Asset)
    (positive : 0 ≤ x.usdt ∧ 0 ≤ x.usdc ∧ 0 ≤ x.kusd) : 0 ≤ s.atCoin coin x := by
  unfold View.atCoin
  split <;> split <;> split <;> omega

theorem Step.limit (ok : Step s t act) (coin : Asset) {who : Fin n} (away : who ≠ s.vault) :
    0 ≤ charge s coin who act ∧ s.balance coin who ≤ t.balance coin who + charge s coin who act := by
  have row := ok.settled.balance coin who
  have choice := ok.settled.choice
  simp only [away,↓reduceIte] at row
  cases act with
  | mint actor x result =>
    change Deposit s t actor x result at ok
    have pos := ok.positive
    have input := ok.inputs
    have bound := nonnegative s coin (x := x) (by omega)
    rw [deposit_qty ok] at row
    simp only [Action.counterparty,Action.issued,charge] at choice row ⊢
    by_cases hit : who = actor <;> by_cases id : coin = s.token <;>
      simp only [hit,id,↓reduceIte] at row bound ⊢ <;> omega
  | burn actor amount result =>
    change Redeem s t actor amount result at ok
    have pos := ok.positive
    have paid := amounts ok
    have bound := nonnegative s coin (x := payout s t) ⟨paid.1,paid.2.1,paid.2.2.1⟩
    rw [outflow ok.config] at row
    simp only [Action.counterparty,Action.issued,charge] at choice row ⊢
    by_cases hit : who = actor <;> by_cases id : coin = s.token <;>
      simp [hit,id] at row bound ⊢ <;> omega
  | claim owner recipient result =>
    change Fees s t owner recipient result at ok
    have input := ok.nonnegative
    have bound := nonnegative s coin (x := s.fees) (by omega)
    rw [outflow ok.config,(claimed ok).2.1] at row
    simp only [Action.counterparty,Action.issued,charge] at choice row ⊢
    have none : visible s t recipient = 0 := by omega
    simp only [none,ite_self] at row
    split at row <;> omega

def View.reserved (s : View n) := s.fees.usdt + s.fees.usdc + s.fees.kusd

def View.accrued (s : View n) := s.mintFees + s.redeemFees

theorem Step.fees (ok : Step s t act) :
    0 ≤ act.paid ∧ s.mintFees ≤ t.mintFees ∧ s.redeemFees ≤ t.redeemFees ∧
    t.reserved + act.paid = s.reserved + (t.accrued - s.accrued) := by
  cases act with
  | mint actor x q =>
    change Deposit s t actor x q at ok
    have h := ok.accounting
    have g := ok.growing
    simp only [Action.paid,View.accrued,View.reserved]
    omega
  | burn actor q result =>
    change Redeem s t actor q result at ok
    have h := ok.accounting
    have g := ok.growing
    simp only [Action.paid,View.accrued,View.reserved]
    omega
  | claim actor recipient result =>
    change Fees s t actor recipient result at ok
    have h := ok.accounting
    have g := ok.cleared
    have pos := ok.positive
    have pay := ok.released
    simp only [Action.paid,View.accrued,View.reserved]
    omega


/-- A sequence of successful hub invocations. The complete queried view at
    each boundary must be shared, including the supply and fee counters. -/
inductive History : View n → List (Action n) → View n → Prop where
  | nil {s : View n} : History s [] s
  | cons {s t u : View n} {act : Action n} {rest : List (Action n)} (head : Step s t act) (tail : History t rest u) :
      History s (act :: rest) u

structure Report (s t : View n) (actions : List (Action n)) : Prop where
  config : Same s t
  vault : ∀ coin, t.balance coin t.vault - t.custody coin = s.balance coin s.vault - s.custody coin
  total : t.total = s.total + (actions.map Action.issued).sum
  supply : ∀ coin, t.supply coin = s.supply coin +
    if coin = s.token then (actions.map Action.issued).sum else 0
  supply_gap : t.supply t.token - t.total = s.supply s.token - s.total
  earned : s.mintFees ≤ t.mintFees ∧ s.redeemFees ≤ t.redeemFees
  fees : 0 ≤ (actions.map Action.paid).sum ∧
    t.reserved + (actions.map Action.paid).sum = s.reserved + (t.accrued - s.accrued)
  limit : ∀ coin who, who ≠ s.vault →
    0 ≤ (actions.map (charge s coin who)).sum ∧
    s.balance coin who ≤ t.balance coin who + (actions.map (charge s coin who)).sum

theorem Same.charge_eq (config : Same s t) (coin : Asset) (who : Fin n) :
    charge t coin who = charge s coin who := by
  obtain ⟨⟨⟨⟨⟨_,_⟩,a⟩,b⟩,c⟩,token⟩ := config
  funext op
  cases op <;> simp [charge,a,b,c,token,View.atCoin]

variable {actions : List (Action n)}

theorem History.report (ok : History s actions t) : Report s t actions := by
  induction ok with
  | nil => constructor <;> simp [Same]
  | @cons s t u act rest head _ ih =>
    have first := head.settled
    have cfg := first.config
    obtain ⟨paid,mint,burn,fees⟩ := head.fees
    refine ⟨?_,fun coin => (ih.vault coin).trans (first.vault coin),?_,?_,
      ih.supply_gap.trans first.supply_gap, ⟨Int.le_trans mint ih.earned.1,Int.le_trans burn ih.earned.2⟩,?_,?_⟩
    · have last := ih.config
      unfold Same at *
      grind
    · rw [ih.total,first.issued,List.map_cons,List.sum_cons,Int.add_assoc]
    · intro coin
      rw [ih.supply,first.supply,cfg.2,List.map_cons,List.sum_cons]
      split <;> omega
    · have tail := ih.fees
      rw [List.map_cons,List.sum_cons]
      omega
    · intro coin who away
      have a := head.limit coin away
      have b := ih.limit coin who (by rw [cfg.1.1.1.1.1]; exact away)
      rw [cfg.charge_eq] at b
      rw [List.map_cons,List.sum_cons]
      omega

/-- A non-vault account can only lose a balance if it submitted a
    positive deposit in that asset or burned that asset itself. -/
theorem History.origin (ok : History s actions t) (coin : Asset) {who : Fin n}
    (away : who ≠ s.vault) (loss : t.balance coin who < s.balance coin who) :
    (∃ x q, Action.mint who x q ∈ actions ∧ 0 < s.atCoin coin x) ∨
    (coin = s.token ∧ ∃ q result, Action.burn who q result ∈ actions ∧ 0 < q) := by
  have bound := ok.report.limit coin who away
  have positive : 0 < (actions.map (charge s coin who)).sum := by omega
  clear ok bound loss
  induction actions with
  | nil => simp at positive
  | cons op rest ih =>
    rw [List.map_cons,List.sum_cons] at positive
    by_cases h : 0 < charge s coin who op
    · cases op with
      | mint actor x q =>
        simp only [charge] at h
        split at h
        · subst actor
          exact .inl ⟨x,q,by simp,h⟩
        · omega
      | burn actor q result =>
        simp only [charge] at h
        split at h
        · rename_i both
          obtain ⟨rfl,token⟩ := both
          exact .inr ⟨token,q,result,by simp,h⟩
        · omega
      | claim => simp [charge] at h
    rcases ih (by omega) with ⟨x,q,mem,pos⟩ | ⟨token,q,result,mem,pos⟩
    · exact .inl ⟨x,q,List.mem_cons_of_mem _ mem,pos⟩
    · exact .inr ⟨token,q,result,List.mem_cons_of_mem _ mem,pos⟩

end SoraSwap.N3xPublic
