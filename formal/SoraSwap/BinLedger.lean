import SoraSwap.BinFees
import SoraSwap.Accounting

/-!
One asset of a DLMM pool across all bins. Each book includes live and
retired positions. A list split picks a particular slot, with no assumption
that two slots with equal contents have the same identity. Registering a
slot represents first use of an ID. A batch groups all updates before the
single transfer for this asset, including the fees of a multi-bin swap.
Transfers between two accounts outside the vault can surround that
batch, as in the two outer legs of a routed swap.
-/
namespace SoraSwap.BinLedger
open BinFees

namespace Updates

def issue (total minted : Nat) := total + minted
def increase (owned minted : Nat) := owned + minted
def retire (total shares : Nat) := total - shares
def decrease (owned shares : Nat) := owned - shares

end Updates

structure Bin where
  reserve : Nat
  pot : Nat
  growth : Nat
  total : Nat
  positions : Book

def empty : Bin := ⟨0, 0, 0, 0, []⟩

structure Valid (b : Bin) : Prop where
  issued : b.total = supply b.positions
  covered : Reachable b.growth b.pot b.positions
  retired : b.total = 0 → b.reserve = 0

theorem clean : Valid empty := ⟨rfl, .empty, fun _ => rfl⟩

def held (b : Bin) := b.reserve + b.pot

/-- The two amounts are incoming and outgoing units. A composition charge
is credited before a mint. A swap adds its net input and credits the fee.
The model also allows claiming only one leg of a two-asset payout. -/
inductive Edit : Bin → Bin → Nat → Nat → Prop
  | register (b : Bin) :
      Edit b { b with positions := ⟨0, 0, 0⟩ :: b.positions } 0 0
  | fee (b : Bin) (q : Nat) (live : 0 < b.total) :
      Edit b { b with pot := b.pot + q, growth := b.growth + q * scale / b.total } q 0
  | input (b : Bin) (net : Nat) (live : 0 < b.total) :
      Edit b { b with reserve := b.reserve + net } net 0
  | output (b : Bin) (q : Nat) (enough : q ≤ b.reserve) :
      Edit b { b with reserve := b.reserve - q } 0 q
  | add (r f g s : Nat) (l : Book) (p : Position) (u : Book)
      (net minted : Nat) (positive : 0 < minted) :
      Edit ⟨r, f, g, s, l ++ p :: u⟩
        ⟨r + net, f, g, Updates.issue s minted,
          l ++ replace g p (Updates.increase p.shares minted) 0 :: u⟩ net 0
  | remove (r f g s : Nat) (l : Book) (p : Position) (u : Book)
      (shares tick : Nat) (positive : 0 < shares) (owned : shares ≤ p.shares) (unit : 0 < tick) :
      Edit ⟨r, f, g, s, l ++ p :: u⟩
        (let paid := Pricing.down (r * shares) s tick
         let dust := if shares = s then r - paid else 0
         ⟨if shares = s then 0 else r - paid, f + dust, g, Updates.retire s shares,
          l ++ replace g p (Updates.decrease p.shares shares) dust :: u⟩) 0 (Pricing.down (r * shares) s tick)
  | claim (r f g s : Nat) (l : Book) (p : Position) (u : Book)
      (tick : Nat) (unit : 0 < tick) :
      Edit ⟨r, f, g, s, l ++ p :: u⟩
        ⟨r, f - payout g tick p, g, s, l ++ collect g tick p :: u⟩ 0 (payout g tick p)

variable {b c : Bin} {i o : Nat}

theorem edit (ok : Valid b) (e : Edit b c i o) :
    Valid c ∧ held c + o = held b + i := by
  rcases ok with ⟨issue, cover, retired⟩
  cases e with
  | register b =>
    exact ⟨⟨by simpa [supply] using issue, .register cover, retired⟩, rfl⟩
  | fee b q live =>
    refine ⟨⟨issue, ?_, retired⟩, by simp [held, Nat.add_assoc]⟩
    dsimp only
    rw [issue]
    exact .credit i (issue ▸ live) cover
  | input b net live =>
    exact ⟨⟨issue, cover, by simp [Nat.ne_of_gt live]⟩, by simp only [held]; omega⟩
  | output b q enough =>
    exact ⟨⟨issue, cover, fun h => by simp [retired h]⟩, by simp only [held]; omega⟩
  | add r f g s l p u net minted pos =>
    unfold Updates.issue Updates.increase
    refine ⟨⟨?_, .change (p.shares + minted) 0 cover, ?_⟩, ?_⟩
    · simp [supply, replace] at issue ⊢
      omega
    · dsimp only
      omega
    · simp only [held]
      omega
  | remove r f g s l p u shares tick pos own ht =>
    simp only [Updates.retire, Updates.decrease]
    simp [supply] at issue
    have within : shares ≤ s := by omega
    have bound := (withdrawal r shares s tick (by omega) within ht).1
    refine ⟨⟨?_, .change _ _ cover, ?_⟩, ?_⟩
    · simp [supply, replace]
      omega
    · dsimp only
      split <;> omega
    · simp only [held]
      split <;> omega
  | claim r f g s l p u tick ht =>
    have bound := claim_funded cover ht
    refine ⟨⟨?_, .claim ht cover, retired⟩, ?_⟩
    · simpa [supply, collect, settle] using issue
    · simp only [held] at *
      omega

abbrev Pool := List Bin
def assets (bs : Pool) := (bs.map held).sum
def Sound (bs : Pool) := ∀ b ∈ bs, Valid b

inductive Batch : Pool → Pool → Nat → Nat → Prop
  | start (bs : Pool) : Batch bs bs 0 0
  | fresh {bs cs : Pool} {x y : Nat} : Batch bs cs x y → Batch bs (empty :: cs) x y
  | apply {bs l u : Pool} {b c : Bin} {x y i o : Nat} :
      Batch bs (l ++ b :: u) x y → Edit b c i o →
      Batch bs (l ++ c :: u) (x + i) (y + o)

variable {bs cs : Pool}

theorem batch (ok : Sound bs) (steps : Batch bs cs i o) :
    Sound cs ∧ assets cs + o = assets bs + i := by
  induction steps with
  | start => exact ⟨ok, rfl⟩
  | fresh _ ih =>
    exact ⟨by simpa [Sound] using And.intro clean ih.1, by simpa [assets, held, empty] using ih.2⟩
  | @apply l u b c x y i o _ change ih =>
    have ⟨valid, eq⟩ := edit (ih.1 b (by simp)) change
    obtain ⟨sound, total⟩ := ih
    constructor
    · intro slot mem
      simp only [List.mem_append, List.mem_cons] at mem
      rcases mem with left | rfl | right
      · exact sound slot (List.mem_append_left _ left)
      · exact valid
      · exact sound slot (by simp [right])
    · simp [assets] at total ⊢
      omega


open Ledger Accounting

variable {n : Nat} {a : Asset} {v : Fin n} {auth : Admit n}
  {s t init : State n} {ops : List (Op n)}

def leg (a : Asset) (x y : Fin n) (q : Nat) : List (Op n) :=
  if q = 0 then [] else [⟨a, .transfer x y q⟩]

def project (a : Asset) (ops : List (Op n)) := ops.filter fun op => op.asset = a

private theorem same (a : Asset) (f : Action n → Nat) (ops : List (Op n)) :
    sumFor a f ops = sumFor a f (project a ops) := by
  induction ops with
  | nil => rfl
  | cons op tail ih =>
    by_cases eq : op.asset = a <;> simp [sumFor, project, eq] at ih ⊢ <;> exact ih

/-- Both assets are transferred in one ledger batch. For the selected asset
only the nonzero leg occurs, with distinct endpoints checked by the pool. -/
theorem flow {user : Fin n} (distinct : user ≠ v)
    (trace : project a ops = leg a user v i ++ leg a v user o)
    (runOk : run auth s ops = some t) :
    t.balance a v + o = s.balance a v + i ∧ t.supply a = s.supply a := by
  have eq := exact_batch a v runOk
  rw [same a (debit v), same a (credit v), same a destroyed, same a issued, trace] at eq
  by_cases hi : i = 0 <;> by_cases ho : o = 0 <;>
    simpa [leg, hi, ho, sumFor, debit, credit, issued, destroyed, Ne.symm distinct] using eq

inductive History (a : Asset) (v : Fin n) (auth : Admit n) (init : State n) :
    Pool → State n → Prop
  | start : History a v auth init [] init
  | outside {bs : Pool} {s t : State n} {asset : Asset} {x y : Fin n} {q : Nat} :
      History a v auth init bs s → x ≠ v → y ≠ v →
      step auth s ⟨asset, .transfer x y q⟩ = some t → History a v auth init bs t
  | commit {bs cs : Pool} {s t : State n} {ops : List (Op n)} {i o : Nat} {user : Fin n} :
      History a v auth init bs s → Batch bs cs i o → user ≠ v →
      project a ops = leg a user v i ++ leg a v user o →
      run auth s ops = some t → History a v auth init cs t

theorem custody (runOk : History a v auth init bs s) :
    Sound bs ∧ s.balance a v = init.balance a v + assets bs ∧ s.supply a = init.supply a := by
  induction runOk with
  | start => simp [Sound, assets]
  | @outside bs s t asset x y q _ src dst paid ih =>
    by_cases same : a = asset
    · subst asset
      have bal := ((exact_step paid).2.1 v).2
      simp [debit, credit, src.symm, dst.symm] at bal
      have supply : t.supply a = s.supply a := (exact_step paid).2.2
      exact ⟨ih.1, bal.trans ih.2.1, supply.trans ih.2.2⟩
    · obtain ⟨_,supply,bal⟩ := frame paid a same
      exact ⟨ih.1, by rw [bal,ih.2.1], supply.trans ih.2.2⟩
  | commit _ moves distinct trace ok ih =>
    have ⟨valid, account⟩ := batch ih.1 moves
    have ⟨balance, total⟩ := flow distinct trace ok
    exact ⟨valid, by rw [ih.2.1] at balance; omega, total.trans ih.2.2⟩

def obligations (bs : Pool) :=
  (bs.map fun b => b.reserve * scale + owed b.growth b.positions).sum

private theorem all_funded (ok : Sound bs) : obligations bs ≤ assets bs * scale := by
  induction bs with
  | nil => simp [assets, obligations]
  | cons b bs ih =>
    simp [Sound] at ok
    have first := solvent ok.1.covered
    have rest := ih ok.2
    simp only [assets, obligations, List.map_cons, List.sum_cons, held, Nat.add_mul] at rest ⊢
    omega

/-- A bin's recorded supply agrees with all its positions. The vault can
cover all reserves and outstanding fees simultaneously, including unpaid
fractions, without using any balance that predates the pool. -/
theorem backed (runOk : History a v auth init bs s) :
    (∀ b ∈ bs, b.total = BinFees.supply b.positions ∧ (b.total = 0 → b.reserve = 0)) ∧
    init.balance a v * scale + obligations bs ≤ s.balance a v * scale := by
  obtain ⟨valid, balance, _⟩ := custody runOk
  refine ⟨fun b mem => ⟨(valid b mem).issued, (valid b mem).retired⟩, ?_⟩
  rw [balance, Nat.add_mul]
  exact Nat.add_le_add_left (all_funded valid) _

end SoraSwap.BinLedger
