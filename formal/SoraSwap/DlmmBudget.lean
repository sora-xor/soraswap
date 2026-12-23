/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmWallet

/-!
Wallet limits computed from the browser history of one pool. Minima
count only executed trades. A two-sided deposit uses just one label.
The lower bound and the per-execution cap require no key assumptions.
-/
namespace SoraSwap.DlmmBudget
open LiquidityPosted (Manager Ready State step)
open PostedHistory (Policy scan posted)
open BodyBook (Body label paid book)
open MultiSigner (Step Call ledger)
open SignerTimeline (Population)
open WalletBounds (Loss Covers charges spent received Replayed)

variable {n : Nat} {p : Population} {d : Policy n} {c : Manager n} {start z : State n}
  {xs : List (Step p n)} {w : Fin n} {side : Bool}

def cap (d : Policy n) (c : Manager n) (w : Fin n) (side : Bool) (b : Body) : Nat :=
  ((DlmmTerms.decode d c w b).map (·.cap side)).getD 0

def floor (d : Policy n) (c : Manager n) (w : Fin n) (side : Bool) (b : Body) : Nat :=
  ((DlmmTerms.decode d c w b).map (·.floor side)).getD 0

def budget (d : Policy n) (c : Manager n) (w : Fin n) (side : Bool) (xs : List (Step p n)) :=
  ((book xs).map (cap d c w side)).sum

def minimum (d : Policy n) (c : Manager n) (s : Ledger.State n) (w : Fin n)
    (side : Bool) (xs : List (Step p n)) :=
  ((charges s w c.pool.market.asset xs).map (floor d c w side)).sum

/-- A non-browser origin must belong to a call that actually cost this
    wallet money and to the key carried by that very invocation. -/
def Other (d : Policy n) (c : Manager n) (s : Ledger.State n) (w : Fin n) (xs : List (Step p n)) : Prop :=
  ∃ l x r k req, xs = l ++ .invoke x :: r ∧
    Loss (ledger s l) (paid (ledger s l) x) w c.pool.market.asset ∧
    x.tag = some (k,req) ∧ d.resolve.account (d.users k).account = some w ∧
    SignedBudget.Alternative (MultiSigner.signer d.users k) (MultiSigner.project k l) req

def Included (d : Policy n) (c : Manager n) (s : Ledger.State n) (w : Fin n)
    (xs : List (Step p n)) (ls : List Body) : Prop :=
  ∀ l x r k req, xs = l ++ .invoke x :: r →
    Loss (ledger s l) (paid (ledger s l) x) w c.pool.market.asset →
    x.tag = some (k,req) → d.resolve.account (d.users k).account = some w →
    (k,req.val.body) ∈ ls

theorem covers {ls : List Body} (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (away : w ≠ c.pool.market.vault) (seen : Included d c start.ledger w xs ls) (side : Bool) :
    Covers start.ledger w c.pool.market.asset side xs ls (cap d c w side) (floor d c w side) := by
  intro l x r split u v loss
  obtain ⟨coin,less⟩ := loss
  have change : DlmmWallet.Changed (ledger start.ledger l) x w (c.pool.market.asset coin) :=
    (Nat.ne_of_lt less).symm
  obtain ⟨_,a,req,i,_,who,tag,_,_,_,decoded,cash⟩ := DlmmWallet.changed initial ok away split change
  refine ⟨(a.ticket.key,req.val.body),by simp [label,tag],
    seen l x r _ _ split ⟨coin,less⟩ tag who,?_⟩
  simp only [cap,floor,decoded,Option.map_some,Option.getD_some]
  exact DlmmCash.bounds cash side

def tags (xs : List (Step p n)) : List Body :=
  xs.filterMap fun e => match e with
    | .invoke x => label x
    | .observe _ => none

theorem executed (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (away : w ≠ c.pool.market.vault) (side : Bool) :
    spent start.ledger w (c.pool.market.asset side) xs ≤
      ((charges start.ledger w c.pool.market.asset xs).map (cap d c w side)).sum ∧
    minimum d c start.ledger w side xs ≤ received start.ledger w (c.pool.market.asset side) xs := by
  have seen : Included d c start.ledger w xs (tags xs) := by
    intro l x r k req split _ tag _
    apply List.mem_filterMap.mpr
    exact ⟨.invoke x,by simp [split],by simp [label,tag]⟩
  have result := WalletBounds.both (covers initial ok away seen side)
  exact ⟨result.1,result.2.1⟩

theorem observed (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : w ≠ c.pool.market.vault) (ordinary : ¬ Other d c start.ledger w xs) :
    Included d c start.ledger w xs (book xs) := by
  intro l x r k req split loss tag who
  obtain ⟨coin,less⟩ := loss
  have change : DlmmWallet.Changed (ledger start.ledger l) x w (c.pool.market.asset coin) :=
    (Nat.ne_of_lt less).symm
  obtain ⟨_,a,req',_,_,_,tag',_,_,read,_⟩ := DlmmWallet.changed initial ok away split change
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (tag.symm.trans tag'))
  rcases WriterBody.origin timed (codec _) split tag read with cause | sent
  · exact False.elim (ordinary ⟨l,x,r,_,_,split,⟨coin,less⟩,tag,who,cause⟩)
  exact BodyBook.earlier split sent

theorem within (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : w ≠ c.pool.market.vault) (ordinary : ¬ Other d c start.ledger w xs)
    (once : (charges start.ledger w c.pool.market.asset xs).Nodup) (side : Bool) :
    spent start.ledger w (c.pool.market.asset side) xs ≤ budget d c w side xs ∧
    minimum d c start.ledger w side xs ≤ received start.ledger w (c.pool.market.asset side) xs ∧
    start.ledger.balance (c.pool.market.asset side) w + minimum d c start.ledger w side xs ≤
      (ledger start.ledger xs).balance (c.pool.market.asset side) w + budget d c w side xs := by
  exact WalletBounds.bounded (covers initial ok away (observed initial ok timed codec away ordinary) side) once

/-- A countervailing credit cannot erase the evidence of an excess.
    The two replay witnesses include their actual ledger prefixes. -/
theorem excess (initial : Ready c start)
    (ok : scan (step d c) start (posted start.ledger xs) = some z)
    (timed : MultiSigner.Timed d.users xs) (codec : ∀ k, p.fields k = BodyCodec.decode)
    (away : w ≠ c.pool.market.vault)
    (over : budget d c w side xs < spent start.ledger w (c.pool.market.asset side) xs ∨
      (ledger start.ledger xs).balance (c.pool.market.asset side) w + budget d c w side xs <
        start.ledger.balance (c.pool.market.asset side) w + minimum d c start.ledger w side xs) :
    Other d c start.ledger w xs ∨ Replayed start.ledger w c.pool.market.asset xs := by
  by_cases other : Other d c start.ledger w xs
  · exact .inl other
  refine .inr (WalletBounds.repeated fun once => ?_)
  obtain ⟨less,_,endBound⟩ := within initial ok timed codec away other once side
  exact over.elim (Nat.not_lt_of_le less) (Nat.not_lt_of_le endBound)

end SoraSwap.DlmmBudget
