/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10HubLayout
import SoraSwap.N3xIntent

/-! Decode all initialized n3x fields in declaration order. Retain
literal identities, including when two names resolve to one index.
Reconstruct each leg's gross custody and the unallocated vault
surplus from its opening ledger. -/
namespace SoraSwap.CodeC10HubBook
open N3xExecution.Projection (Book Config Context configure)
open N3xLedger (Hub totalAt)
open N3x (Leg Ticks)
open AssetInstruction (Resolution)
open AssetValues (Value)
open Ledger (Asset State Admit)
open MultiSigner (Directory)
open AssetIntent (Ticket)
open N3xIntent (Snapshot)

structure Names where
  owner : String
  usdt : String
  usdc : String
  kusd : String
  token : String
  vault : String
  deriving DecidableEq

structure Terms where
  mint : Int
  redeem : Int
  usdt : Int
  usdc : Int
  kusd : Int
  deriving DecidableEq

structure Data where
  names : Names
  terms : Terms
  book : Book

def leg (principal fees : Nat) : Leg := ⟨principal,fees,principal+fees⟩

def parse : List Value → Option Data
  | [.integer 1,.account owner,.asset a,.asset b,.asset c,.asset token,.account vault,
     .quantity x,.quantity y,.quantity z,.quantity total,.integer mint,.integer redeem,
     .quantity m,.quantity r,.quantity fx,.quantity fy,.quantity fz,
     .integer u,.integer v,.integer w,.integer tolerance] =>
    if 0 ≤ tolerance ∧ tolerance ≤ 10000 then
      some ⟨⟨owner,a,b,c,token,vault⟩,⟨mint,redeem,u,v,w⟩,
        ⟨⟨leg x fx,leg y fy,leg z fz,total⟩,m,r,tolerance.toNat⟩⟩
    else none
  | _ => none

def values (names : Names) (rates : Terms) (s : Book) : List Value :=
  [.integer 1,.account names.owner,.asset names.usdt,.asset names.usdc,.asset names.kusd,
   .asset names.token,.account names.vault,.quantity s.basket.a.basket,.quantity s.basket.b.basket,
   .quantity s.basket.c.basket,.quantity s.basket.total,.integer rates.mint,.integer rates.redeem,
   .quantity s.mintFees,.quantity s.redeemFees,.quantity s.basket.a.fees,.quantity s.basket.b.fees,
   .quantity s.basket.c.fees,.integer rates.usdt,.integer rates.usdc,.integer rates.kusd,
   .integer s.tolerance]

variable {n : Nat} {d : Data} {xs : List Value} {s : Book}

theorem decoded (yes : parse xs = some d) :
    xs = values d.names d.terms d.book ∧ d.book.tolerance ≤ 10000 := by
  unfold parse at yes
  split at yes
  · rename_i t
    split at yes
    · rename_i h
      cases Option.some.inj yes
      simp only [values,leg,Int.toNat_of_nonneg h.1]
      simp
      omega
    · contradiction
  · contradiction

theorem restored (names : Names) (rates : Terms) (u : Ticks) (good : N3x.Valid u s.basket)
    (tolerance : s.tolerance ≤ 10000) :
    parse (values names rates s) = some ⟨names,rates,s⟩ := by
  have a := good.a.1
  have b := good.b.1
  have c := good.c.1
  simp only [values,parse,leg,← a,← b,← c,Int.toNat_natCast]
  split <;> first | rfl | omega

structure Access (n : Nat) where
  assetOps : Fin n → Bool
  readable : Asset → Bool

def tick (scale : Asset → Nat) (coin : Asset) := 10 ^ (28 - scale coin)

def ticks (scale : Asset → Nat) (a b c token : Asset) : Ticks :=
  ⟨tick scale a,tick scale b,tick scale c,tick scale token,
    by unfold tick; exact ⟨Nat.pow_pos (by decide),Nat.pow_pos (by decide),
      Nat.pow_pos (by decide),Nat.pow_pos (by decide)⟩⟩

def required (h : Hub n) (s : Book) (coin : Asset) :=
  totalAt h coin s.basket.a.custody s.basket.b.custody s.basket.c.custody

def hub (l : State n) (s : Book) (scale : Asset → Nat) (a b c token : Asset) (vault : Fin n) :
    Hub n :=
  let h : Hub n := ⟨ticks scale a b c token,a,b,c,token,vault,fun _ => 0⟩
  {h with surplus := fun coin => l.balance coin vault - required h s coin}

def config (ρ : Resolution n) (l : State n) (d : Data) := do
  let owner ← ρ.account d.names.owner
  let vault ← ρ.account d.names.vault
  let a ← ρ.asset d.names.usdt
  let b ← ρ.asset d.names.usdc
  let c ← ρ.asset d.names.kusd
  let token ← ρ.asset d.names.token
  guard (∀ asset ∈ [a,b,c,token], ρ.storage.scale asset ≤ 28)
  let h := hub l d.book ρ.storage.scale a b c token vault
  configure h owner d.terms.usdt d.terms.usdc d.terms.kusd d.terms.mint d.terms.redeem

def snapshot (ρ : Resolution n) (users : Directory) (t : Ticket) (access : Access n)
    (auth : Admit n) (l : State n) (d : Data) : Option (Snapshot n) := do
  let cfg ← config ρ l d
  let actor ← ρ.account (users t.key).account
  return ⟨cfg,⟨actor,true,access.assetOps actor,access.readable,auth⟩,d.book⟩

end SoraSwap.CodeC10HubBook
