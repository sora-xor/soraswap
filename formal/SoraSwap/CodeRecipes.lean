/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeInputs
import SoraSwap.CodeValues
import SoraSwap.AssetSignatures

/-!
Reviewed data dependencies for the remaining principal expressions in
the bridge, N3x hub, redemption market and vault manager. Numbers in
a goal are word PCs at the start of selection. Input indices start at
zero. Private result words retain the target, arity and every argument.
-/
namespace SoraSwap.CodeRecipes
open CodeFacts (Word)
open CodeValues (Presence)
open CodeCatalog (Place Card book)
open CodeInputs (remaining)
open AssetABI (Param)

structure Job where
  owner : String
  method : String
  root : Nat
  bytes : Nat
  params : List Param
  required : List Nat
  optional : List Nat
  deriving DecidableEq

def bridge := "bridge.sccp_bridge"
def hub := "n3x.n3x_hub"
def market := "rwa.market"
def manager := "vaults.manager"

def route : Param := ⟨"route",.name⟩
def amount : Param := ⟨"amount",.quantity⟩
def redemption : Param := ⟨"redemption_id",.name⟩
def vault : Param := ⟨"vault_id",.name⟩
def request : Param := ⟨"request_id",.name⟩
def shares : Param := ⟨"shares",.quantity⟩

def jobs : List Job := [
  ⟨bridge,"finalize_inbound",1676,176,
    [route,⟨"message_id",.name⟩,⟨"recipient",.account⟩,amount],[],[]⟩,
  ⟨bridge,"lock_to_remote",2263,176,
    [route,⟨"transfer",.name⟩,⟨"recipient",.name⟩,amount],[],[]⟩,
  ⟨bridge,"route_local_asset_value",4087,80,[route],[],[4109]⟩,
  ⟨hub,"burn_and_redeem",183,192,[⟨"n3x_amount",.quantity⟩],[],[]⟩,
  ⟨hub,"claim_fees",580,112,[⟨"recipient",.account⟩],[],[]⟩,
  ⟨hub,"deposit_and_mint",805,224,
    [⟨"usdt_in",.quantity⟩,⟨"usdc_in",.quantity⟩,⟨"kusd_in",.quantity⟩],[],[]⟩,
  ⟨market,"cancel_redemption",129,144,[redemption],[255,292],[207]⟩,
  ⟨market,"request_redemption",1219,176,[⟨"market_id",.name⟩,redemption,shares],[1404],[]⟩,
  ⟨market,"settle_redemption",2215,192,[redemption],[2457,2497,2537,2577],[2360]⟩,
  ⟨market,"redemption_market",681,64,[redemption],[],[734]⟩,
  ⟨manager,"claim_redeem",42,144,[request],[342,382],[270,306]⟩,
  ⟨manager,"deposit",765,144,[vault,amount],[811,847,883],[]⟩,
  ⟨manager,"request_redeem",2197,128,[vault,request,shares],[2377],[]⟩]

def Job.entry (j : Job) := j.root + (if j.bytes ≤ 128 then 1 else 2)
def Job.privateRead (j : Job) := j.root == 4087 || j.root == 681

/-- Parameters that the contract source gained after this image was compiled. -/
def added (j : Job) : List Param :=
  if j.root = 1219 then [⟨"min_payout",.quantity⟩] else []

def signatures (j : Job) :=
  j.privateRead || AssetSignatures.all.any fun s =>
    s.root == j.owner ++ "." ++ j.method && decide (s.params = j.params ++ added j)

def casesOf : List Nat → List Presence
  | [] => [[]]
  | i :: rest =>
    let more := casesOf rest
    more.map ((i,true) :: ·) ++ more.map ((i,false) :: ·)

def scenarios (j : Job) :=
  (casesOf j.optional).map fun extra => j.required.map (·,true) ++ extra

def missing (j : Job) := j.required.map fun pc => [(pc,false)]

def modes (j : Job) := scenarios j ++ missing j

def profile (j : Job) (found : Nat → Bool) :=
  match j.required.find? (fun pc => !found pc) with
  | some pc => [(pc,false)]
  | none => j.required.map (·,true) ++ j.optional.map fun pc => (pc,found pc)

theorem covered (ids : List Nat) (found : Nat → Bool) :
    ids.map (fun pc => (pc,found pc)) ∈ casesOf ids := by
  induction ids with
  | nil => exact List.mem_cons_self
  | cons i rest ih =>
    simp only [List.map_cons,casesOf,List.mem_append]
    cases found i
    · exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact Or.inl (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem classified (j : Job) (found : Nat → Bool) : profile j found ∈ modes j := by
  rw [modes,profile,List.mem_append]
  split
  · rename_i eq
    exact Or.inr (List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some eq,rfl⟩)
  · exact Or.inl (List.mem_map.mpr ⟨_,covered _ _,rfl⟩)

def indexed (schema key name : Nat) (arg : Word) :=
  Word.value schema (.path name (.encode key arg))

def one (target count slot : Nat) :=
  Word.result target count slot (.pair (.param 0) (.num 0))

def minted :=
  Word.result 2038 4 0 (.pair (.param 0) (.pair (.param 1) (.pair (.param 2) (.num 0))))

structure Goal where
  start : Nat
  terms : List (String × Place × Word)

def goals (j : Job) (marks : Presence) : List Goal :=
  let has := fun k => marks.lookup k == some true
  let id := Word.param 0
  match j.root with
  | 1676 => [⟨2001,[("recipient",.reg 9,.param 2),("local_asset",.reg 6,one 4087 1 0),
                     ("amount",.reg 8,.param 3)]⟩]
  | 2263 => [⟨2681,[("sender",.stack 24,.authority),("local_asset",.reg 4,one 4087 1 0),
                     ("amount",.reg 8,.param 3)]⟩]
  | 183 => [⟨251,[("n3x_amount",.stack 24,id)]⟩,
            ⟨276,[("usdt_out",.reg 9,one 2821 6 0)]⟩,
            ⟨315,[("usdc_out",.reg 8,one 2821 6 1)]⟩,
            ⟨354,[("kusd_out",.reg 7,one 2821 6 2)]⟩]
  | 580 => [⟨678,[("recipient",.reg 24,id),("usdt_amount",.reg 23,.value 3 (.lit 30))]⟩,
            ⟨717,[("recipient",.reg 24,id),("usdc_amount",.reg 9,.value 3 (.lit 31))]⟩,
            ⟨756,[("recipient",.reg 24,id),("kusd_amount",.reg 8,.value 3 (.lit 32))]⟩]
  | 805 => [⟨900,[("usdt_in",.reg 24,id)]⟩,⟨939,[("usdc_in",.reg 23,.param 1)]⟩,
            ⟨978,[("kusd_in",.reg 9,.param 2)]⟩,⟨1012,[("minted",.stack 24,minted)]⟩]
  | 129 => [⟨346,[("owner",.reg 8,if has 207 then indexed 3 1 13 id else .authority),
                    ("share_asset",.stack 24,indexed 15 1 14 id),
                    ("shares",.reg 4,indexed 17 1 16 id)]⟩]
  | 1219 => [⟨1559,[("share_asset",.stack 48,indexed 15 1 24 id),("shares",.stack 32,.param 2)]⟩]
  | 2215 => [⟨2606,[("owner",.stack 48,indexed 3 1 13 id),
                     ("nav_asset",.stack 56,indexed 15 1 25 (one 681 1 0)),
                     ("payout",.dereference 72 8,indexed 17 1 31 id)]⟩,
             ⟨2634,[("share_asset",.stack 64,indexed 15 1 14 id),
                     ("shares",.stack 24,if has 2360 then indexed 17 1 16 id else .lit 23)]⟩]
  | 42 =>
    let key := if has 270 then indexed 0 0 13 id else id
    [⟨409,[("custody_account",.load 3 8,indexed 8 0 18 key),
           ("underlying_asset",.reg 5,indexed 17 0 16 key),
           ("shares",.stack 32,if has 306 then indexed 15 0 14 id else .lit 24)]⟩]
  | 765 => [⟨927,[("custody_account",.reg 4,indexed 8 0 18 id),
                   ("underlying_asset",.reg 8,indexed 17 0 16 id),("amount",.stack 24,.param 1)]⟩,
            ⟨952,[("share_asset",.reg 6,indexed 17 0 32 id),("amount",.stack 24,.param 1)]⟩]
  | 2197 => [⟨2404,[("share_asset",.load 5 8,indexed 17 0 32 id),("shares",.reg 9,.param 2)]⟩]
  | _ => []

def returned (j : Job) (marks : Presence) : Option (Nat × Word) :=
  let has := fun k => marks.lookup k == some true
  match j.root with
  | 4087 => some (4147,if has 4109 then indexed 31 3 57 (.param 0) else .value 31 (.lit 45))
  | 681 => some (766,if has 734 then indexed 1 1 30 (.param 0) else .param 0)
  | _ => none

def Goal.slots (g : Goal) := g.terms.map fun a => (a.1,a.2.1)
def Goal.key (g : Goal) (owner : String) := (owner,g.start,g.slots)
def accepts (j : Job) (c : Card) (g : Goal) :=
  c.owner = j.owner ∧ CodeOrigin.start c = g.start ∧ remaining c = g.slots

def included (c : Card) :=
  [bridge,hub,market,manager].contains c.owner && !(remaining c).isEmpty

def projected := book.filter included

def layout (j : Job) (m : Presence) := (goals j m).map (·.key j.owner)

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem census :
    projected.length = 21 ∧ (projected.flatMap remaining).length = 40 ∧
    projected.map (fun c => (c.owner,CodeOrigin.start c,remaining c)) =
      jobs.flatMap (fun j => layout j []) ∧
    (jobs.all signatures) = true ∧
    (jobs.all fun j => (modes j).all fun m => decide (layout j m = layout j [])) = true ∧
    (jobs.flatMap scenarios).length = 20 ∧ (jobs.flatMap missing).length = 13 := by
  decide +kernel

end SoraSwap.CodeRecipes
