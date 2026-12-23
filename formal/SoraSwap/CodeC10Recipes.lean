/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Catalog
import SoraSwap.CodeC10Origin
import SoraSwap.CodeRecipes

/-!
Incoming locations for every non-context and non-scalar argument at the
21 C10 writes in these activations. Parameters are zero-based. The user
in each n3x mint and redemption is the authority. Private result words
retain the exact target, return count, slot and input vector.
-/
namespace SoraSwap.CodeC10Recipes
open CodeRecipes (Job Goal bridge hub market manager route amount redemption vault request
  shares indexed one scenarios missing modes profile)
open CodeFacts (Word)
open CodeValues (Presence)
open CodeCatalog (Card)
open CodeDelivery (residual)
open CodeC10Catalog (book)

def jobs : List Job := [
  ⟨bridge,"finalize_inbound",1616,176,
    [route,⟨"message_id",.name⟩,⟨"recipient",.account⟩,amount],[],[]⟩,
  ⟨bridge,"lock_to_remote",2150,176,
    [route,⟨"transfer",.name⟩,⟨"recipient",.name⟩,amount],[],[]⟩,
  ⟨bridge,"route_local_asset_value",3880,80,[route],[],[3902]⟩,
  ⟨hub,"burn_and_redeem",234,192,[⟨"n3x_amount",.quantity⟩],[],[]⟩,
  ⟨hub,"claim_fees",616,112,[⟨"recipient",.account⟩],[],[]⟩,
  ⟨hub,"deposit_and_mint",838,224,
    [⟨"usdt_in",.quantity⟩,⟨"usdc_in",.quantity⟩,⟨"kusd_in",.quantity⟩],[],[]⟩,
  ⟨market,"cancel_redemption",127,144,[redemption],[242,277],[196]⟩,
  ⟨market,"request_redemption",1179,192,[⟨"market_id",.name⟩,redemption,shares,⟨"min_payout",.quantity⟩],[1332],[]⟩,
  ⟨market,"settle_redemption",2062,192,[redemption],[2261,2296,2331,2366],[2181]⟩,
  ⟨market,"redemption_market",657,64,[redemption],[],[710]⟩,
  ⟨manager,"claim_redeem",42,144,[request],[305,340],[243,274]⟩,
  ⟨manager,"deposit",700,160,[vault,amount],[744,779,814],[]⟩,
  ⟨manager,"request_redeem",2169,128,[vault,request,shares],[2343],[]⟩]

def entry (j : Job) := j.root + 1

def privateRead (j : Job) :=
  (j.owner == bridge && j.method == "route_local_asset_value" && j.root == 3880) ||
  (j.owner == market && j.method == "redemption_market" && j.root == 657)

def signatures (j : Job) :=
  privateRead j || AssetSignatures.all.any fun s =>
    s.root == j.owner ++ "." ++ j.method && decide (s.params = j.params)

def minted :=
  Word.result 1964 4 0 (.pair (.param 0) (.pair (.param 1) (.pair (.param 2) (.num 0))))

def goals (j : Job) (marks : Presence) : List Goal :=
  let has := fun k => marks.lookup k == some true
  let id := Word.param 0
  match j.root with
  | 1616 => [⟨1890,[("recipient",.reg 9,.param 2),("local_asset",.reg 6,one 3880 1 0),
                     ("amount",.reg 8,.param 3)]⟩]
  | 2150 => [⟨2519,[("sender",.stack 24,.authority),("local_asset",.reg 4,one 3880 1 0),
                     ("amount",.reg 8,.param 3)]⟩]
  | 234 => [⟨291,[("user",.reg 23,.authority),("n3x_amount",.stack 24,id)]⟩,
            ⟨315,[("user",.reg 23,.authority),("usdt_out",.reg 9,one 2651 6 0)]⟩,
            ⟨353,[("user",.reg 23,.authority),("usdc_out",.reg 8,one 2651 6 1)]⟩,
            ⟨391,[("user",.reg 23,.authority),("kusd_out",.reg 7,one 2651 6 2)]⟩]
  | 616 => [⟨713,[("recipient",.reg 24,id),("usdt_amount",.reg 23,.value 3 (.lit 25))]⟩,
            ⟨751,[("recipient",.reg 24,id),("usdc_amount",.reg 9,.value 3 (.lit 26))]⟩,
            ⟨789,[("recipient",.reg 24,id),("kusd_amount",.reg 8,.value 3 (.lit 27))]⟩]
  | 838 => [⟨934,[("user",.reg 8,.authority),("usdt_in",.reg 24,id)]⟩,⟨972,[("user",.reg 8,.authority),("usdc_in",.reg 23,.param 1)]⟩,
            ⟨1010,[("user",.reg 8,.authority),("kusd_in",.reg 9,.param 2)]⟩,⟨1044,[("user",.reg 8,.authority),("minted",.stack 24,minted)]⟩]
  | 127 => [⟨323,[("owner",.reg 8,if has 196 then indexed 3 1 8 id else .authority),
                    ("share_asset",.stack 24,indexed 10 1 9 id),
                    ("shares",.reg 4,indexed 12 1 11 id)]⟩]
  | 1179 => [⟨1483,[("share_asset",.stack 56,indexed 10 1 18 id),("shares",.stack 32,.param 2)]⟩]
  | 2062 => [⟨2393,[("owner",.stack 48,indexed 3 1 8 id),
                     ("nav_asset",.stack 56,indexed 10 1 19 (one 657 1 0)),
                     ("payout",.dereference 72 8,indexed 12 1 25 id)]⟩,
             ⟨2421,[("share_asset",.stack 64,indexed 10 1 9 id),
                     ("shares",.stack 24,if has 2181 then indexed 12 1 11 id else .lit 17)]⟩]
  | 42 =>
    let key := if has 243 then indexed 0 0 10 id else id
    [⟨365,[("custody_account",.load 3 8,indexed 5 0 15 key),
           ("underlying_asset",.reg 5,indexed 14 0 13 key),
           ("shares",.stack 32,if has 274 then indexed 12 0 11 id else .lit 20)]⟩]
  | 700 => [⟨919,[("custody_account",.reg 4,indexed 5 0 15 id),
                   ("underlying_asset",.reg 8,indexed 14 0 13 id),("amount",.stack 32,.param 1)]⟩,
            ⟨944,[("share_asset",.reg 6,indexed 14 0 27 id),("amount",.stack 32,.param 1)]⟩]
  | 2169 => [⟨2368,[("share_asset",.load 5 8,indexed 14 0 27 id),("shares",.reg 9,.param 2)]⟩]
  | _ => []

def returned (j : Job) (marks : Presence) : Option (Nat × Word) :=
  let has := fun k => marks.lookup k == some true
  match j.root with
  | 3880 => some (3938,if has 3902 then indexed 23 1 45 (.param 0) else .value 23 (.lit 34))
  | 657 => some (740,if has 710 then indexed 1 1 24 (.param 0) else .param 0)
  | _ => none

def included (c : Card) :=
  [bridge,hub,market,manager].contains c.owner && c.method != "move_asset_if_needed"

def projected := book.filter included

def layout (j : Job) (m : Presence) := (goals j m).map (·.key j.owner)

set_option maxRecDepth 32768
set_option maxHeartbeats 30000000

theorem census :
    projected.length = 21 ∧ (projected.flatMap residual).length = 48 ∧
    projected.map (fun c => (c.owner,CodeC10Origin.start c,residual c)) =
      jobs.flatMap (fun j => layout j []) ∧
    (jobs.all signatures) = true ∧
    (jobs.all fun j => (modes j).all fun m => decide (layout j m = layout j [])) = true ∧
    (jobs.flatMap scenarios).length = 20 ∧ (jobs.flatMap missing).length = 13 := by
  decide +kernel

end SoraSwap.CodeC10Recipes
