/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorPool
import SoraSwap.FeeCases

/-! Synthetic global asset, no live authority. The vault and its
liquid backing start at 14. The beneficiary is the second account. -/
namespace SoraSwap.SponsorCases

open SponsorPolicy (Request Program Policy Rules resolve active)
open SponsorCapacity (Budget Cell Book Terms Window epoch)
open SponsorPayment (Host Store post)
open FeeCases (layout accept index)
open FeeLimits (Bill charges)
open SponsorAdmission (accepts)
open SigningFiles (Bytes)

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

def bill : Bill := ⟨[1],6,[1],3⟩
def limits := FeeDraft.recommend ⟨some ([2],7),some 10,[]⟩ bill
def user : Request := ⟨[2],7,[1],11,some 9,limits,[.call [3] [4] [5]]⟩
def rules : Rules := ⟨[],[.call [3] [4] [[5]]]⟩
def current : Program := ⟨.active,some 7,none,[]⟩
def policy : Policy := ⟨fun _ => some current,fun p _ => some (p,true,rules),
  fun _ _ => false,fun i => if i = 9 then some [2] else none,false,fun _ _ => none⟩
def budget : Budget := ⟨10,9,10,12,11,5⟩
def terms (b : Budget) : Terms :=
  ⟨fun a => a == [1],fun p v a => if p == [2] && v == 7 && a == [1] then some b else none⟩
def cell (vault blockUsed programUsed userUsed : Nat) : Cell :=
  ⟨vault,fun
    | .block _ => blockUsed
    | .program _ => programUsed
    | .user .. => userUsed⟩
def book (c : Cell) : Book :=
  fun p a => if p == [2] && a == [1] then c else cell 0 0 0 0
def opening : Store 2 :=
  ⟨book (cell 14 1 3 2),{FeeCases.before with
    supply := fun _ => 14
    balance := fun _ i => if i = 0 then 14 else 0}⟩
def host : Host 2 := ⟨layout,[0],accept,fun _ => policy,terms budget⟩

def evaluate (height : Nat) (b : Budget) (c : Cell) (gas nexus : Nat) :=
  let payment : Bill := ⟨[1],gas,[1],nexus⟩
  let q := {user with height, intent := FeeDraft.recommend limits payment}
  (epoch q b,accepts policy (terms b) q (book c) payment,
    (SponsorFlows.run (fun _ => policy) (terms b) q (book c) (charges payment)).isSome)

theorem eligible :
    resolve policy user = true ∧
    resolve policy {user with space := some 8} = false ∧
    resolve policy {user with intent := {limits with sponsor := none}} = false ∧
    resolve {policy with privateRoot := true} user = false ∧
    resolve policy {user with ops := [.call [3] [0] [5]]} = false ∧
    resolve policy {user with ops := [.call [3] [4] [6]]} = false ∧
    resolve policy {user with ops := []} = false := by
  decide +kernel

theorem activation :
    let g := {current with scheduled := some (8,10),leases := [some ⟨[2],7,11⟩]}
    active [2] 7 11 g = true ∧ active [2] 8 11 g = false ∧ active [2] 8 12 g = true ∧
    active [2] 7 11 {g with leases := [none]} = false ∧
    active [2] 8 12 {g with lifecycle := .closing} = false := by
  decide +kernel

theorem boundaries :
    evaluate 11 budget (cell 14 1 3 2) 6 3 = (1,true,true) ∧
    evaluate 10 budget (cell 13 1 3 2) 6 3 = (0,false,false) ∧
    evaluate 11 {budget with transaction := 8} (cell 14 1 3 2) 6 3 = (1,false,true) ∧
    evaluate 11 budget (cell 14 2 3 2) 6 3 = (1,false,false) ∧
    evaluate 11 budget (cell 14 1 4 2) 6 3 = (1,false,false) ∧
    evaluate 11 budget (cell 14 1 3 3) 6 3 = (1,false,false) := by
  decide +kernel

def snapshot (u : Store 2) :=
  let c := u.book [2] [1]
  [c.vault,c.spent (.block 11),c.spent (.program 1),c.spent (.user 1 [1]),
    c.spent (.user 1 [8]),u.ledger.balance (index [1]) 0,u.ledger.balance (index [1]) 1,
    u.ledger.supply (index [1])]

theorem end_to_end :
    (post host user opening bill).map snapshot = some [5,10,12,11,2,5,6,11] ∧
    (post {host with layout := {layout with receiver := 0}} user opening bill).map snapshot =
      some [5,10,12,11,2,11,0,11] := by
  decide +kernel

def denyBurn : Ledger.Admit 2 := fun _ op => match op.action with
  | .burn .. => false
  | _ => true

theorem abort :
    (post {host with authorize := denyBurn} user opening bill).isNone = true ∧
    (post {host with custody := [1]} user opening bill).isNone = true ∧
    (post {host with terms := {terms budget with globalAsset := fun _ => false}}
      user opening bill).isNone = true := by
  decide +kernel

end SoraSwap.SponsorCases
