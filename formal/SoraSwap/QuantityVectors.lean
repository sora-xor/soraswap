/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.QuantityAuthority
import SoraSwap.EventVectors

/-! Public synthetic native D7 projection and a distinct registration
example. Fixture plans test field correspondence only. The caller of
  the full verifier must select independent approvals. -/
namespace SoraSwap.QuantityVectors
open StateRoot (Bytes)
open QuantityFact (Balance Fact Grant)
open QuantitySource (Entry Statement Plan)
open Ledger (State Op)

set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def fixtures : List (String × String) := [
  ("d7.registration.network","69299bef1e45af8602bc5377e540d65a265adbb9ca1a63beba2e09bcce07f317"),
  ("d7.registration.aid","22222222222242228222222222222222"),
  ("d7.registration.header","162895ca60ad04f397cd67acca9fd913856ee5362762f8c9e39fd5fedffb62c7"),
  ("d7.registration.entry","36cb158117817f54229a370af2f38343a2aad512ffbbc43ad05018c45f2c49f7"),
  ("d7.registration.definition","0122012201220122012201220142012201820122012201220122012201220122"),
  ("d7.registration.incarnation","200e7104cb9a6a529254557555f99ff2709949e671e3c0184016a04c9bd6ca0067"),
  ("d7.registration.entry_hash","36cb158117817f54229a370af2f38343a2aad512ffbbc43ad05018c45f2c49f7"),
  ("d7.registration.ordinal","258"),
  ("d7.0.entry_hash","03170a2e7597b7b7e3d84c05391d139a62b157e78786d8c082f29dcf4c111315"),
  ("d7.0.route","010000002705040200000020e1ad20e70fbea3f5e9e2c5887941f2593c4e108aec2597b2a9bde0c9081f51c7"),
  ("d7.0.dataspace","080400000000000000"),
  ("d7.0.statement_index","0"),
  ("d7.0.slot","42000000"),
  ("d7.0.perm_root","4d776e601dad79d287c227c7274be6bb63d8d5df56a25a7f833e26eb99901171"),
  ("d7.0.tx_set_hash","6a8b4234487234c8d793e7588b947036c1888c59800b48b06874396231a2febf"),
  ("d7.0.effects_digest","739ca62b55c900ecec9ee33a7f5c318feeb57b58477f644465d077e5a26a38d5"),
  ("d7.0.0.authority_digest","85414690f93b9ca3d9514d709d5236b6b9d00c4d292d8dbd1bdea169315a8a41"),
  ("d7.0.0.authorization_context","9ee6dfb61a2fb903df487c401663825643bb825d41695e63df8af6162ab145a7"),
  ("d7.0.0.definition","0122012201220122012201220142012201820122012201220122012201220122"),
  ("d7.0.0.incarnation","200e7104cb9a6a529254557555f99ff2709949e671e3c0184016a04c9bd6ca0067"),
  ("d7.0.0.amount","0501000000070400000000"),
  ("d7.0.0.kind","transfer"),
  ("d7.0.0.source.id","3a32000000000000000401de214924ac6557115d4ef1c864d1f1340773d0cd68fd3348c2334015851595bcd0f27aaec79badfee398832fbd077b7b2001220122012201220122012201420122018201220122012201220122012201220400000000"),
  ("d7.0.0.source.before","05010000000a0400000000"),
  ("d7.0.0.source.after","0501000000030400000000"),
  ("d7.0.0.destination.id","3a320000000000000004014aa3535bc99fcc06a06401cde75084e76725d936216ffcb011e5bf08c23f2006c3d62956edd9d8cfc662b52497348ded2001220122012201220122012201420122018201220122012201220122012201220400000000"),
  ("d7.0.0.destination.before","04000000000400000000"),
  ("d7.0.0.destination.after","0501000000070400000000"),
  ("d7.1.entry_hash","ee155ace9c40292074cb6aff8c9ccdd273c81648ff1149ef36bcea6ebb8a3e25"),
  ("d7.1.route","010000002705040200000020e1ad20e70fbea3f5e9e2c5887941f2593c4e108aec2597b2a9bde0c9081f51c7"),
  ("d7.1.dataspace","080400000000000000"),
  ("d7.2.entry_hash","bb30a42c1e62f0afda5f0a4e8a562f7a13a24cea00ee81917b86b89e801314ab"),
  ("d7.2.route","010000002705040200000020e1ad20e70fbea3f5e9e2c5887941f2593c4e108aec2597b2a9bde0c9081f51c7"),
  ("d7.2.dataspace","080400000000000000"),
  ("d7.2.statement_index","1"),
  ("d7.2.slot","42000000"),
  ("d7.2.perm_root","4d776e601dad79d287c227c7274be6bb63d8d5df56a25a7f833e26eb99901171"),
  ("d7.2.tx_set_hash","6a8b4234487234c8d793e7588b947036c1888c59800b48b06874396231a2febf"),
  ("d7.2.effects_digest","376c29a5b356992db4032c6a49b40a815708a66f00882ac828941d80ecd7d7f3"),
  ("d7.2.0.authority_digest","85414690f93b9ca3d9514d709d5236b6b9d00c4d292d8dbd1bdea169315a8a41"),
  ("d7.2.0.authorization_context","c6e4e28ea3eb2d09b1914a3f626bea215e8e58c9cdd4bc6125bb94cfb75fb227"),
  ("d7.2.0.definition","0122012201220122012201220142012201820122012201220122012201220122"),
  ("d7.2.0.incarnation","200e7104cb9a6a529254557555f99ff2709949e671e3c0184016a04c9bd6ca0067"),
  ("d7.2.0.amount","0501000000020400000000"),
  ("d7.2.0.kind","transfer"),
  ("d7.2.0.source.id","3a320000000000000004014aa3535bc99fcc06a06401cde75084e76725d936216ffcb011e5bf08c23f2006c3d62956edd9d8cfc662b52497348ded2001220122012201220122012201420122018201220122012201220122012201220400000000"),
  ("d7.2.0.source.before","0501000000070400000000"),
  ("d7.2.0.source.after","0501000000050400000000"),
  ("d7.2.0.destination.id","3a320000000000000004014aa3535bc99fcc06a06401cde75084e76725d936216ffcb011e5bf08c23f2006c3d62956edd9d8cfc662b52497348ded2001220122012201220122012201420122018201220122012201220122012201220400000000"),
  ("d7.2.0.destination.before","0501000000050400000000"),
  ("d7.2.0.destination.after","0501000000070400000000"),
  ("d7.3.entry_hash","e88bd757ad5b9bedf372d8d3f0cf6c962a469db61a265f6418e1ffed86da29ed"),
  ("d7.3.route","010000002705040200000020e1ad20e70fbea3f5e9e2c5887941f2593c4e108aec2597b2a9bde0c9081f51c7"),
  ("d7.3.dataspace","080400000000000000"),
  ("d7.3.statement_index","2"),
  ("d7.3.slot","42000000"),
  ("d7.3.perm_root","4d776e601dad79d287c227c7274be6bb63d8d5df56a25a7f833e26eb99901171"),
  ("d7.3.tx_set_hash","6a8b4234487234c8d793e7588b947036c1888c59800b48b06874396231a2febf"),
  ("d7.3.effects_digest","7a5764a19575aa672562008764046cd2c27223217f9779d9b828de3f937642e5"),
  ("d7.3.0.authority_digest","85414690f93b9ca3d9514d709d5236b6b9d00c4d292d8dbd1bdea169315a8a41"),
  ("d7.3.0.authorization_context","c75a0f8575c993ccb34d8806b0ab78b417924cf90f342724fc4f1be9a827107d"),
  ("d7.3.0.definition","0122012201220122012201220142012201820122012201220122012201220122"),
  ("d7.3.0.incarnation","200e7104cb9a6a529254557555f99ff2709949e671e3c0184016a04c9bd6ca0067"),
  ("d7.3.0.amount","0501000000050400000000"),
  ("d7.3.0.kind","mint"),
  ("d7.3.0.balance.id","3a32000000000000000401de214924ac6557115d4ef1c864d1f1340773d0cd68fd3348c2334015851595bcd0f27aaec79badfee398832fbd077b7b2001220122012201220122012201420122018201220122012201220122012201220400000000"),
  ("d7.3.0.balance.before","0501000000030400000000"),
  ("d7.3.0.balance.after","0501000000080400000000"),
  ("d7.3.0.supply_before","05010000000a0400000000"),
  ("d7.3.0.supply_after","05010000000f0400000000"),
  ("d7.3.1.authority_digest","85414690f93b9ca3d9514d709d5236b6b9d00c4d292d8dbd1bdea169315a8a41"),
  ("d7.3.1.authorization_context","368baf746fbb8fc37b5461d5a2ccd453e63d6646192a4f67563210da6b4f98dd"),
  ("d7.3.1.definition","0122012201220122012201220142012201820122012201220122012201220122"),
  ("d7.3.1.incarnation","200e7104cb9a6a529254557555f99ff2709949e671e3c0184016a04c9bd6ca0067"),
  ("d7.3.1.amount","0501000000020400000000"),
  ("d7.3.1.kind","burn"),
  ("d7.3.1.balance.id","3a32000000000000000401de214924ac6557115d4ef1c864d1f1340773d0cd68fd3348c2334015851595bcd0f27aaec79badfee398832fbd077b7b2001220122012201220122012201420122018201220122012201220122012201220400000000"),
  ("d7.3.1.balance.before","0501000000080400000000"),
  ("d7.3.1.balance.after","0501000000060400000000"),
  ("d7.3.1.supply_before","05010000000f0400000000"),
  ("d7.3.1.supply_after","05010000000d0400000000")]

def authority := EventVectors.raw "32000000000000001400b507996ba748710dd618d455266376e368580e75528b603ed54327d69c1567e5f0c51f8ede8f1943878243878883c2be"

def field (k : String) := (fixtures.lookup ("d7." ++ k)).getD ""
def data (k : String) := EventVectors.raw (field k)
def number (k : String) := (field k).toList.foldl (fun n c => 10*n + (c.toNat - 48)) 0

def grant (k : String) : Grant :=
  ⟨data (k ++ ".authority_digest"),data (k ++ ".authorization_context")⟩

def leg (k : String) : Balance Bytes :=
  ⟨data (k ++ ".id"),data (k ++ ".before"),data (k ++ ".after")⟩

def row (k : String) (j : Nat) : Fact Bytes :=
  let name := k ++ "." ++ toString j
  let body := fun f => f (leg (name ++ ".balance")) (data (name ++ ".supply_before"))
    (data (name ++ ".supply_after"))
  let kind := field (name ++ ".kind")
  ⟨j,grant name,data (name ++ ".definition"),data (name ++ ".incarnation"),
    if kind ∈ ["transfer","mint","burn"] then data (name ++ ".amount") else [],
    if kind = "transfer" then .transfer (leg (name ++ ".source")) (leg (name ++ ".destination"))
    else if kind = "mint" then body QuantityFact.Change.mint else body QuantityFact.Change.burn⟩

def entry (i size : Nat) : Entry :=
  let k := toString i
  let leaf : Statement := ⟨number (k ++ ".statement_index"),
    ⟨number (k ++ ".slot"),data (k ++ ".perm_root"),data (k ++ ".tx_set_hash")⟩,
    data (k ++ ".effects_digest"),(List.range size).map (row k)⟩
  ⟨i,data (k ++ ".entry_hash"),⟨data (k ++ ".route"),data (k ++ ".dataspace")⟩,
    if size = 0 then none else some leaf⟩

def source := [entry 0 1,entry 1 0,entry 2 1,entry 3 2]
def network := data "registration.network"
def key := data "registration.definition"
def token := data "registration.incarnation"

def keys : KeyedAssets.Registry 2 :=
  ⟨fun _ i => if i = 0 then data "0.0.source.id" else data "0.0.destination.id",fun _ => key⟩

def table : KeyedImage.Extract := ⟨[],[(key,token)]⟩
def tokens : QuantityLifecycle.Tables := ⟨table,table⟩
def unit := 10^28
def state (a b : Nat) : State 2 :=
  ⟨fun _ => .unlimited,fun _ => (a+b)*unit,fun _ i => (if i = 0 then a else b)*unit⟩
def pay : Op 2 := ⟨0,.transfer 0 1 (7*unit)⟩
def selfPay : Op 2 := ⟨0,.transfer 1 1 (2*unit)⟩
def mint : Op 2 := ⟨0,.mint 0 (5*unit)⟩
def burn : Op 2 := ⟨0,.burn 0 (2*unit)⟩

def plan (i n : Nat) : Plan :=
  let e := entry i n
  ⟨e.route,e.statement.map Statement.roots,(List.range n).map fun j =>
    grant (toString i ++ "." ++ toString j),none,[]⟩

def test (s : State 2) (ops : List (Op 2)) (p : Plan) (e : Entry) :=
  QuantityTape.check network keys tokens p e (fun _ _ => true) s ops

theorem contractSubject :
    QuantityAuthority.digest authority = (grant "0.0").authority ∧
    (grant "0.0").authority = (grant "2.0").authority ∧
    (grant "0.0").authority = (grant "3.0").authority ∧
    (grant "0.0").authority = (grant "3.1").authority := by decide +kernel

theorem native :
    QuantitySource.complete source = true ∧
    test (state 10 0) [pay] (plan 0 1) (entry 0 1) = true ∧
    test (state 3 7) [selfPay] (plan 2 1) (entry 2 1) = true ∧
    test (state 3 7) [mint,burn] (plan 3 2) (entry 3 2) = true := by decide +kernel

theorem registration :
    QuantityLifecycle.aid key = data "registration.aid" ∧
    QuantityLifecycle.definition (data "registration.aid") = key ∧
    data "registration.entry" = data "registration.entry_hash" ∧
    QuantityLifecycle.derive network (data "registration.aid") (data "registration.header")
      (data "registration.entry") (number "registration.ordinal") = token := by decide +kernel

end SoraSwap.QuantityVectors
