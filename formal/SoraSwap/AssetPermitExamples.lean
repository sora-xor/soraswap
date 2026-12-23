/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.AssetPermit
import SoraSwap.AssetSignatures

/-!
Actual parameter signatures with synthetic HTTP requests and local approval
records. Names stand in for resolved identifiers. Quotes are independent
inputs. These examples cover permit selection and instantiation only.
-/
namespace SoraSwap.AssetPermitExamples

open AssetPermit (Approval permits)
open AssetInstruction (Instruction Resolution)
open AssetPayload (Fields)
open AssetABI (Param)
open CanonicalRequest (Request)

def network : CanonicalRequest.Bytes := List.replicate 32 7

def users : MultiSigner.Directory := fun _ => ⟨"alice",some⟩

def resolve : Resolution 3 where
  account s := match s with
    | "alice" => some 0
    | "treasury" => some 2
    | "vault" => some 1
    | _ => none
  asset s := match s with
    | "base" => some 10
    | "sale" => some 20
    | "share" => some 30
    | "quote" => some 11
    | _ => none
  storage :=
    { imported := fun addr target =>
        if addr = "dlmm.dlmm_router" ∧ target = "dlmm.dlmm_pool" then some "pool-A" else none
      accountAt := fun addr key => match addr,key with
        | "cover.policy_manager","CoverAccount"
        | "launchpad.sale_factory","FactoryAccount"
        | "batch_amm.epoch_auction","AuctionContractId"
        | "n3x.n3x_hub","VaultAccount"
        | "dlmm.dlmm_pool","VaultAccount"
        | "pool-A","VaultAccount" => some 1
        | "dlmm.dlmm_router","RouterContractAccount" => some 2
        | _,_ => none
      assetAt := fun addr key => match addr,key with
        | "n3x.n3x_hub","UsdtAsset"
        | "dlmm.dlmm_pool","BaseAsset"
        | "pool-A","BaseAsset"
        | "dlmm.dlmm_router","BaseAsset"
        | "cover.policy_manager","CoverSettlementAsset" => some 10
        | "n3x.n3x_hub","UsdcAsset"
        | "dlmm.dlmm_pool","QuoteAsset"
        | "pool-A","QuoteAsset"
        | "dlmm.dlmm_router","QuoteAsset" => some 11
        | "n3x.n3x_hub","KusdAsset" => some 12
        | "n3x.n3x_hub","N3xAsset" => some 13
        | "batch_amm.epoch_auction","AuctionQuoteAsset" => some 11
        | "batch_amm.epoch_auction","AuctionBaseAsset" => some 12
        | _,_ => none
      subject := fun addr => if addr = "dlmm.dlmm_router" then some 2 else none
      mapAt := fun addr field key => match addr,field,key with
        | "vaults.manager","VaultUnderlyingAsset",.name "pool" => some (some (.asset "base"))
        | "vaults.manager","VaultShareAsset",.name "pool" => some (some (.asset "share"))
        | "vaults.manager","VaultCustodyAccount",.name "pool" => some (some (.account "vault"))
        | _,_,_ => none
      observed := fun _ _ _ _ => none
      scale := fun _ => 28
      amountAt := fun _ addr field key i => match addr,field,key,i with
        | "batch_amm.epoch_auction","OrderAmount",.name "order",0 => some (some (.quantity 7))
        | _,_,_,_ => none }

def fields (address method : String) (payload : Option String) : Submission.Fields
  | "authority" => some "alice"
  | "contract_address" => some address
  | "entrypoint" => some method
  | "payload" => payload
  | "signature_b64" => some "fixture"
  | _ => none

def request (address method : String) (payload : Option String) : Request :=
  ⟨network,Submission.post,Submission.callPath,[],BodyCodec.encode (fields address method payload),
   1,[110]⟩

theorem body (address method : String) (payload : Option String)
    (framed : ∀ s, payload = some s → BodyCodec.framed s) :
    BodyCodec.decode (request address method payload).body = fields address method payload := by
  apply BodyCodec.round_trip
  intro key s seen
  unfold fields at seen
  split at seen
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · exact ⟨by decide,fun _ => framed s seen⟩
  · exact ⟨by decide,by intro h; contradiction⟩
  · contradiction

def approve (address method : String) (params : List Param) (args : Fields)
    (lines : List (Instruction 3)) : Approval 3 :=
  ⟨⟨0,request address method (AssetPayload.encode args),address,address,method,
    ⟨address ++ "." ++ method,params⟩,args⟩,lines⟩

def check (book : List (Approval 3)) :=
  permits network users AssetSignatures.all resolve book

def run (a : Approval 3) := check [a] a.ticket.key a.ticket.request

theorem singleton (a : Approval 3) :
    run a = AssetPermit.compile network users AssetSignatures.all resolve a := by
  simp [run,check,permits,AssetPermit.matchesRequest]

/-- Reuse the proved HTTP and payload inverses. Reduce just the schema,
    field values and instruction lines for each fixture. -/
theorem instantiate (address method : String) (params : List Param) (args : Fields)
    (lines : List (Instruction 3))
    (mem : (⟨address ++ "." ++ method,params⟩ : AssetABI.Signature) ∈ AssetSignatures.all)
    (keys : (params.map Param.key).all (fun k => decide (':' ∉ BodyCodec.quote k)) = true)
    (shape : (args.map Prod.fst).isPerm (params.map Param.key) = true) :
    run (approve address method params args lines) =
      (AssetValues.decode args params).bind fun vs =>
        lines.mapM (AssetInstruction.issue resolve "alice" vs) := by
  let a := approve address method params args lines
  have outer : a.ticket.fields = fields address method (AssetPayload.encode args) :=
    body _ _ _ (fun _ => AssetPayload.framed)
  have valid : a.ticket.check network users AssetSignatures.all = true := by
    apply AssetIntent.check_iff.mpr
    refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,rfl,rfl,mem,?_⟩
    all_goals rw [outer]
    all_goals try rfl
    apply (AssetPayload.read_iff ?_).mpr
    · exact ⟨List.isPerm_iff.mp shape,rfl⟩
    · exact fun k h => of_decide_eq_true (List.all_eq_true.mp keys k h)
  change run a = _
  rw [singleton,AssetPermit.compile,valid]
  rfl

def swapIn : Instruction 3 :=
  .transfer (.param "input_asset") .authority (.fixed 1) (.param "amount_in")

def swapOut : Instruction 3 :=
  .transfer (.fixed 11) (.fixed 1) .authority (.quoted (2 * 10^28))

/-- Resolve the reordered payload by name. This approval is for a full
    fill. The pool also permits partial fills, in which case the debit
    must be quoted from the amount actually used. -/
def swap (asset amount : String) (lines : List (Instruction 3) := [swapIn,swapOut]) : Approval 3 :=
  approve "dlmm.dlmm_pool" "swap_exact_in"
    [⟨"input_asset",.asset⟩,⟨"amount_in",.quantity⟩,⟨"min_out",.quantity⟩]
    [("min_out","1.9"),("amount_in",amount),("input_asset",asset)] lines

theorem swap_order :
    run (swap "base" "1.25") =
      some [⟨10,.transfer 0 1 (125 * 10^26)⟩,⟨11,.transfer 1 0 (2 * 10^28)⟩] := by
  unfold swap
  rw [instantiate] <;> decide +kernel

/-- An unresolved identifier, a missing field or a wrong kind in the
    second line prevents issuing even the otherwise valid first line. -/
theorem unresolved :
    run (swap "unknown" "1.25") = none ∧
    run (swap "base" "1.25" [swapIn,
      .transfer (.fixed 11) (.fixed 1) .authority (.param "amount_out")]) = none ∧
    run (swap "base" "1.25" [swapIn,
      .transfer (.fixed 11) (.fixed 1) .authority (.param "input_asset")]) = none ∧
    run (swap "base" "1.25" [swapIn,
      .transfer (.param "min_out") (.fixed 1) .authority (.quoted 1)]) = none := by
  unfold swap
  repeat' apply And.intro
  all_goals rw [instantiate] <;> decide +kernel

/-- Asset 30 stands for the selected vault's share. Redeeming a single
    unit here needs scale 28 on both the share and the underlying. -/
def redeem : Approval 3 :=
  approve "vaults.manager" "request_redeem"
    [⟨"vault_id",.name⟩,⟨"request_id",.name⟩,⟨"shares",.quantity⟩]
    [("vault_id","pool"),("request_id","r"),("shares","0.0000000000000000000000000001")]
    [.burn (.fixed 30) .authority (.param "shares")]

theorem burn : run redeem = some [⟨30,.burn 0 1⟩] := by
  unfold redeem
  rw [instantiate] <;> decide +kernel

/-- Account 1 is the factory. The treasury quote of one token is the
    residual after setting aside six for claims and three for seeding. -/
def sale : Approval 3 :=
  approve "launchpad.sale_factory" "create_token_sale"
    [⟨"sale",.name⟩,⟨"owning_domain",.domain⟩,⟨"sale_asset",.asset⟩,⟨"payment_asset",.asset⟩,
     ⟨"treasury",.account⟩,⟨"initial_supply",.quantity⟩,⟨"claim_inventory",.quantity⟩,
     ⟨"seed_inventory",.quantity⟩,⟨"unit_price",.decimal⟩,⟨"soft_cap",.quantity⟩,
     ⟨"hard_cap",.quantity⟩,⟨"claim_start_slot",.integer⟩,⟨"claim_end_slot",.integer⟩]
    [("sale","example"),("owning_domain","test"),("sale_asset","sale"),("payment_asset","base"),
     ("treasury","treasury"),("initial_supply","10"),("claim_inventory","6"),
     ("seed_inventory","3"),("unit_price","1.25"),("soft_cap","1"),
     ("hard_cap","5"),("claim_start_slot","10"),("claim_end_slot","20")]
    [.register (.param "sale_asset"),
     .mint (.param "sale_asset") (.fixed 1) (.param "initial_supply"),
     .transfer (.param "sale_asset") (.fixed 1) (.param "treasury") (.quoted (10^28))]

theorem issuance :
    run sale = some [⟨20,.registerOnce⟩,⟨20,.mint 1 (10 * 10^28)⟩,⟨20,.transfer 1 2 (10^28)⟩] := by
  unfold sale
  rw [instantiate] <;> decide +kernel

def fund (amount : String) : Approval 3 :=
  approve "cover.policy_manager" "fund_reserve" [⟨"amount",.quantity⟩] [("amount",amount)]
    [.transfer (.fixed 10) .authority (.fixed 1) (.param "amount")]

theorem canonical :
    (fund "1").ticket.fields "payload" = some "{\"amount\":\"1\"}" ∧
    run (fund "1") = some [⟨10,.transfer 0 1 (10^28)⟩] ∧
    run (fund "1.0") = none ∧ run (fund "-1") = none := by
  constructor
  · unfold AssetIntent.Ticket.fields fund approve
    dsimp only
    rw [body _ _ _ (fun _ => AssetPayload.framed)]
    decide +kernel
  · unfold fund
    repeat' apply And.intro
    all_goals rw [instantiate] <;> decide +kernel

theorem duplicate :
    check [fund "1",sale,fund "1"] 0 (fund "1").ticket.request = none :=
  AssetPermit.ambiguous (a := fund "1") (b := fund "1") (l := []) (m := [sale]) (z := [])
    rfl (decide_eq_true ⟨rfl,rfl⟩) (decide_eq_true ⟨rfl,rfl⟩)

private theorem badPayload (a : Approval 3) (raw : Option String)
    (decoded : a.ticket.fields "payload" = raw)
    (bad : AssetPayload.read a.ticket.signature raw ≠ some a.ticket.args) : run a = none := by
  rw [singleton,AssetPermit.compile]
  apply ite_eq_right
  intro ok
  apply bad
  rw [← decoded]
  exact (AssetIntent.check_iff.mp ok).read

/-- A JSON number is a different leaf from the required numeric string,
    even when the ticket points to the request carrying that number. -/
theorem unquoted :
    let a := fund "1"
    let r := request "cover.policy_manager" "fund_reserve" (some "{\"amount\":1}")
    run {a with ticket := {a.ticket with request := r}} = none := by
  dsimp only
  apply badPayload _ (some "{\"amount\":1}")
  · exact congrFun (body "cover.policy_manager" "fund_reserve" (some "{\"amount\":1}")
      (by intro s eq; cases eq; decide +kernel)) "payload"
  · decide +kernel

/-- Both quantities are canonical. Approval of the original request
    cannot select a request carrying the other amount. -/
theorem changed :
    (fund "1").ticket.request.body ≠ (fund "2").ticket.request.body ∧
    check [fund "1"] 0 (fund "2").ticket.request = none ∧
    run (fund "2") = some [⟨10,.transfer 0 1 (2 * 10^28)⟩] := by
  have different : (fund "1").ticket.request.body ≠ (fund "2").ticket.request.body := by
    intro same
    have other := canonical.1
    unfold AssetIntent.Ticket.fields at other
    rw [same] at other
    unfold fund approve at other
    dsimp only at other
    rw [body _ _ _ (fun _ => AssetPayload.framed)] at other
    exact (by decide +kernel : fields "cover.policy_manager" "fund_reserve"
      (AssetPayload.encode [("amount","2")]) "payload" ≠ some "{\"amount\":\"1\"}") other
  have wrong : (fund "1").ticket.request ≠ (fund "2").ticket.request :=
    fun h => different (congrArg Request.body h)
  refine ⟨different,?_,?_⟩
  · simp [check,permits,AssetPermit.matchesRequest,wrong]
  · unfold fund
    rw [instantiate] <;> decide +kernel

theorem signed_change (sha : CanonicalRequest.Bytes → CanonicalRequest.Bytes)
    (same : CanonicalRequest.signed sha (fund "1").ticket.request =
      CanonicalRequest.signed sha (fund "2").ticket.request) :
    (fund "1").ticket.request.body ≠ (fund "2").ticket.request.body ∧
    sha (fund "1").ticket.request.body = sha (fund "2").ticket.request.body := by
  have valid (n : String) : CanonicalRequest.Valid (fund n).ticket.request := by
    refine ⟨rfl,?_,?_⟩
    · change (10 : UInt8) ∉ Submission.callPath
      decide +kernel
    · change ∀ b ∈ ([110] : List UInt8), 33 ≤ b.toNat ∧ b.toNat ≤ 126
      simp
  exact ⟨changed.1,((CanonicalRequest.signed_iff (valid "1") (valid "2") sha).mp same).2.2.2.2.1⟩

end SoraSwap.AssetPermitExamples
