#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
"""Check the reviewed Lean and Rust definitions for native quantity arithmetic.

The correspondence assumes canonical inputs, resolved keys and the same
starting balances after fee settlement or projection. The selected Rust
prechecks also enforce controls outside the principal ledger model.
"""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import tempfile

from check_exact_pips import ROOT, functions, single

REVIEWED = {
    "focus": "b072bab36b89499def145b59ace1705eec2436a979dabd0684b03194a37e2751",
    "inspection": "714c30f2d81f2e47af398c4b929d1374326032b61ff041183e79f8234cb43ec8",
    "compact": "734328449bb2a52e7eb94de6098e1a5784927b5a116a357c4ba18f106c1d2a18",
    "routes": "485afdc7eb485cf0a43fcc575f5b85663988088a0e7705bba83a592505e3535d",
    "native_path": "8deb626a60973985ed90da86f1f9da221fd71d192fa053861a41b07c02d0bf05",
    "stored": "96c58f740cbb19fdfd77507ebeac3199515cc1b43a2134b9632211f16f506bdb",
    "storage": "17e6a301ebe4fb635172ccd273588317fd508e725e33a29af1f16ac45772c4ae",
    "physical": "9829b9d4eeb54d9f9829f754198d6fbe0bc79b363b9f8b859d27d4f3790ad703",
    "restart": "c12bb7e3e98e8e1d7207e8e3746cab4c67985b9191507fab4b85f9c12999d6d4",
    "read_set": "a4cf0221569a37ebea4b05765b2e15971202959b6104855d5d78b69bcf4d8d08",
    "input": "db775394d2f2bd0763588e30201c94db3b84b6c0869e2945a8f35127f86aef70",
    "disclosure": "e9bdf680a61b327518dfd18e9ceb1a338e3dd504c32a474201bace6ea6b6df21",
    "disclosure_example": "20e4c33319733f5d5622fdc576168d0a9a6f3884aed105e85f007e903d1f5b22",
    "segments": "a4f18d333661729d47bc7556f4228dda8544c2d336397360b1483378455ea9f6",
    "posting": "230b43ca63348b1accbe3d5590b8257ab67803d824a2b93d8a8e567985a6ba39",
    "effect_check": "17195ac6e86f5d68823d227549b439949b0a4023b224d0e905673c1dd4e9c6a8",
    "realization": "590791809216fd06b7a809d21d1410a7383cda4eaa1b3e0328db870a24eddfbe",
    "handler_receipt": "010f24810e09e52a36658e4cc5564ad04f86adc93556e1f1275f477ce0ded189",
    "handler_fee": "28db4de5afb0a40cde981cc599809133136576367c63959533e865c7c3a4a84e",
    "issuance": "75b9cc807226bbd1867e77c56a62269f37929e41664a3c42dd4809498cb7dbc5",
    "auxiliary": "5fdb11edf77276f7e515b7641042fef977967834a632381f3ebd4f43a449fd1f",
    "exact": "b48a1979c811816451cf4993895eb33181beb69ed1f0285f21faeb46c2c2243f",
    "actors": "57446821d9812a36bbb1cbcd36d5af13976a11d4eb234ce4396c86578507d9b7",
    "mint_frame": "1701f46e58ca76840fb746e510bb9bdb98aff40fcd6739080e9901423325798f",
    "registration": "3bc5885d288ba7eeee879dbfa67312dcc48dd727f0ab1e6a173be2f66f883885",
    "program": "57d42fcb685098bbabf70e09d0f6ce15dbf1663c90e3b005b101bf071319d0b9",
    "budget": "582569065e99651ed852df516791ceb1510c95eedbb23486f9c3acf6da9cb483",
    "commit": "0a2f248cde34753b7856a04520598b39b0606805a7f532650c76f0f4dbabf30a",
    "program_example": "254d0dd17306a664afa2907b6e472c49f7e7f825fd243e17fbf0ce22f39551a3",
    "policy": "ac1854514f6b0499bb600e51129efe1ef32785e3884b59a3bc70e0f83ae0aff6",
    "policy_example": "e5abdf684c7712ca04f55dafc3a4d23152bfee4cc0b535d9f21b3789d7166412",
    "sale": "d908609162edf5d58b08a2373fc07e2aef04ce999c18408d80ca8e12918c1956",
    "mint_cache_start": "90f49a52873baa6e8580d9cd2ebb4c6d16fcb4bc3538d31d66364f669c8cfef3",
    "direct": "6efdb449cd402f74311eb0427cfa9416f39f14f9f0c1d8a4142c5aed38bdbb0c",
    "direct_example": "120e3b16e743333dc13d67f5d6df2d9cc314fd24b19fa16d8ef80511f4e05546",
    "admissions": "d7b813a1a0d80438872d1b16f55f1aef620160454d035d06b1cb1641782b3f85",
    "effect_privacy": "2611860f0e07b0a893197237425e966fecf37b60f6b0e685c3ea0cede0731ef1",
    "signed_check": "f32c10559ae7d97a3ed951d6ac1c69663a37099754c9b8c9a9f490e10b7fdbcf",
    "payment": "5cd5f1c13950d0ec9b9fe2dfbdc1f3ab048f97bd2bea49b201b14cd19d2f469d",
    "rules": "c65bb24e30b072e64ff95281bce94821356121a9d59734daee9c8d934a583c44",
    "ownership": "84eed93cbc7d25733bfd70ab8b9b45b88b2f11ab711fb14681946a5f899f2671",
    "spending": "0372d73646c8ead9256295bef838a52eac6fe0937d45c702074a836976efae86",
    "permits": "6c63eb016a8f9b5dfac168ce6af8cc2f8cb1b8382967369ef301ebd25b585b26",
    "wallet": "ff1902b226fefd9d69f3bbc38e84040c7111161996f8558e7cdef29dfd69cdf5",
    "occurrence": "8f7c2ef198dea1fab7e16cbb236efdb3818098d76cd0534e01e34f32a2c54293",
    "scale": "6474e1e9eaee3d63a7d1377361e2df3dc299697b3946b81d355ef4246f0c2338",
    "bridge": "7fecf8ef7b8ccc78287aea79fafddd2a02c5fcaf53abd559033f284795f02834",
    "model": "6d8d74e8e6f5e9e87b35a91ac1a71e6b1e8b75cdfbb7f117197cf97bec762289",
    "ledger": "57c22efc057ffe439b97b2dcb01553d03d0521a75abf949386c7e1983018a530",
    "events": "7ada831818da7ab79d3b135da1b8946f7ea1be340a202e41de90fb886682e451",
    "domain": "227a2f1b534205b580be59a15e2c41a25ef8a67fa61a8d35d915c7e29df94bef",
    "arithmetic": "48630d6e5885e9b0c3f2bcaa7744c6dc8e57beb763b81c33a9a67d47ac20bcb1",
    "small": "b31074298adf9c84bb3e5ee468077cdad578e331c034e82febcf91fc2b6bf9dc",
    "wide": "a25fb35502518fe9c792eade523b21467fbc5f27da257303357e964026f25c2c",
    "integer": "3eef28ba61edfe95f8b0d97dfc7c6213efda40dd59f815eb13c0fbc55ca2f035",
    "prechecks": "dfe27baa2b2a1f008e1e0e79cd9f89cd23a02c389382a3c853826395a4696014",
}


def sources(iroha: Path) -> dict[str, str]:
    core = iroha / "formal/lean/Iroha/Core"
    rust = iroha / "crates/iroha_core/src"
    primitives = iroha / "crates/iroha_primitives/src"
    return {
        "scale": (ROOT / "formal/SoraSwap/LedgerScale.lean").read_text(),
        "quantities": (ROOT / "formal/NativeQuantities.lean").read_text(),
        "bridge": (ROOT / "formal/NativeScale.lean").read_text(),
        "wallet": (ROOT / "formal/NativeWallet.lean").read_text(),
        "occurrence": (ROOT / "formal/NativeOccurrence.lean").read_text(),
        "spending": (ROOT / "formal/NativeSpending.lean").read_text(),
        "delivery": (ROOT / "formal/NativeOwnerDelivery.lean").read_text(),
        "payment": (ROOT / "formal/NativeOwnerPayment.lean").read_text(),
        "rules": (ROOT / "formal/NativeOwnerRules.lean").read_text(),
        "ownership": (ROOT / "formal/NativeOwnership.lean").read_text(),
        "native": (ROOT / "formal/NativeLedger.lean").read_text(),
        "effects": (ROOT / "formal/NativeEffects.lean").read_text(),
        "segments": (ROOT / "formal/NativeHandlerSegments.lean").read_text(),
        "posting": (ROOT / "formal/NativePosting.lean").read_text(),
        "effect_check": (ROOT / "formal/NativeEffectCheck.lean").read_text(),
        "realization": (ROOT / "formal/NativeRealization.lean").read_text(),
        "handler_payment": (ROOT / "formal/NativeHandlerPayment.lean").read_text(),
        "handler_receipt": (ROOT / "formal/NativeHandlerReceipt.lean").read_text(),
        "handler_fee": (ROOT / "formal/NativeHandlerFee.lean").read_text(),
        "issuance": (ROOT / "formal/NativeHandlerIssuance.lean").read_text(),
        "admissions": (ROOT / "formal/NativeAdmissions.lean").read_text(),
        "effect_privacy": (ROOT / "formal/NativeEffectPrivacy.lean").read_text(),
        "signed_check": (ROOT / "formal/NativeSignedCheck.lean").read_text(),
        "auxiliary": (ROOT / "formal/NativeAuxiliary.lean").read_text(),
        "exact": (ROOT / "formal/NativeExact.lean").read_text(),
        "actors": (ROOT / "formal/NativeActors.lean").read_text(),
        "mint_frame": (ROOT / "formal/NativeMintFrame.lean").read_text(),
        "registration": (ROOT / "formal/NativeRegistration.lean").read_text(),
        "program": (ROOT / "formal/NativeProgram.lean").read_text(),
        "budget": (ROOT / "formal/NativeBudget.lean").read_text(),
        "commit": (ROOT / "formal/NativeCommit.lean").read_text(),
        "program_example": (ROOT / "formal/NativeProgramExample.lean").read_text(),
        "policy": (ROOT / "formal/NativePolicy.lean").read_text(),
        "policy_example": (ROOT / "formal/NativePolicyExample.lean").read_text(),
        "sale": (ROOT / "formal/NativeSale.lean").read_text(),
        "restart": (ROOT / "formal/NativeRestart.lean").read_text(),
        "read_set": (ROOT / "formal/NativeReadSet.lean").read_text(),
        "input": (ROOT / "formal/NativeInput.lean").read_text(),
        "physical": (ROOT / "formal/NativePhysical.lean").read_text(),
        "path": (ROOT / "formal/SoraSwap/AssetPath.lean").read_text(),
        "path_bound": (ROOT / "formal/SoraSwap/AssetPathBound.lean").read_text(),
        "path_rules": (ROOT / "formal/SoraSwap/AssetPathRules.lean").read_text(),
        "path_live": (ROOT / "formal/SoraSwap/AssetPathLive.lean").read_text(),
        "path_audit": (ROOT / "formal/SoraSwap/AssetPathAudit.lean").read_text(),
        "path_complete": (ROOT / "formal/SoraSwap/AssetPathComplete.lean").read_text(),
        "native_path": (ROOT / "formal/NativePath.lean").read_text(),
        "path_example": (ROOT / "formal/NativePathExample.lean").read_text(),
        "posted": (ROOT / "formal/NativePathPosted.lean").read_text(),
        "slice": (ROOT / "formal/NativeSlice.lean").read_text(),
        "compact": (ROOT / "formal/NativeCompact.lean").read_text(),
        "compact_result": (ROOT / "formal/NativeCompactResult.lean").read_text(),
        "compact_example": (ROOT / "formal/NativeCompactExample.lean").read_text(),
        "inspection": (ROOT / "formal/NativeInspection.lean").read_text(),
        "focus": (ROOT / "formal/NativeFocus.lean").read_text(),
        "signer_audit": (ROOT / "formal/SoraSwap/SignerAudit.lean").read_text(),
        "physical_trace": (ROOT / "formal/NativePhysicalTrace.lean").read_text(),
        "stored": (ROOT / "formal/NativeStored.lean").read_text(),
        "storage": (ROOT / "formal/NativeStorage.lean").read_text(),
        "disclosure": (ROOT / "formal/NativeDisclosure.lean").read_text(),
        "disclosure_example": (ROOT / "formal/NativeDisclosureExample.lean").read_text(),
        "direct": (ROOT / "formal/NativeDirect.lean").read_text(),
        "delegated": (ROOT / "formal/NativeDelegatedPayment.lean").read_text(),
        "direct_example": (ROOT / "formal/NativeDirectExample.lean").read_text(),
        "permits": (ROOT / "formal/NativePermits.lean").read_text(),
        "model": (core / "Numeric.lean").read_text(),
        "ledger": (core / "Ledger.lean").read_text(),
        "events": (core / "Events.lean").read_text(),
        "numeric": (primitives / "numeric.rs").read_text(),
        "bigint": (primitives / "bigint.rs").read_text(),
        "asset": (rust / "smartcontracts/isi/asset.rs").read_text(),
        "state": (rust / "state.rs").read_text(),
    }


def definitions(source: str, names: str) -> str:
    return "\n".join(single(source, rf"^(?:@\[irreducible\] )?(?:private )?(?:def|abbrev|structure|inductive) "
                            rf"{re.escape(name)} [^\n]*(?:\n [^\n]*)*") for name in names.split())


def statements(source: str, names: str) -> str:
    # A direct proof term starts two spaces in. Deeper assignments can be
    # let bindings inside the statement, e.g. NativePolicy.charge.
    return "\n".join(single(source, rf"^(?:private )?theorem {re.escape(name)}\b"
                            r"(?:(?!\n\S).)*? :=(?: by|(?=\n  \S))$")
                     for name in names.split())


def reviewed(s: dict[str, str]) -> dict[str, str]:
    numeric, bigint = s["numeric"], s["bigint"]
    # Numeric, Quantity and XorQuantity have overlapping method names.
    quantity = single(numeric, r"^impl Quantity \{.*?^\}$")
    [decimal] = [block for block in re.findall(r"^impl Numeric \{.*?^\}$", numeric, re.M | re.S)
                 if "pub fn try_decimal_add(" in block]
    return {
        "scale": definitions(s["scale"], "tick limit amount Aligned gross Budget Safe AtScale checked FitsTrace"),
        "bridge": "\n".join([
            statements(s["quantities"], "fitsAt_iff representable_iff host sub move mint burn"),
            definitions(s["bridge"], "Layout Layout.scale Layout.visible Matches Layout.event Ready "
                        "events Receipt Checked"),
            statements(s["bridge"], "instruction batch dynamic history verified"),
        ]),
        "wallet": "\n".join([
            definitions(s["wallet"], "principal paid received volume Reconciled Checked"),
            statements(s["wallet"], "one balance funded volumes reconcile verified"),
        ]),
        "occurrence": "\n".join([
            definitions(s["occurrence"], "Origin Occurrence Checked"),
            statements(s["occurrence"], "origin occurrence verified"),
        ]),
        "spending": "\n".join([
            definitions(s["spending"], "outgoing incoming selfAmount Bounded Checked"),
            statements(s["spending"], "split bounded verified"),
        ]),
        "payment": "\n".join([
            definitions(s["delivery"], "account raw prep exchange make call submitted body httpMessage input wire "
                        "delivery loader"),
            definitions(s["payment"], "account reserve vaultId encoding protect users accepted allow request history Paid Settled"),
            statements(s["payment"], "payer_id vault_id routed permitted batch pass admitted_iff paid settled"),
        ]),
        "rules": "\n".join([
            definitions(s["rules"], "Encoding bigEndian owner controls restrict"),
            statements(s["rules"], "owner_agree controls_iff restrict_iff independent audit_independent"),
        ]),
        "ownership": "\n".join([
            definitions(s["ownership"], "Source Silent Collision Untouched Report Checked"),
            statements(s["ownership"], "original source release silent prefix_conditions at_prefix verified"),
        ]),
        "segments": "\n".join([
            definitions(s["native"], "debit credit total Handler Batch Authorized"),
            definitions(s["effects"], "Segment Segment.trace trace principal"),
            definitions(s["segments"], "mintRow record applyRow prepareSend transferRow Posting Grant Segmented"),
            statements(s["segments"], "trace_burn trace_mint trace_register trace_transfer Grant.replayed "
                       "Grant.split Segmented.toBatch Segmented.replayed posting batch"),
        ]),
        "posting": "\n".join([
            single(s["posting"], r"^abbrev Tagged [^\n]+$"),
            definitions(s["posting"], "mark full selected extras auxiliary Reconciled cost"),
            statements(s["posting"], "full_mark selected_mark auxiliary_append separate split_volume "
                       "account reconcile cut position auxiliary_cost prefix_cap"),
        ]),
        "effect_check": "\n".join([
            definitions(s["effect_check"], "Difference check Rejected"),
            statements(s["effect_check"], "difference absent check_iff rejected_iff"),
        ]),
        "realization": "\n".join([
            definitions(s["realization"], "expected Report Checked"),
            statements(s["realization"], "accounting grant_at realize no_debit spending classify verified"),
        ]),
        "handler_receipt": "\n".join([
            definitions(s["handler_payment"], "family world payment occurrence"),
            statements(s["handler_payment"], "executed runs of_replay"),
            definitions(s["handler_receipt"], "rows noneAllowed Settled"),
            statements(s["handler_receipt"], "controls settled"),
        ]),
        "handler_fee": "\n".join([
            definitions(s["handler_fee"], "receiver opening fee family world payment principal row allowance"),
            statements(s["handler_fee"], "executed runs auxiliary accepts_iff limits"),
        ]),
        "issuance": "\n".join([
            definitions(s["issuance"], "domain definition registry opening register issue pay destroy "
                        "registered start issued sent burned create mintEvent burnEvent expected "
                        "single rows Executed snapshot"),
            statements(s["issuance"], "executed runs balances refused checks accepts_iff"),
        ]),
        "admissions": "\n".join([
            definitions(s["admissions"], "prepared recipient Active"),
            statements(s["admissions"], "active prior prepared_credit ready"),
        ]),
        "effect_privacy": "\n".join([
            definitions(s["effect_privacy"], "specRead supplyRead Agree Result"),
            statements(s["effect_privacy"], "action outcomes amount charges independent"),
        ]),
        "signed_check": "\n".join([
            definitions(s["signed_check"], "audit Checked Example"),
            statements(s["signed_check"], "independent audit_iff rejection verified example_accepted"),
        ]),
        "auxiliary": "\n".join([
            definitions(s["auxiliary"], "Allowed"),
            statements(s["auxiliary"], "fenced no_mint minted burned supply"),
        ]),
        "exact": "\n".join([
            definitions(s["exact"], "update Exact Checked"),
            statements(s["exact"], "next_spec specs zero_event zero exact_amounts strict_iff verified"),
        ]),
        "actors": "\n".join([
            definitions(s["actors"], "Executed"),
            statements(s["actors"], "Executed.grant identify authorized movement transfer send"),
        ]),
        "mint_frame": "\n".join([
            definitions(s["mint_frame"], "cache"),
            statements(s["mint_frame"], "transfer_frame transfer burn_frame burn mint admission_routes mint_routes"),
        ]),
        # check_native_registration.py covers the word codecs and Rust cache operations.
        "registration": statements(s["registration"], "spec_iff limited bits packed mint_iff bounded "
                                   "sale unique consume_word boundaries"),
        "program": "\n".join([
            definitions(s["program"], "Store Store.view Store.left Store.consistent Call Call.actor "
                        "Call.standard Call.grant Call.capacity install numericResult perform writes "
                        "Evolves Binds Posted Step run Executes"),
            statements(s["program"], "register_step step project Executes.history"),
        ]),
        "budget": "\n".join([
            definitions(s["budget"], "mintAt mints"),
            statements(s["budget"], "Step.once Executes.ok Executes.consistent Executes.append "
                       "Executes.actors Executes.cut Executes.full Step.fixed Step.count Executes.budget "
                       "Executes.finite Executes.one_use Step.granted Executes.granted"),
        ]),
        "commit": "\n".join([
            definitions(s["commit"], "Receipt commit schedule committed"),
            statements(s["commit"], "run_append failed rollback first_error retry batch_append flatten scheduled"),
        ]),
        "program_example": "\n".join([
            definitions(s["program_example"], "opening definition register issue pay destroy calls next "
                        "created funded sent burned creation row rows Linked Cycle second"),
            single(s["program_example"], r"^theorem consistent : [^\n]+$"),
            statements(s["program_example"], "registered once limited_one limited_two runs policy same_ledger exhausted "
                       "one_use rollback retry twice malformed"),
        ]),
        "policy": "\n".join([
            definitions(s["policy"], "Represents Aligned words saleWords audit Attributed Result Checked Scheduled"),
            statements(s["policy"], "charge align aligned standard independent verified scheduled"),
        ]),
        "policy_example": "\n".join([
            definitions(s["policy_example"], "opening pay rows Example"),
            statements(s["policy_example"], "aligned executed grant_change example_accepted"),
        ]),
        "restart": "\n".join([
            definitions(s["restart"], "reset schedule Chain exampleBatches Checked"),
            statements(s["restart"], "fresh Chain.prepend project Chain.history Chain.cut Chain.budget "
                       "Chain.granted Chain.closed Chain.aligned spent_after_sale example_execution verified"),
        ]),
        "read_set": "\n".join([
            definitions(s["read_set"], "Snapshot select Exact take restore"),
            statements(s["read_set"], "exact_select lookup select_iff support outside agree iff roundtrip "
                       "size canonical replay check"),
        ]),
        "input": "\n".join([
            definitions(s["input"], "Notice capture Notice.timing Notice.payment eraseAdmission replay journal"),
            statements(s["input"], "payments timeline timing flags permit replay_eq journal_eq failure"),
        ]),
        "physical": "\n".join([
            definitions(s["physical_trace"], "relevant"),
            statements(s["physical_trace"], "no_extras exact_trace split"),
            definitions(s["physical"], "Signed Located Report Checked Example"),
            statements(s["physical"], "active positive rows signed physical verified fixed accepted_payment"),
        ]),
        "routes": "\n".join([
            definitions(s["path"], "Site Flow Code halt join alt resume leave finish rounds iterations paths Runs "
                        "stop bind either parseRounds parseLoop parse accepts Recognizes"),
            statements(s["path"], "parser accepts_iff exact_sites"),
            definitions(s["path_bound"], "Code.sites Code.bound Limits indicator"),
            statements(s["path_bound"], "limits Runs.sites Runs.length Runs.count"),
            definitions(s["path_rules"], "policy Shape cap candidates reached Rule Rule.alphabet Rule.accept "
                        "Rule.language Rule.order Rule.check Certified Allowed"),
            statements(s["path_rules"], "Rule.checked Rule.exact_order Rule.allowed"),
            definitions(s["path_live"], "samples Rule.witnessed Live"),
            statements(s["path_live"], "live Live.origin"),
        ]),
        "native_path": "\n".join([
            definitions(s["path_audit"], "kinds matchesRule posted views review privateCheck internal audit Routed AtSite"),
            statements(s["path_audit"], "Certified.allowed Certified.mapped committed Routed.locate"),
            statements(s["path_complete"], "Certified.audit_iff posted_empty_failure views_empty_failure"),
            definitions(s["native_path"], "observe audit Source Checked"),
            statements(s["native_path"], "projection equivalent source verified"),
            definitions(s["path_example"], "present decideReceipt Example"),
            statements(s["path_example"], "accepted_payment"),
        ]),
        "compact": "\n".join([
            definitions(s["posted"], "posted emptyCheck"),
            statements(s["posted"], "posted_nonempty posted_failed posted_tag split journal"),
            definitions(s["slice"], "orders rows cut kind admissible translate"),
            statements(s["slice"], "group recover repeated agreement translate_events kinds valid"),
            definitions(s["compact"], "Record physical calls group linked screen canonical inspect produce"),
            statements(s["compact"], "permit_events agreement inspect_iff separated accepted decision contents"),
            definitions(s["compact_result"], "reconstruct Checked"),
            statements(s["compact_result"], "refused disclosure stored verified"),
            definitions(s["compact_example"], "run other exposed Example"),
            statements(s["compact_example"], "unrelated denied accepted_payment"),
        ]),
        "inspection": "\n".join([
            definitions(s["inspection"], "Replayable Conforms Valid"),
            statements(s["inspection"], "order_iff check_iff inspect_valid empty reject_gap reject_duplicate"),
        ]),
        "focus": "\n".join([
            definitions(s["signer_audit"], "visible auditKeys replay retain tagCovered"),
            statements(s["signer_audit"], "filter_replay"),
            definitions(s["focus"], "select Scope reduce used minimize Checked"),
            statements(s["focus"], "payments empty payment_key flags permitted replay unchanged "
                       "sufficient verified independent"),
        ]),
        "stored": "\n".join([
            definitions(s["stored"], "cell flag existence source destination opening read"),
            statements(s["stored"], "next zero raw balance account zero_self zero_transfer zero_burn "
                       "zero_relocate zero_retire"),
        ]),
        "storage": "\n".join([
            definitions(s["storage"], "ZeroAt restore reconstruct Checked"),
            statements(s["storage"], "no_removal present accounts filtered difference rebuild verified"),
        ]),
        "disclosure": "\n".join([
            definitions(s["disclosure"], "Verification verifier restrict payer Posting hide identified "
                        "Receipt capture audit Checked"),
            statements(s["disclosure"], "restriction identity hidden equivalent canonical same_actors "
                       "independent verified"),
        ]),
        "disclosure_example": "\n".join([
            definitions(s["disclosure_example"], "receipt decision Example"),
            statements(s["disclosure_example"], "fields rejected example_accepted"),
        ]),
        "sale": "\n".join([
            definitions(s["sale"], "issuance Spent Starts Issued terms status layout inputs entries"),
            statements(s["sale"], "Spent.later issued Issued.continuation Issued.reconciled prefix_run sale"),
        ]),
        "direct": "\n".join([
            definitions(s["direct"], "Row segments History direct audit Bound Checked"),
            statements(s["direct"], "History.segmented identified History.position direct_iff refused "
                       "independent bound verified"),
        ]),
        "direct_example": "\n".join([
            definitions(s["delegated"], "permission world payment occurrence"),
            statements(s["delegated"], "permission_required executed runs same_ledger"),
            definitions(s["direct_example"], "payment decision Example"),
            statements(s["direct_example"], "pair policy example_accepted"),
        ]),
        "permits": "\n".join([
            definitions(s["permits"], "WireEvidence Delivery Position Report Checked"),
            statements(s["permits"], "wire split_invocations position of_receipt verified"),
        ]),
        "model": definitions(s["model"], "maxScale maxMantissa fitsAt representable checkedAdd "
                             "checkedSub NumericSpec NumericSpec.admits"),
        "ledger": definitions(s["ledger"], "Scope AssetKey Ledger amount setBal setDebited setSupply move mint burn"),
        "events": definitions(s["events"], "LedgerEvent apply touched minted burned retires replay "
                              "touchedKeys mintedBy burnedBy"),
        "mint_cache_start": single(s["state"], r"^            mintable_cache: [^\n]+,\n"
                                  r"            last_numeric_spec: [^\n]+,\n"
                                  r"            last_mintable: [^\n]+,$"),
        "domain": "\n".join([
            *(single(numeric, rf"^pub const {name}: [^\n]+;$") for name in
              ("MAX_DECIMAL_SCALE", "MAX_MANTISSA_BITS", "MAX_MANTISSA_BYTES")),
            single(numeric, r"^pub struct Numeric \{.*?^\}$"),
            single(numeric, r"^pub struct Quantity\([^\n]+;$"),
            single(numeric, r"^pub struct NumericSpec \{.*?^\}$"),
            single(numeric, r"^impl NumericSpec \{.*?^\}$"),
            *(single(block, r"^    pub const fn scale\(.*?^    \}$") for block in (decimal, quantity)),
            *functions(decimal, "zero new try_new try_new_raw mantissa trim_trailing_zeros "
                       "validate_decimal_observed", methods=True),
            *functions(numeric, "validate_decimal_parts_observed magnitude_divisible_by_ten "
                       "mantissa_fits_numeric_domain"),
        ]),
        "arithmetic": "\n".join([
            *functions(quantity, "zero from_canonical_numeric as_numeric mantissa try_add checked_add "
                       "try_sub checked_sub", methods=True),
            *functions(decimal, "try_decimal_add try_decimal_sub try_decimal_add_observed "
                       "try_decimal_sub_observed", methods=True),
            *functions(numeric, "infallible_observed"),
        ]),
        "small": "\n".join([
            single(numeric, r"^const SMALL_DECIMAL_POWERS: .*?^\};$"),
            *functions(numeric, "small_aligned_mantissa small_decimal_combine_observed "
                       "small_alignment_step_observed small_canonical_decimal_observed"),
        ]),
        "wide": "\n".join(functions(numeric, "scale_unbounded_observed decimal_power_unbounded "
                       "quotient_remainder canonical_decimal_from_unbounded_observed finalize_bigint_observed")),
        "integer": "\n".join([
            single(bigint, r"^pub const MAX_BITS: [^\n]+;$"),
            single(bigint, r"^pub const MAX_ENCODED_BYTES: [^\n]+;$"),
            *functions(bigint, "zero is_zero is_negative from_i128 from_inner inner twos_byte_len "
                       "pow10 checked_div_rem", methods=True),
            *functions(bigint, "signed_twos_byte_len"),
        ]),
        # Supply debits compare quantities before subtraction. Transfers
        # credit a self-transfer against the intermediate debited balance.
        "prechecks": "\n".join([
            single(numeric, r"^const QUANTITY_SUM_RELATION_LIMBS: [^\n]+;$"),
            single(numeric, r"^impl PartialOrd for Quantity \{.*?^\}$"),
            single(numeric, r"^impl Ord for Quantity \{.*?^\}$"),
            *functions(quantity, "cmp_mul_u64", methods=True),
            *functions(numeric, "aligned_quantity_sum_limbs"),
            # The spec and supply come from one stored row. Include the
            # lookup and its missing-definition error along with the caller.
            *functions(s["state"], "stored_asset_definition asset_quantity_fields "
                       "ensure_asset_quantity_value"),
            *functions(s["state"], "precheck_asset_total_amount_change", methods=True),
            *functions(s["asset"], "assert_numeric_spec_with", methods=True),
            *(single(s["asset"], rf"^        (?:pub\(crate\) )?fn precheck_numeric_asset_{name}\(.*?^        \}}$")
              for name in ("debit", "credit_exact", "transfer_delta_exact_with_control_policy")),
        ]),
    }


def check(src: dict[str, str]) -> None:
    for name, body in reviewed(src).items():
        if sha256(body.encode()).hexdigest() != REVIEWED[name]:
            raise ValueError(f"review {name} against the native replay proofs")


def canonical(units: int) -> str:
    """First scale satisfying Iroha.fitsAt, or refusal for negative or unrepresentable results."""
    if units >= 0:
        for scale in range(29):
            mantissa, remainder = divmod(units, 10 ** (28 - scale))
            if remainder == 0 and mantissa < 2**511:
                return f"{mantissa}:{scale}"
    return "-"


def probe(iroha: Path, primitives: Path) -> None:
    """Compare the selected Rust library to independent integer calculations in 10^-28 units."""
    # Include signed i128 alignment and sum overflows, final-width failures
    # and the reducible sum (2^511 - 1) + 3 at each positive scale.
    mantissas = [1, 3, 9, 2**127 - 1, 2**127, 2**511 - 1]
    cases = [(0, 0)] + [(m, s) for m in mantissas for s in range(29)]
    inputs = "".join(f"{m} {s}\n" for m, s in cases)
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / "native_quantities"
        subprocess.run(["rustc", "--edition=2024", "-O", "-L", f"dependency={primitives.parent}",
                        "--extern", f"iroha_primitives={primitives}", str(ROOT / "tests/native_quantities.rs"),
                        "-o", str(exe)], cwd=iroha, check=True)
        output = subprocess.check_output([str(exe)], text=True, input=inputs).splitlines()
    units = [m * 10 ** (28 - s) for m, s in cases]
    if len(output) != len(cases) + len(cases)**2:
        raise ValueError("unexpected native quantity probe length")
    rows = iter(output)
    for x in units:
        # Bit s records whether a spec with s fractional digits admits x.
        mask = sum(1 << s for s in range(29) if x % 10 ** (28 - s) == 0)
        if next(rows) != f"{canonical(x)} {mask}":
            raise ValueError(f"Rust input or scale mismatch at {x} units")
    for x in units:
        for y in units:
            expected = f"{int(x < y)} {canonical(x + y)} {canonical(x - y)}"
            actual = next(rows)
            if expected != actual:
                raise ValueError(f"Rust mismatch at {x}, {y} units: expected {expected}, got {actual}")
    print(f"Checked {len(cases)} quantities across all scales and {len(cases)**2} ordered pairs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("iroha", type=Path)
    parser.add_argument("--primitives", type=Path, help="path to the selected libiroha_primitives rlib")
    args = parser.parse_args()
    check(sources(args.iroha))
    print("Checked native quantity, ledger and event sources and Rust arithmetic prechecks")
    if args.primitives:
        probe(args.iroha, args.primitives.resolve(strict=True))
