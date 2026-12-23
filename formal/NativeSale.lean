/- SPDX-License-Identifier: Apache-2.0 -/
import NativeCommit
import SoraSwap.SaleIssuance
import NativeProgramExample

/-!
Compare a successful SaleFactory projection with an ordered execution of
linked native handlers. The layout specifies the SALE numeric scale. The
Once tag is checked separately because the ledger definition event omits
mintability. The result counts every physical mint, even in the presence
of admission fees, settlement and later activity on other definitions.
-/
namespace SoraSwap.NativeSale

open Iroha (LedgerEvent AssetDefId)
open Iroha.Isi.Asset
open NativeProgram (Call Store Step Executes Binds Evolves mintAt mints)
open NativeScale (Layout)
open NativeDirect (Row segments)
open NativeEffects (trace principal)
open NativePosting (Tagged full selected extras)
open SaleIssuance

variable {n : Nat} {m : Layout n} {c : Terms n}
  {w v u : Store} {cs : List Call} {rows : List Row} {d : AssetDefId}

/-- Extract both event kinds directly from the physical trace. -/
def issuance : LedgerEvent → Bool
  | .define .. | .mint .. => true
  | _ => false

private theorem selected_issuance (xs : List Tagged)
    (fenced : ∀ e ∈ extras xs, NativeAuxiliary.Allowed e) :
    (full xs).filter issuance = (selected xs).filter issuance := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b,e⟩ := x
    cases b
    · change ∀ y ∈ e :: extras xs, NativeAuxiliary.Allowed y at fenced
      have skip : issuance e = false := by
        have ok := fenced e (.head _)
        cases e <;> first | rfl | contradiction
      change (e :: full xs).filter issuance = (selected xs).filter issuance
      simp only [List.filter_cons,skip,Bool.false_eq_true,ite_false]
      exact ih (fun y mem => fenced y (.tail _ mem))
    · change (e :: full xs).filter issuance = (e :: selected xs).filter issuance
      simp only [List.filter_cons,ih fenced]

def Spent (d : AssetDefId) (v : Store) :=
  v.numeric.ledger.spec d = some ⟨some 28⟩ ∧ v.numeric.fam.mintability d = .never

/-- This applies to arbitrary continuations, including burns, unrelated
    registrations, delegates, and handlers with auxiliary writes. -/
theorem Spent.later (spent : Spent d v) (more : Executes v cs rows u) :
    Spent d u ∧ mints d rows = 0 ∧
    ∀ k q, LedgerEvent.mint k q ∈ trace (segments rows) → k.definition ≠ d := by
  have empty : v.left d = some 0 := by rw [Store.left,spent.2]; rfl
  obtain ⟨n,rest,eq⟩ := more.finite spent.1 empty
  have zero : n = 0 := by omega
  have count : mints d rows = 0 := by omega
  refine ⟨⟨Native.specification_fixed more.history.segmented.toBatch spent.1,?_⟩,count,?_⟩
  · rw [zero,Store.left] at rest
    cases policy : u.numeric.fam.mintability d <;> rw [policy] at rest <;> cases rest <;> rfl
  · intro k q mem same
    obtain ⟨before,after,split⟩ := List.append_of_mem mem
    simp [mints,NativeWallet.volume,split,mintAt,same] at count

/-- The same two calls, intermediate worlds and events. The request key
    may use a different scope from the routed key. The account and
    definition must agree. -/
def Starts (m : Layout n) (c : Terms n) (w : Store) (cs : List Call)
    (rows : List Row) (v : Store) :=
  ∃ a i space b k rest first second tail registered funded,
    cs = .register a i space :: .mint b k c.supply :: rest ∧
    rows = first :: second :: tail ∧
    Step w (.register a i space) first registered ∧
    Step registered (.mint b k c.supply) second funded ∧
    Executes funded rest tail v ∧
    first.segment.operation = .define i.id i.spec ∧
    second.segment.operation = .mint (m.key c.token c.factory) c.supply ∧
    i.id = m.id c.token ∧ i.spec = ⟨some 28⟩ ∧
    NativeRegistration.specWord i.spec = 29 ∧ i.mintability = 1 ∧
    registered.numeric.fam.mintability i.id = .once ∧
    k.account = (m.key c.token c.factory).account ∧ k.definition = i.id ∧
    Routing.resolve registered.numeric.fam.routing registered.numeric.ledger k =
      .ok (m.key c.token c.factory) ∧
    Numeric.supplyAuthority registered.numeric b k true = true ∧
    funded.numeric.fam.mintability i.id = .never

private theorem start {rest : List LedgerEvent} (ok : Executes w cs rows v)
    (once : cs.all Call.standard = true)
    (same : principal (segments rows) =
      .define (m.id c.token) ⟨some 28⟩ :: .mint (m.key c.token c.factory) c.supply :: rest) :
    Starts m c w cs rows v ∧ w.numeric.ledger.spec (m.id c.token) = none ∧
      Spent (m.id c.token) v ∧ v.consistent := by
  cases ok with
  | empty => contradiction
  | @cons _ registered _ reg first _ _ a after =>
    cases after with
    | empty => simp [principal,segments] at same
    | @cons _ funded _ mint second _ _ b tail =>
      simp only [principal,segments,List.map_cons,List.cons.injEq] at same
      obtain ⟨created,issued,_⟩ := same
      obtain ⟨absent,installed⟩ := a.fresh _ _ created
      rw [List.all_cons,Bool.and_eq_true] at once
      have given := a.once once.1 created
      obtain ⟨actor,i,space,rfl⟩ := a.registered _ _ created
      have recorded := a.binds
      rw [created] at recorded
      obtain ⟨id,spec,_⟩ := recorded
      have tag := once.1
      simp only [Call.standard,decide_eq_true_eq] at tag
      have word := (NativeRegistration.sale.2.2 _ _ NativeRegistration.sale.1 tag).2
      have consumed := b.policy (m.id c.token)
      simp only [issued,Evolves,m.definition,ite_true,given,Numeric.consume,Except.ok.injEq] at consumed
      have spent : Spent (m.id c.token) funded := ⟨b.fixed installed,consumed.symm⟩
      refine ⟨?_,absent,(spent.later tail).1,tail.consistent b.consistent⟩
      have auth := b.binds
      rw [issued] at auth
      cases mint with
      | mint who k q =>
        obtain ⟨rfl,route,grant⟩ := auth
        obtain ⟨account,asset⟩ := Routing.resolve_preserves_identity route
        exact ⟨actor,i,space,who,k,_,_,_,_,_,_,rfl,rfl,a,b,tail,
          by rw [id,spec]; exact created,issued,id,spec,by rw [spec]; rfl,word,
          id.symm ▸ given,account.symm,asset.symm.trans ((m.definition _ _).trans id.symm),
          route,grant,id.symm ▸ spent.2⟩
      | _ => contradiction

/-- Gross issuance is exact. The separate supply equation charges every
    physical burn, which can include an admission fee. -/
structure Issued (m : Layout n) (c : Terms n) (w : Store) (cs : List Call)
    (rows : List Row) (v : Store) : Prop where
  positive : 0 < c.supply
  execution : Executes w cs rows v
  calls : Starts m c w cs rows v
  fresh : w.numeric.ledger.spec (m.id c.token) = none
  consistent : v.consistent
  spent : Spent (m.id c.token) v
  physical : (trace (segments rows)).filter issuance =
    [.define (m.id c.token) ⟨some 28⟩,.mint (m.key c.token c.factory) c.supply]
  count : mints (m.id c.token) rows = 1
  amount : Iroha.mintedBy (m.id c.token) (trace (segments rows)) = c.supply
  supply : v.numeric.ledger.supply (m.id c.token) +
      Iroha.burnedBy (m.id c.token) (trace (segments rows)) =
    w.numeric.ledger.supply (m.id c.token) + c.supply

/-- Account and definition resolution is the layout's responsibility.
    Only the specification of the new definition is fixed. -/
theorem issued {a : Status n} {auth : Ledger.Admit n} {initial : Ledger.State n}
    {result : State n} (created : Projection.create c a auth initial = some result)
    (scale : m.spec c.token = ⟨some 28⟩)
    (ok : Executes w cs rows v) (once : cs.all Call.standard = true)
    (same : (Projection.issue c).map m.event = principal (segments rows)) :
    Issued m c w cs rows v := by
  have guards := (SaleIssuance.accepted created).1
  simp only [Projection.approved,decide_eq_true_eq] at guards
  have order := same.symm
  simp only [Projection.issue,List.cons_append,List.nil_append,List.map_cons,
    Layout.event,scale] at order
  obtain ⟨calls,fresh,spent,consistent⟩ := start ok once order
  have segmented := ok.history.segmented
  have amount : Iroha.mintedBy (m.id c.token) (trace (segments rows)) = c.supply := by
    rw [NativeAuxiliary.minted segmented,order]
    split <;> simp [Iroha.mintedBy,LedgerEvent.minted,Layout.event,m.definition]
  refine ⟨guards.2.1,ok,calls,fresh,consistent,spent,?_,?_,amount,?_⟩
  · rw [← NativePosting.full_mark,selected_issuance _ (NativeAuxiliary.fenced segmented),
      NativePosting.selected_mark,order]
    split <;> rfl
  · rw [ok.full,order]
    split <;> simp [NativeWallet.volume,mintAt,Layout.event,m.definition]
  · rw [← amount]
    exact Iroha.replay_supply segmented.replayed _ (segmented.toBatch.replayed.2 _)

/-- An arbitrary later schedule may contain failed transactions. Its
    committed calls cannot mint this token again, even after burns. -/
theorem Issued.continuation (h : Issued m c w cs rows v) {txs receipts}
    (result : NativeProgram.schedule v txs = (receipts,u)) :
    ∃ next, Executes v (NativeProgram.committed receipts) next u ∧
      Spent (m.id c.token) u ∧ mints (m.id c.token) next = 0 ∧
      ∀ k q, LedgerEvent.mint k q ∈ trace (segments next) → k.definition ≠ m.id c.token := by
  obtain ⟨_,next,more,_⟩ := NativeProgram.scheduled h.consistent result
  exact ⟨next,more,h.spent.later more⟩

/-- Compare the application's issue with the actual supply in a matched
    opening ledger, accounting for any auxiliary burns separately. -/
theorem Issued.reconciled (h : Issued m c w cs rows v)
    {a : Status n} {auth : Ledger.Admit n} {initial : Ledger.State n} {result : State n}
    (created : Projection.create c a auth initial = some result)
    (backed : Ledger.Backed initial)
    (related : NativeScale.Matches m initial w.numeric.ledger) :
    v.numeric.ledger.supply (m.id c.token) +
      Iroha.burnedBy (m.id c.token) (trace (segments rows)) =
    result.ledger.supply c.token ∧ result.ledger.policy c.token = .closed := by
  obtain ⟨_,_,_,quantity,_,_,closed⟩ := SaleIssuance.issuance created backed
  have empty : initial.supply c.token = 0 := by
    rw [← backed]
    rw [show initial.balance c.token = fun _ => 0 from
      funext (SaleIssuance.empty_balance created backed)]
    generalize List.finRange n = xs
    induction xs <;> simp_all only [List.map_nil,List.map_cons,List.sum_cons,List.sum_nil,
      Nat.zero_add]
  rw [h.supply,related.supply,empty,Nat.zero_add,quantity,(SaleIssuance.accepted created).2.2.2]
  exact ⟨rfl,closed⟩

namespace Example
open NativeProgramExample
open NativeScaleExamples (initial allow)
open NativeHandlerIssuance (mintEvent)
open NativeFunding (payer)
open SignedFunding (unit)

/-- One unit reserved for buyers, leaving no surplus for the treasury. -/
def terms : Terms 2 := {
  owner := 0, factory := 0, treasury := 1, token := 7, payment := 9,
  supply := unit, claims := unit, seed := 0, price := unit,
  soft := unit, hard := unit, start := 10, finish := 11 }

def status : Status 2 := ⟨0,true,true,2,10,1⟩

def layout : Layout 2 := {NativeScaleExamples.m with spec := fun _ => ⟨some 28⟩}
def inputs := [register 1,issue]
def entries := [row payer.account creation,row payer.account mintEvent]

/-- Take the actual registration and mint prefix of the four-call example.
    Both stores are identified by the successful handler outputs. -/
theorem prefix_run : Executes opening inputs entries (funded 1) := by
  have chain := once.execution
  unfold calls rows at chain
  cases chain with
  | @cons _ x _ _ _ _ _ first after =>
    have accepted := first.binds
    change Binds opening (.register payer.account (definition 1) none)
      (.define payer.definition ⟨some 28⟩) at accepted
    have registration := (Iroha.Isi.Registry.LifecycleDefinition.register_ok
      opening.view (Iroha.Isi.Registry.LifecycleDefinition.after opening.view payer.account
        (definition 1) none) payer.account (definition 1) none).mpr ⟨accepted.2.2,rfl⟩
    have same : created 1 = x := by
      have h := first.ok
      simp only [register,NativeProgram.perform,registration,
        show NativeRegistration.readSpec (NativeRegistration.specWord (definition 1).spec) =
          some ⟨some 28⟩ from rfl,
        show NativeRegistration.readMint (definition 1).mintability = some .once from rfl] at h
      exact Except.ok.inj h
    subst x
    cases after with
    | @cons _ y _ _ _ _ _ second _ =>
      have same : funded 1 = y := by
        change (NativeProgram.perform (created 1) issue).toOption.getD (created 1) = y
        rw [second.ok]
        rfl
      subst y
      exact .cons first (.cons second (.empty _))

theorem sale :
    ∃ result, Projection.create terms status allow initial = some result ∧
      result.ledger.policy terms.token = .closed ∧
      result.ledger.supply terms.token = unit ∧
      (funded 1).numeric.ledger.bal payer = some unit ∧
      NativeScale.Matches layout result.ledger (funded 1).numeric.ledger ∧
      Issued layout terms opening inputs entries (funded 1) := by
  have success : (Projection.create terms status allow initial).isSome = true := by
    decide +kernel
  obtain ⟨result,created⟩ := Option.isSome_iff_exists.mp success
  obtain ⟨_,_,_,amount,_,_,closed⟩ := SaleIssuance.issuance created (fun _ => rfl)
  refine ⟨result,created,closed,amount.trans (SaleIssuance.accepted created).2.2.2,
    by decide +kernel,?_,issued created rfl prefix_run rfl rfl⟩
  have start : NativeScale.Matches layout initial opening.numeric.ledger :=
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl⟩
  have app : Ledger.run allow initial [⟨7,.registerOnce⟩,⟨7,.mint 0 unit⟩] = some result.ledger :=
    (SaleIssuance.accepted created).2.1
  have host := prefix_run.history.segmented.replayed
  obtain ⟨_,reg,rest⟩ := Option.bind_eq_some_iff.mp app
  obtain ⟨_,mint,finish⟩ := Option.bind_eq_some_iff.mp rest
  cases finish
  obtain ⟨_,defined,tail⟩ := Iroha.replay_cons_ok host
  obtain ⟨_,supply,last⟩ := Iroha.replay_cons_ok tail
  cases last
  exact (NativeScale.agree (NativeScale.agree start reg defined).1 mint supply).1

end Example
end SoraSwap.NativeSale

open Lean in
run_elab do
  for name in #[`SoraSwap.NativeSale.Spent.later, `SoraSwap.NativeSale.issued,
      `SoraSwap.NativeSale.Issued.continuation, `SoraSwap.NativeSale.Issued.reconciled,
      `SoraSwap.NativeSale.Example.prefix_run,
      `SoraSwap.NativeSale.Example.sale] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked SALE registration words, exact physical issuance and no later mint"
