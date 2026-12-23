/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xPlan

/-!
Associate every N3x operation with its C10 writer in the order used
by the atomic ledger. Include fee withdrawals and skip empty transfers.
The image certificate establishes reachability in the symbolic model.
Ordering of actual service visits still requires an execution witness.
-/
namespace SoraSwap.CodeC10N3xBatch
open CodeRecipes (hub Job Goal profile)
open CodeC10Recipes (jobs projected entry goals)
open CodeC10Policy (Loaded)
open CodeC10Activation (Activation)
open CodeC10Origin (start)
open CodeC10Resolved (dependencies)
open CodeResolved (Dependency)
open CodeCatalog (Card)
open CodeQuoteBinding (frame ticket)
open CodePublicFrame (Names render)
open N3xExecution.Projection
open AssetNumber (magnitude)

inductive Site where
  | burn | outA | outB | outC | feeA | feeB | feeC | inA | inB | inC | mint
  deriving DecidableEq

def sites : List Site :=
  [.burn,.outA,.outB,.outC,.feeA,.feeB,.feeC,.inA,.inB,.inC,.mint]

def card : Site → Card
  | .burn => CodeC10Catalog.book[19]
  | .outA => CodeC10Catalog.book[20]
  | .outB => CodeC10Catalog.book[21]
  | .outC => CodeC10Catalog.book[22]
  | .feeA => CodeC10Catalog.book[23]
  | .feeB => CodeC10Catalog.book[24]
  | .feeC => CodeC10Catalog.book[25]
  | .inA => CodeC10Catalog.book[26]
  | .inB => CodeC10Catalog.book[27]
  | .inC => CodeC10Catalog.book[28]
  | .mint => CodeC10Catalog.book[29]

def incoming (asset param : String) : List Dependency :=
  [.authority,.scalar "VaultAccount" .account,.scalar asset .asset,.param ⟨param,.quantity⟩,.scope]

def reserve (asset field : String) : List Dependency :=
  [.scalar "VaultAccount" .account,.param ⟨"recipient",.account⟩,.scalar asset .asset,
   .scalar field .quantity,.scope]

def expected : Site → List Dependency
  | .burn => [.authority,.scalar "N3xAsset" .asset,.param ⟨"n3x_amount",.quantity⟩]
  | .outA => frame .usdt
  | .outB => frame .usdc
  | .outC => frame .kusd
  | .feeA => reserve "UsdtAsset" "FeeReserveUsdt"
  | .feeB => reserve "UsdcAsset" "FeeReserveUsdc"
  | .feeC => reserve "KusdAsset" "FeeReserveKusd"
  | .inA => incoming "UsdtAsset" "usdt_in"
  | .inB => incoming "UsdcAsset" "usdc_in"
  | .inC => incoming "KusdAsset" "kusd_in"
  | .mint => frame .minted

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem inventory :
    (CodeC10Catalog.book.filter (fun c => c.owner == hub)) = sites.map card ∧
    ((sites.map card).map CodeCatalog.Card.pc).Nodup := by decide +kernel

def present : Nat → Bool := fun _ => true

def check (i : Site) :=
  jobs.all fun j => j.owner != hub ||
    (goals j (profile j present)).all fun g =>
      start (card i) != g.start ||
        (j.required.isEmpty && j.method == (card i).method &&
          decide (dependencies j g (card i) = some (expected i)))

theorem layout (i : Site) : card i ∈ projected ∧ (card i).owner = hub ∧ check i = true := by
  cases i <;> decide +kernel

variable {files : List Loaded} {x : Loaded} {i : Site} {j : Job} {g : Goal}

theorem binding (ok : Activation x (card i) j present g) :
    j.required = [] ∧ j.method = (card i).method ∧
    dependencies j g (card i) = some (expected i) := by
  obtain ⟨_,name,good⟩ := layout i
  obtain ⟨owner,pc,_⟩ := ok.checked.location
  have row := List.all_eq_true.mp good _ ok.checked.job
  rw [← owner,name,bne_self_eq_false,Bool.false_or] at row
  have h := List.all_eq_true.mp row _ ok.checked.goal
  simpa [pc,and_assoc] using h

structure Ready (x : Loaded) : Prop where
  prices : CodeC10N3xPlan.Ready x
  all : ∀ i, ∃ j g, Activation x (card i) j present g ∧
    (∃ s, CodeC10Values.Run x.file (profile j present) (entry j) (start (card i)) s) ∧
    j.method = (card i).method ∧ dependencies j g (card i) = some (expected i)

/-- Use the two proofs generated for the very same compiled bundle. -/
theorem covered (validActivations : CodeC10Activation.Verified files)
    (n3xPlan : CodeC10N3xPlan.Covered files) : ∃ x ∈ files, x.file.owner = hub ∧ Ready x := by
  obtain ⟨image,mem,owner,prices⟩ := n3xPlan
  refine ⟨image,mem,owner,prices,fun i => ?_⟩
  obtain ⟨hit,name,_⟩ := layout i
  obtain ⟨j,choose⟩ := CodeC10Activation.atImage validActivations mem (name.trans owner.symm) hit
  obtain ⟨g,site⟩ := choose present
  obtain ⟨_,bound⟩ := binding site
  exact ⟨j,g,site,site.criterion.mpr (fun _ _ => rfl),bound⟩

variable {n : Nat} {c : Config n} {ctx : Context n} {book : Book} {input : Input n}
  {p : Plan n} {op : Ledger.Op n} {names : Names n} {scope : String}

abbrev Line (n : Nat) := Site × Ledger.Op n

def send (a b d : Site) (h : N3xLedger.Hub n) (src dst : Fin n) (x y z : Nat) : List (Line n) :=
  (N3xLedger.move h.a src dst x).map (Prod.mk a) ++
  (N3xLedger.move h.b src dst y).map (Prod.mk b) ++
  (N3xLedger.move h.c src dst z).map (Prod.mk d)

def batch (c : Config n) (ctx : Context n) (book : Book) : Input n → List (Line n)
  | .deposit x y z =>
    send .inA .inB .inC c.hub ctx.actor c.hub.vault x y z ++
      [(.mint,⟨c.hub.token,.mint ctx.actor (minted c x y z)⟩)]
  | .burn q =>
    let out := amounts c book q
    (.burn,⟨c.hub.token,.burn ctx.actor q⟩) ::
      send .outA .outB .outC c.hub c.hub.vault ctx.actor out.1 out.2.1 out.2.2
  | .claimFees toAccount =>
    send .feeA .feeB .feeC c.hub c.hub.vault toAccount
      book.basket.a.fees book.basket.b.fees book.basket.c.fees
  | .tolerance _ => []

theorem lines (ok : prepare c ctx book input = some p) :
    (batch c ctx book input).map Prod.snd = p.ops := by
  cases input <;> rw [prepare] at ok <;> split at ok <;> try contradiction
  all_goals
    cases ok
    simp [batch,depositPlan,burnPlan,claimPlan,send,N3xLedger.send,List.map_map,Function.comp_def]

def result (c : Config n) (book : Book) : Input n → List Nat
  | .deposit x y z => ticket c book (.deposit x y z)
  | .burn q => ticket c book (.burn q)
  | _ => []

def other (names : Names n) (book : Book) (input : Input n)
    (fallback : Dependency → String) (dep : Dependency) :=
  match dep,input with
  | .param ⟨"usdt_in",.quantity⟩,.deposit q _ _ => magnitude q
  | .param ⟨"usdc_in",.quantity⟩,.deposit _ q _ => magnitude q
  | .param ⟨"kusd_in",.quantity⟩,.deposit _ _ q => magnitude q
  | .param ⟨"n3x_amount",.quantity⟩,.burn q => magnitude q
  | .param ⟨"recipient",.account⟩,.claimFees dst => names.account dst
  | .scalar "FeeReserveUsdt" .quantity,_ => magnitude book.basket.a.fees
  | .scalar "FeeReserveUsdc" .quantity,_ => magnitude book.basket.b.fees
  | .scalar "FeeReserveKusd" .quantity,_ => magnitude book.basket.c.fees
  | _,_ => fallback dep

def meaning (names : Names n) (c : Config n) (ctx : Context n) (book : Book) (input : Input n)
    (scope : String) (fallback : Dependency → String) :=
  CodeQuoteDelivery.meaning names c ctx.actor (result c book input) scope
    (other names book input fallback)

def extra (scope : String) (op : Ledger.Op n) :=
  match op.action with
  | .transfer .. => [scope]
  | _ => []

private theorem moves {leg : Site} {asset : Ledger.Asset} {src dst : Fin n} {q : Nat} :
    (i,op) ∈ (N3xLedger.move asset src dst q).map (Prod.mk leg) ↔
    0 < q ∧ leg = i ∧ (⟨asset,.transfer src dst q⟩ : Ledger.Op n) = op := by
  unfold N3xLedger.move
  split <;> simp_all [eq_comm]

theorem rendered (chosen : (i,op) ∈ batch c ctx book input)
    (fallback : Dependency → String) :
    ((card i).op,some ((expected i).map (meaning names c ctx book input scope fallback))) =
    render names op (extra scope op) := by
  cases input <;>
    simp only [batch,send,List.mem_append,or_false,List.mem_cons,
      Prod.mk.injEq,moves,List.not_mem_nil] at chosen
  · rcases chosen with (((⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) | ⟨_,rfl,rfl⟩) | ⟨rfl,rfl⟩) <;> rfl
  · rcases chosen with (⟨rfl,rfl⟩ | ((⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) | ⟨_,rfl,rfl⟩)) <;> rfl
  · rcases chosen with ((⟨_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩) | ⟨_,rfl,rfl⟩) <;> rfl

open CodeC10N3xPlan (Attempt applyPlan)
open CodeQuoteEval (Table Scales)

def settle (file : CodeC10Image.File) (c : Config n) (ctx : Context n) (book : Book)
    (l : Ledger.State n) (sc : Nat → Option Nat) (scratch : Table) (depth : Nat) :
    Input n → Option (Plan n × Ledger.State n)
  | .deposit a b d => applyPlan file c sc book l ⟨ctx,.deposit a b d,scratch,depth⟩
  | .burn q => applyPlan file c sc book l ⟨ctx,.burn q,scratch,depth⟩
  | .claimFees dst => execute c ctx book l (.claimFees dst)
  | .tolerance bps => execute c ctx book l (.tolerance bps)

variable {l m : Ledger.State n} {sc : Nat → Option Nat} {scratch : Table} {depth : Nat}

theorem agrees (ok : Ready x) (precision : Scales c sc) :
    settle x.file c ctx book l sc scratch depth input = execute c ctx book l input := by
  cases input <;> simp only [settle,CodeC10N3xPlan.execution ok.prices.bodies precision] <;> rfl

/-- A reached writer, the publication service and a decoding of the values
at that site. A different visit can use a different heap and scratch bank. -/
structure Visit (α : Type) where
  job : Job
  goal : Goal
  state : CodeFacts.Bank
  algebra : CodeSelection.Algebra α
  host : CodePublish.Primitives α
  view : α → String
  fallback : Dependency → String

variable {α β : Type} {visits : Site → Visit α}

def Reached (x : Loaded) (names : Names n) (c : Config n) (ctx : Context n)
    (book : Book) (input : Input n) (scope : String) (i : Site) (v : Visit α) :=
  Activation x (card i) v.job present v.goal ∧
  CodeC10Values.Run x.file (profile v.job present) (entry v.job) (start (card i)) v.state ∧
  CodeC10Visible.Reads x v.job v.state v.algebra v.view
    (meaning names c ctx book input scope v.fallback) ∧
  CodeDelivery.Preserves (card i) v.algebra v.host v.view

def read (x : Loaded) (visits : Site → Visit α) (i : Site) :=
  let v := visits i
  (CodeC10Visible.observe x.file (card i) v.algebra v.host v.view).map fun pair =>
    (((card i).op,some pair.1),((card i).op,some pair.2))

def expectedPair (names : Names n) (scope : String) (op : Ledger.Op n) :=
  let packet := render names op (extra scope op)
  some (packet,packet)

theorem both (chosen : (i,op) ∈ batch c ctx book input)
    (hit : Reached x names c ctx book input scope i (visits i)) :
    read x visits i = expectedPair names scope op := by
  obtain ⟨activation,path,reads,preserves⟩ := hit
  obtain ⟨_,ds,found,answer⟩ := CodeC10Activation.exactPacket activation path reads preserves
  have same := Option.some.inj (found.symm.trans (binding activation).2.2)
  rw [same] at answer
  simp only [read,answer,Option.map_some,expectedPair,rendered chosen]

/-- An ordered observation for the sites selected by the positive
ledger legs. There is no assumption about equality of observed packets.
The correspondence between actual service visits and this list of
site identifiers is an external execution condition. -/
theorem ordered (ok : Ready x) (precision : Scales c sc)
    (ran : settle x.file c ctx book l sc scratch depth input = some (p,m))
    (hit : ∀ i ∈ (batch c ctx book input).map Prod.fst,
      Reached x names c ctx book input scope i (visits i)) :
    Ledger.run ctx.auth l p.ops = some m ∧
    ((batch c ctx book input).map Prod.fst).map (read x visits) =
      p.ops.map (expectedPair names scope) := by
  rw [agrees ok precision] at ran
  obtain ⟨source,posted⟩ := N3xExecution.executed.mp ran
  refine ⟨posted,?_⟩
  rw [← lines source,List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨site,operation⟩ member
  exact both member (hit site (List.mem_map.mpr ⟨_,member,rfl⟩))

theorem independent (ok : Ready x) (precision : Scales c sc)
    (ran : settle x.file c ctx book l sc scratch depth input = some (p,m))
    (otherScratch : Table) (otherDepth : Nat) (alt : Site → Visit β)
    (first : ∀ i ∈ (batch c ctx book input).map Prod.fst,
      Reached x names c ctx book input scope i (visits i))
    (second : ∀ i ∈ (batch c ctx book input).map Prod.fst,
      Reached x names c ctx book input scope i (alt i)) :
    settle x.file c ctx book l sc otherScratch otherDepth input = some (p,m) ∧
    ((batch c ctx book input).map Prod.fst).map (read x visits) =
      ((batch c ctx book input).map Prod.fst).map (read x alt) := by
  exact ⟨(agrees ok precision).trans ((agrees ok precision).symm.trans ran),
    (ordered ok precision ran first).2.trans (ordered ok precision ran second).2.symm⟩

end SoraSwap.CodeC10N3xBatch
