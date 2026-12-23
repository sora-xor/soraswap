/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeIntentRead
import SoraSwap.CodeIntentHistory

/-!
The deployment host supplies fresh storage, the two account arguments
and atomic store decisions. Initialization neither reads the ledger
nor transfers assets. Only the initializer writes the two account slots.
Authentication and restricting initialization to deployment belong to
the host. All subsequent calls here exclude the initializer.
-/
namespace SoraSwap.CodeIntentDeployment
open CodeIntentMachine (Cell Event Path Result)
open CodeIntentSpec (spec)
open CodeIntentDecode (writes)
open CodeIntentExecution (inspect actual)
open CodeIntentSelect (Frame Registry base select)
open CodeIntentHistory (Attempt Local accepted key packets funded run)
open CodePolicy (Loaded)
open Escrow (Config State Sound)
open EscrowExecution (Context Covered Separate reserved)
open EscrowExecution.Projection (initial)

variable {n : Nat}

structure Host (n : Nat) where
  store : Cell → Fin n → Bool

structure Installed (n : Nat) where
  config : Config n
  state : State n

def constructor (m : Registry) (template : Config n) (ctx : Context n)
    (vault treasury : Fin n) (l : Ledger.State n) :=
  base m {template with custody := vault, fees := treasury} ctx (initial l) 0 .init

/-- Match both the successful return and the complete list of observations.
Check symbolic roles before resolving either account argument. -/
def decode (f : Frame n) : Result → Option (Fin n × Fin n)
  | ⟨.returned [.raw 0],
      [.publish .vault,.publish .treasury,.test 0x5f .treasury .vault,
       .write (.lit 15) (.encoded 16 .vault),.write (.lit 35) (.encoded 16 .treasury)]⟩ =>
    some (f.custody,f.fees)
  | _ => none

def request (file : CodeImage.File) (m : Registry) (template : Config n) (ctx : Context n)
    (vault treasury : Fin n) (l : Ledger.State n) :=
  let f := constructor m template ctx vault treasury l
  (inspect file f).bind (decode f)

def deploy (file : CodeImage.File) (m : Registry) (host : Host n) (template : Config n)
    (ctx : Context n) (vault treasury : Fin n) (l : Ledger.State n) : Option (Installed n) := do
  let (a,b) ← request file m template ctx vault treasury l
  guard (host.store (.lit 15) a)
  guard (host.store (.lit 35) b)
  return ⟨{template with custody := a, fees := b},initial l⟩

variable {x : Loaded} {host : Host n} {template : Config n} {m : Registry} {ctx : Context n}
  {vault treasury : Fin n} {l : Ledger.State n} {d : Installed n}

/-- Even before the host makes any store decision, the complete symbolic
trace depends only on whether the two account arguments are equal. -/
theorem traced (image : CodeIntentImage.Checked x) (m : Registry) (template : Config n)
    (ctx : Context n) (vault treasury : Fin n) (l : Ledger.State n) :
    inspect x.file (constructor m template ctx vault treasury l) =
      some (spec (.init (decide (vault = treasury)))) := by
  rw [inspect,actual image]; rfl

theorem effects (image : CodeIntentImage.Checked x) (m : Registry) (template : Config n)
    (ctx : Context n) (vault treasury : Fin n) (l : Ledger.State n) :
    ∃ r, inspect x.file (constructor m template ctx vault treasury l) = some r ∧
      CodeIntentDecode.packets r.log = [] ∧
      if vault = treasury then r.final = .aborted 3 16 ∧ writes r.log = []
      else r.final = .returned [.raw 0] ∧
        writes r.log = [(.lit 15,.encoded 16 .vault),(.lit 35,.encoded 16 .treasury)] := by
  rw [traced image]
  by_cases same : vault = treasury <;> simp only [same,ite_true,ite_false,
    decide_true,decide_false] <;> exact ⟨_,rfl,rfl,rfl,rfl⟩

theorem decoded (image : CodeIntentImage.Checked x) (m : Registry) (template : Config n)
    (ctx : Context n) (vault treasury : Fin n) (l : Ledger.State n) :
    request x.file m template ctx vault treasury l =
      if vault = treasury then none else some (vault,treasury) := by
  simp only [request,traced image,Option.bind_some]
  by_cases same : vault = treasury <;> simp only [same,ite_true,ite_false,
    decide_true,decide_false] <;> rfl

theorem admitted (image : CodeIntentImage.Checked x) :
    deploy x.file m host template ctx vault treasury l = some d ↔
      vault ≠ treasury ∧ host.store (.lit 15) vault = true ∧ host.store (.lit 35) treasury = true ∧
      d = ⟨{template with custody := vault,fees := treasury},initial l⟩ := by
  by_cases same : vault = treasury
  · simp [deploy,decoded image,same]
  cases w : host.store (.lit 15) vault <;> cases f : host.store (.lit 35) treasury <;>
    simp [deploy,decoded image,same,guard,w,f,show (failure : Option Unit) = none from rfl]
  exact eq_comm

theorem started (image : CodeIntentImage.Checked x)
    (paid : deploy x.file m host template ctx vault treasury l = some d) :
    d.config.custody = vault ∧ d.config.fees = treasury ∧ d.config.custody ≠ d.config.fees ∧
    d.config.tick = template.tick ∧ d.state.ledger = l ∧ ∀ i, d.state.book i = none := by
  obtain ⟨different,_,_,rfl⟩ := (admitted image).mp paid
  exact ⟨rfl,rfl,different,rfl,rfl,fun _ => rfl⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
private theorem excludes (p : Path) (publicCall : p.action ≠ .init) :
    (writes (spec p).log).all (fun kv => kv.1 != .lit 15 && kv.1 != .lit 35) = true := by
  have all : CodeIntentSpec.paths.all (fun q =>
      q.action == .init ||
      (writes (spec q).log).all (fun kv => kv.1 != .lit 15 && kv.1 != .lit 35)) = true :=
    by decide +kernel
  have path := List.all_eq_true.mp all p (CodeIntentSpec.exhaustive p)
  simpa [publicCall] using path

theorem noEdit (image : CodeIntentImage.Checked x) {f : Frame n} {r : Result}
    (publicCall : f.method ≠ .init) (seen : inspect x.file f = some r)
    {k v : Cell} (mem : (k,v) ∈ writes r.log) : k ≠ .lit 15 ∧ k ≠ .lit 35 := by
  rw [inspect,actual image] at seen
  cases seen
  have h := excludes (select f) (by rw [CodeIntentSelect.entry]; exact publicCall)
  simpa using List.all_eq_true.mp h _ mem

/-- Last values of the two literal keys, including tentative writes
from traces which subsequently abort. -/
def slots (z : Option Cell × Option Cell) :
    List (Cell × Cell) → Option Cell × Option Cell
  | [] => z
  | (k,v) :: rest =>
    slots (if k = .lit 15 then some v else z.1,if k = .lit 35 then some v else z.2) rest

def observed (file : CodeImage.File) (frames : List (Frame n)) :=
  frames.flatMap fun f => ((inspect file f).map (fun r => writes r.log)).getD []

theorem immutable (image : CodeIntentImage.Checked x) (frames : List (Frame n))
    (publicCalls : ∀ f ∈ frames, f.method ≠ .init) (prior : Option Cell × Option Cell) :
    slots prior (observed x.file frames) = prior := by
  have disjoint : ∀ k v, (k,v) ∈ observed x.file frames → k ≠ .lit 15 ∧ k ≠ .lit 35 := by
    intro k v hit
    obtain ⟨f,mem,seen⟩ := List.mem_flatMap.mp hit
    cases result : inspect x.file f with
    | none => simp [result] at seen
    | some r => exact noEdit image (publicCalls f mem) result (by simpa [result] using seen)
  generalize observed x.file frames = log at disjoint ⊢
  induction log with
  | nil => rfl
  | cons pair log ih =>
    obtain ⟨k,v⟩ := pair
    obtain ⟨a,b⟩ := disjoint k v (by simp)
    rw [slots,ite_eq_right a,ite_eq_right b]
    exact ih (fun i j h => disjoint i j (List.mem_cons_of_mem _ h))

def after (file : CodeImage.File) (f : Frame n) (frames : List (Frame n)) :=
  slots (none,none) (((inspect file f).map (fun r => writes r.log)).getD [] ++ observed file frames)

theorem readback (image : CodeIntentImage.Checked x)
    (paid : deploy x.file m host template ctx vault treasury l = some d)
    (frames : List (Frame n)) (publicCalls : ∀ f ∈ frames, f.method ≠ .init)
    (viewer : Context n) (s : State n) (i : Nat) :
    after x.file (constructor m template ctx vault treasury l) frames =
      (some (.encoded 16 .vault),some (.encoded 16 .treasury)) ∧
    CodeIntentRead.config x.file (base m d.config viewer s i .config) = some (vault,treasury) := by
  obtain ⟨different,_,_,rfl⟩ := (admitted image).mp paid
  rw [after,traced image,decide_eq_false different]
  exact ⟨immutable image frames publicCalls _,(CodeIntentRead.fixed image _ _ _ _ _).1⟩

theorem fresh (l : Ledger.State n) : Local (initial l) := by simp [Local,initial]

private theorem empty (l : Ledger.State n) (coin : Ledger.Asset) (ids : List Nat) :
    reserved (initial l) coin ids = 0 := by
  induction ids <;> simp_all [reserved,initial,EscrowExecution.due]

/-- Failed attempts do not need to be included in the finite scope.
The opening custody balance may include a pre-existing surplus. -/
theorem reserve (c : Config n) (backed : Ledger.Backed l)
    (xs : List (Attempt n)) (coin : Ledger.Asset) (ids : List Nat) (distinct : ids.Nodup) :
    let result := run c (initial l) xs
    (∀ a ∈ accepted xs result.2, a.id ∈ ids) →
      result.1.ledger.balance coin c.custody = l.balance coin c.custody + reserved result.1 coin ids := by
  intro result all
  have sound : Sound c (initial l) := ⟨backed,by simp [initial]⟩
  have exactChange := CodeIntentHistory.surplus sound (by simp [Separate,initial]) _ coin ids distinct all
  unfold result at exactChange
  rw [CodeIntentHistory.omitRejected,empty] at exactChange
  exact exactChange

structure Maintained (file : CodeImage.File) (m : Registry) (c : Config n) (vault treasury : Fin n)
    (l : Ledger.State n) (xs : List (Attempt n)) (t : State n) (bits : List Bool) : Prop where
  bound : c.custody = vault
  fees : c.fees = treasury
  distinct : vault ≠ treasury
  localBook : Local t
  valid : Sound c t
  backed : Ledger.Backed t.ledger
  supply : t.ledger.supply = l.supply
  covered : Covered c t
  separate : Separate c t
  reserves : ∀ coin ids, ids.Nodup → (∀ a ∈ accepted xs bits, a.id ∈ ids) →
    t.ledger.balance coin vault = l.balance coin vault + reserved t coin ids
  decisions : bits.length = xs.length
  unique : ((accepted xs bits).map key).Nodup
  replay : CodeIntentHistory.replay c t l (accepted xs bits) = some t.ledger
  users : ∀ coin who, who ≠ vault →
    t.ledger.balance coin who + funded t coin who (accepted xs bits) =
      l.balance coin who + Accounting.sumFor coin (Ledger.credit who) (packets c t (accepted xs bits))
  final : ∀ a ∈ accepted xs bits, EscrowExecution.closing a.call → ∀ other action,
    EscrowExecution.Projection.execute .router c other t a.id action = none
  reads : ∀ ctx i, CodeIntentRead.config file (base m c ctx t i .config) = some (vault,treasury) ∧
    CodeIntentRead.query file m c ctx t i = some (CodeIntentRead.publicRow (t.book i))

theorem batch (image : CodeIntentImage.Checked x)
    (paid : deploy x.file m host template ctx vault treasury l = some d)
    (backed : Ledger.Backed l) (xs : List (Attempt n)) :
    let result := run d.config d.state xs
    Maintained x.file m d.config vault treasury l xs result.1 result.2 := by
  obtain ⟨different,_,_,rfl⟩ := (admitted image).mp paid
  let c := {template with custody := vault,fees := treasury}
  have localBook := fresh l
  have steps := CodeIntentHistory.history c (initial l) xs
  obtain ⟨sound,supply,covered,away⟩ := EscrowExecution.accounting backed steps
  refine ⟨rfl,rfl,different,CodeIntentHistory.localRun localBook c xs,sound,sound.1,supply,
    covered,away,reserve c backed xs,CodeIntentHistory.length ..,CodeIntentHistory.unique ..,
    CodeIntentHistory.replayExact ..,CodeIntentHistory.userBalance c (initial l) xs,?_,?_⟩
  · intro a hit close other action
    exact CodeIntentHistory.final (c := c) (s := initial l) (xs := xs) hit close other action
  · intro viewer i
    exact ⟨(CodeIntentRead.fixed image m c viewer _ i).1,CodeIntentRead.read image m c viewer _ i⟩

theorem verified {files : List Loaded} {roles : List AssetAccess.Entry}
    (bundle : CodeIntentImage.Bundle files roles) (member : x ∈ files)
    (owner : x.file.owner = CodeIntentBlocks.owner)
    (different : vault ≠ treasury)
    (write : host.store (.lit 15) vault = true) (fees : host.store (.lit 35) treasury = true)
    (m : Registry) (template : Config n) (ctx : Context n) (backed : Ledger.Backed l) :
    ∃ d, deploy x.file m host template ctx vault treasury l = some d ∧
      d.config.custody = vault ∧ d.config.fees = treasury ∧ d.state = initial l ∧
      ∀ xs, let result := run d.config d.state xs
            Maintained x.file m d.config vault treasury l xs result.1 result.2 := by
  have image := bundle.all x member owner
  let install : Installed n := ⟨{template with custody := vault,fees := treasury},initial l⟩
  have paid : deploy x.file m host template ctx vault treasury l = some install :=
    (admitted image).mpr ⟨different,write,fees,rfl⟩
  exact ⟨install,paid,rfl,rfl,rfl,batch image paid backed⟩

end SoraSwap.CodeIntentDeployment
