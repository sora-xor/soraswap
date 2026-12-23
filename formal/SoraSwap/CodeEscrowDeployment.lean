/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowInit
import SoraSwap.CodeEscrowRead
import SoraSwap.CodeEscrowBatch

/-!
Fresh conditional escrow deployments. The deployment host authenticates
the authority and supplies the single account argument, fresh storage,
atomic write and grant decisions, and the opening ledger. The checked
initializer binds the custody argument to storage and the permission
to the authority. All subsequent public calls use the same image.
-/
namespace SoraSwap.CodeEscrowDeployment
open CodePolicy (Loaded)
open CodeEscrowMachine (Cell Event Path interpret)
open CodeEscrowInit (checkFile permission)
open CodeEscrowDecode (writes inspect)
open CodeEscrowSelect (Frame base select)
open CodeEscrowHistory (Attempt Local accepted key packets funded)
open CodeEscrowBatch (run)
open Escrow (Config State Sound)
open EscrowExecution (Context Covered Separate reserved)
open EscrowExecution.Projection (initial)

variable {n : Nat}

/-- In the initializer ABI the symbolic taker cell holds the sole account
argument. It has no connection to the taker of any later offer. -/
def account (authority vault : Fin n) : Cell → Option (Fin n)
  | .taker => some vault
  | .authority => some authority
  | _ => none

structure Request (n : Nat) where
  custody : Fin n
  recipient : Fin n
  right : String
  deriving DecidableEq

/-- Require exactly one account write, two publications and the same two
operands at GRANT. Check their symbolic roles before resolving accounts,
even if both accounts happen to be equal. -/
def decode (file : CodeImage.File) (authority vault : Fin n) :
    List Event × Cell × Cell → Option (Request n)
  | ([.write (.lit 22) (.encoded 15 src),.publish who,.publish token],recipient,right) => do
    guard (src = .taker ∧ who = .authority ∧ token = .lit 30)
    guard (recipient = who ∧ right = token ∧ CodeEscrowInit.literal file)
    return ⟨← account authority vault src,← account authority vault recipient,permission⟩
  | _ => none

def request (file : CodeImage.File) (authority vault : Fin n) :=
  (CodeEscrowInit.run (CodeFillBlocks.slice file 1193 34)).bind (decode file authority vault)

structure Host (n : Nat) where
  store : Cell → Fin n → Bool
  grant : Fin n → String → Bool

structure Installed (n : Nat) where
  config : Config n
  recipient : Fin n
  right : String
  state : State n

/-- Both host decisions must succeed in the same deployment transaction.
The template supplies the other config parameters. Its previous custody
value cannot override the account written by the constructor. -/
def deploy (file : CodeImage.File) (host : Host n) (template : Config n)
    (authority vault : Fin n) (l : Ledger.State n) : Option (Installed n) := do
  guard (checkFile file)
  let req ← request file authority vault
  guard (host.store (.lit 22) req.custody)
  guard (host.grant req.recipient req.right)
  return ⟨{template with custody := req.custody},req.recipient,req.right,initial l⟩

variable {file : CodeImage.File} {x : Loaded} {host : Host n} {template : Config n}
  {authority vault : Fin n} {l : Ledger.State n} {d : Installed n}

theorem decoded (cert : CodeEscrowInit.Checked file) (authority vault : Fin n) :
    request file authority vault = some ⟨vault,authority,permission⟩ := by
  simp [request,cert.executed,CodeEscrowInit.events,decode,guard,cert.right,account]

theorem admitted (cert : CodeEscrowInit.Checked file) :
    deploy file host template authority vault l = some d ↔
      host.store (.lit 22) vault = true ∧ host.grant authority permission = true ∧
      d = ⟨{template with custody := vault},authority,permission,initial l⟩ := by
  have pass : checkFile file = true := by
    simp [checkFile,cert.root,cert.abi,cert.bound,cert.code,cert.right]
  cases write : host.store (.lit 22) vault <;> cases grant : host.grant authority permission <;>
    simp [deploy,guard,pass,decoded cert,write,grant,show (failure : Option Unit) = none from rfl]
  exact eq_comm

theorem started (paid : deploy file host template authority vault l = some d) :
    CodeEscrowInit.Checked file ∧ host.store (.lit 22) vault = true ∧
      host.grant authority permission = true ∧ d.config.custody = vault ∧
      d.recipient = authority ∧ d.right = permission ∧
      d.state.ledger = l ∧ ∀ i, d.state.book i = none := by
  by_cases pass : checkFile file = true
  · have cert := CodeEscrowInit.checked pass
    obtain ⟨write,grant,rfl⟩ := (admitted cert).mp paid
    exact ⟨cert,write,grant,rfl,rfl,rfl,rfl,fun _ => rfl⟩
  simp [deploy,pass,guard,show (failure : Option Unit) = none from rfl] at paid

/-- Track the raw last value of storage slot 22. The operation deliberately
includes tentative writes on abort paths. -/
def slot : Option Cell → List (Cell × Cell) → Option Cell
  | prior,[] => prior
  | prior,(k,v) :: rest => slot (if k = .lit 22 then some v else prior) rest

private theorem excludes (p : Path) :
    (CodeEscrowFootprint.edits p).all (fun kv => kv.1 != .lit 22) = true := by
  have all : CodeEscrowSpec.paths.all (fun q =>
      (CodeEscrowFootprint.edits q).all (fun kv => kv.1 != .lit 22)) = true := by decide +kernel
  exact List.all_eq_true.mp all p (CodeEscrowSpec.exhaustive p)

theorem noEdit (image : CodeEscrowImage.Checked x) {p : Path} {r : CodeEscrowMachine.Result}
    (seen : interpret x.file p = some r) {k v : Cell} (mem : (k,v) ∈ writes r.log) :
    k ≠ .lit 22 := by
  rw [(CodeEscrowFootprint.bounded image seen).2.1] at mem
  exact bne_iff_ne.mp (List.all_eq_true.mp (excludes p) _ mem)

private theorem untouched (z : List (Cell × Cell)) (rest : List (Cell × Cell)) (prior : Option Cell)
    (disjoint : ∀ k v, (k,v) ∈ z → k ≠ .lit 22) :
    slot prior (z ++ rest) = slot prior rest := by
  induction z with
  | nil => rfl
  | cons pair z ih =>
    obtain ⟨k,v⟩ := pair
    have separate := disjoint k v (by simp)
    rw [List.cons_append,slot,ite_eq_right separate]
    exact ih (fun a b h => disjoint a b (List.mem_cons_of_mem _ h))

def observations (file : CodeImage.File) (ps : List Path) :=
  ps.flatMap fun p => ((interpret file p).map (fun r => writes r.log)).getD []

theorem immutable (image : CodeEscrowImage.Checked x) (prior : Option Cell) (ps : List Path) :
    slot prior (observations x.file ps) = prior := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have result := CodeEscrowTrace.image image p
    simp only [observations,List.flatMap_cons,result,Option.map_some,Option.getD_some]
    rw [untouched _ _ _ (fun _ _ hit => noEdit image result hit)]
    exact ih

/-- The constructor's sole write survives every later public path,
including partial records, aborts, queries and repeated writes. -/
theorem custodySlot (cert : CodeEscrowInit.Checked x.file) (image : CodeEscrowImage.Checked x)
    (ps : List Path) :
    slot none (writes ((CodeEscrowInit.trace x.file).getD []) ++ observations x.file ps) =
      some (.encoded 15 .taker) := by
  rw [cert.stored]
  exact immutable image (some (.encoded 15 .taker)) ps

def observed (file : CodeImage.File) (frames : List (Frame n)) :=
  frames.flatMap fun f => ((inspect file f).map (fun r => writes r.log)).getD []

theorem liveSlot (cert : CodeEscrowInit.Checked x.file) (image : CodeEscrowImage.Checked x)
    (frames : List (Frame n)) :
    slot none (writes ((CodeEscrowInit.trace x.file).getD []) ++ observed x.file frames) =
      some (.encoded 15 .taker) := by
  have same : observed x.file frames = observations x.file (frames.map select) := by
    induction frames with
    | nil => rfl
    | cons f fs ih =>
      simp only [observed,observations,List.flatMap_cons,List.map_cons,inspect,
        CodeEscrowGuards.actual image,CodeEscrowTrace.image image] at ih ⊢
      rw [ih]
  rw [same]
  exact custodySlot cert image _

def readAccount (authority vault : Fin n) : Option Cell → Option (Fin n)
  | some (.encoded 15 src) => account authority vault src
  | _ => none

def after (file : CodeImage.File) (frames : List (Frame n)) :=
  slot none (writes ((CodeEscrowInit.trace file).getD []) ++ observed file frames)

/-- Read the last write under the constructor ABI and compare it with
the actual config query from an arbitrary later state. -/
theorem readback (image : CodeEscrowImage.Checked x)
    (paid : deploy x.file host template authority vault l = some d)
    (frames : List (Frame n)) (ctx : Context n) (s : State n) (i : Nat) :
    CodeEscrowRead.config x.file (base d.config ctx s i .config) =
      readAccount authority vault (after x.file frames) ∧
    readAccount authority vault (after x.file frames) = some vault := by
  obtain ⟨cert,_,_,bound,_⟩ := started paid
  rw [(CodeEscrowRead.fixed image d.config ctx s i).1,bound,after,liveSlot cert image]
  exact ⟨rfl,rfl⟩

theorem fresh (l : Ledger.State n) : Local (initial l) := by simp [Local,initial]

private theorem empty (l : Ledger.State n) (coin : Ledger.Asset) (ids : List Nat) :
    reserved (initial l) coin ids = 0 := by
  induction ids <;> simp_all [reserved,initial,EscrowExecution.due]

/-- Failed attempts do not need to be included in the finite scope.
The opening custody balance may include a pre-existing surplus. -/
theorem reserve (image : CodeEscrowImage.Checked x) (c : Config n) (l : Ledger.State n)
    (xs : List (Attempt n)) (coin : Ledger.Asset) (ids : List Nat) (distinct : ids.Nodup) :
    let result := run x.file c (initial l) xs
    (∀ a ∈ accepted xs result.2, a.id ∈ ids) →
      result.1.ledger.balance coin c.custody = l.balance coin c.custody + reserved result.1 coin ids := by
  rw [CodeEscrowBatch.history image (fresh l)]
  intro result all
  have exactChange := CodeEscrowHistory.surplus (fresh l) c _ coin ids distinct all
  unfold result at exactChange
  rw [CodeEscrowHistory.omitRejected,empty] at exactChange
  exact exactChange

structure Maintained (file : CodeImage.File) (c : Config n) (vault : Fin n)
    (l : Ledger.State n) (xs : List (Attempt n)) (t : State n) (bits : List Bool) : Prop where
  bound : c.custody = vault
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
  replay : CodeEscrowHistory.replay c t l (accepted xs bits) = some t.ledger
  users : ∀ coin who, who ≠ vault →
    t.ledger.balance coin who + funded coin who (accepted xs bits) =
      l.balance coin who + Accounting.sumFor coin (Ledger.credit who) (packets c t (accepted xs bits))
  final : ∀ a ∈ accepted xs bits, EscrowExecution.closing a.call → ∀ other action,
    CodeEscrowCommit.execute file c other t a.id action = none
  reads : ∀ ctx i, CodeEscrowRead.config file (base c ctx t i .config) = some vault ∧
    CodeEscrowRead.query file c ctx t i = some (CodeEscrowRead.publicRow (t.book i))

theorem batch (image : CodeEscrowImage.Checked x)
    (paid : deploy x.file host template authority vault l = some d)
    (backed : Ledger.Backed l) (xs : List (Attempt n)) :
    let result := run x.file d.config d.state xs
    Maintained x.file d.config vault l xs result.1 result.2 := by
  obtain ⟨cert,_,_,bound,_⟩ := started paid
  have start : d.state = initial l := by rw [((admitted cert).mp paid).2.2]
  rw [start]
  have localBook := fresh l
  have steps := CodeEscrowHistory.history d.config (initial l) xs
  obtain ⟨sound,supply,covered,away⟩ := EscrowExecution.accounting backed steps
  rw [CodeEscrowBatch.history image localBook]
  refine ⟨bound,CodeEscrowHistory.localRun localBook _ xs,sound,sound.1,supply,covered,away,
    ?_,CodeEscrowHistory.length ..,CodeEscrowHistory.unique ..,CodeEscrowHistory.replayExact ..,
    ?_,?_,?_⟩
  · intro coin ids distinct
    have noDrift := reserve image d.config l xs coin ids distinct
    rw [CodeEscrowBatch.history image localBook,bound] at noDrift
    exact noDrift
  · intro coin who other
    exact CodeEscrowHistory.userBalance d.config (initial l) xs coin who (bound ▸ other)
  · intro a hit close other action
    rw [CodeEscrowCommit.posted image
      (CodeEscrowBatch.atKey (CodeEscrowHistory.localRun localBook d.config xs) a.id)]
    exact CodeEscrowHistory.final hit close other action
  · intro ctx i
    rw [(CodeEscrowRead.fixed image d.config ctx _ i).1,bound,CodeEscrowRead.read image]
    exact ⟨rfl,rfl⟩

/-- Instantiate the constructor and subsequent writer proofs from the
same checked file in the subject. No agreement premise between the
caller and the supplied custody address is needed. -/
theorem verified {files : List Loaded} (bundle : CodeEscrowInit.Bundle files) (member : x ∈ files)
    (owner : x.file.owner = CodeEscrowBlocks.owner)
    (write : host.store (.lit 22) vault = true) (grant : host.grant authority permission = true)
    (template : Config n) (backed : Ledger.Backed l) :
    ∃ d, deploy x.file host template authority vault l = some d ∧
      d.config.custody = vault ∧ d.recipient = authority ∧ d.right = permission ∧
      d.state = initial l ∧
      (∀ frames : List (Frame n), readAccount authority vault (after x.file frames) = some vault) ∧
      ∀ xs, let result := run x.file d.config d.state xs
            Maintained x.file d.config vault l xs result.1 result.2 := by
  obtain ⟨image,cert⟩ := bundle x member owner
  let installation : Installed n :=
    ⟨{template with custody := vault},authority,permission,initial l⟩
  have paid : deploy x.file host template authority vault l = some installation :=
    (admitted cert).mpr ⟨write,grant,rfl⟩
  refine ⟨installation,paid,rfl,rfl,rfl,rfl,?_,batch image paid backed⟩
  intro frames
  rw [after,liveSlot cert image]
  rfl

end SoraSwap.CodeEscrowDeployment
