/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.N3xExecution
import SoraSwap.AssetReplay

/-!
N3X attempts in one isolated ledger. The queue includes all proposed
instructions, even when the host will reject a later one. The journal
contains exactly the committed operations in order. Callers, grants and
optional request labels may change on every attempt.
-/
namespace SoraSwap.N3xJournal

open N3xExecution N3xExecution.Projection
open AssetAccess (Entry Op Reach approved origins origins_iff)
open SignedHistory (Row log)

variable {n : Nat}

inductive Key where
  | deposit | burn | fees | tolerance

def key : Input n → Key
  | .deposit .. => .deposit
  | .burn .. => .burn
  | .claimFees .. => .fees
  | .tolerance .. => .tolerance

def name : Key → String
  | .deposit => "n3x.n3x_hub.deposit_and_mint"
  | .burn => "n3x.n3x_hub.burn_and_redeem"
  | .fees => "n3x.n3x_hub.claim_fees"
  | .tolerance => "n3x.n3x_hub.set_target_tolerance_bps"

def kinds : Key → List Op
  | .deposit => [.transfer,.mint]
  | .burn => [.burn,.transfer]
  | .fees => [.transfer]
  | .tolerance => []

def compatible (k : Key) (e : Entry) : Bool :=
  e.name == name k && e.mutable && e.role == .assetOps &&
    e.plan.check (kinds k).contains && (kinds k).all fun op => !(e.plan.check (· != op))

def complete (bundle : List Entry) :=
  [Key.deposit,.burn,.fees,.tolerance].all fun k => bundle.any (compatible k)

def Linked (bundle : List Entry) (root : Key → Entry) :=
  ∀ k, root k ∈ bundle ∧ (root k).name = name k ∧ (root k).mutable ∧
    (root k).role = .assetOps ∧ ∀ op, Reach (root k).plan op ↔ op ∈ kinds k

variable {bundle : List Entry} {root : Key → Entry}

theorem roots (ok : complete bundle) : ∃ root, Linked bundle root := by
  have found (k : Key) : ∃ e ∈ bundle, compatible k e :=
    List.any_eq_true.mp (List.all_eq_true.mp ok k (by cases k <;> simp))
  refine ⟨fun k => Classical.choose (found k),?_⟩
  intro k
  have spec (e : Entry) (member : e ∈ bundle) (h : compatible k e) :
      e ∈ bundle ∧ e.name = name k ∧ e.mutable ∧ e.role = .assetOps ∧
      ∀ op, Reach e.plan op ↔ op ∈ kinds k := by
    simp only [compatible,Bool.and_eq_true,beq_iff_eq,AssetAccess.Plan.check_iff _ (kinds k).contains,
      List.contains_iff_mem,List.all_eq_true] at h
    obtain ⟨⟨⟨⟨label,writes⟩,role⟩,allowed⟩,hit⟩ := h
    refine ⟨member,label,writes,role,fun op => ⟨allowed op,fun present => ?_⟩⟩
    have yes := hit op present
    have mem : e.name ∈ origins [e] op := by simp [origins,yes]
    obtain ⟨entry,single,_,path⟩ := (origins_iff _).mp mem
    cases List.mem_singleton.mp single
    exact path
  exact spec _ (Classical.choose_spec (found k)).1 (Classical.choose_spec (found k)).2

def queue (c : Config n) (ctx : Context n) (s : Book) (k : Input n) : List (Ledger.Op n) :=
  ((prepare c ctx s k).map Plan.ops).getD []

open N3xLedger (send move)

private theorem sends {op : Ledger.Op n} {h : N3xLedger.Hub n} {src dst : Fin n} {x y z : Nat}
    (mem : op ∈ send h src dst x y z) : AssetTrace.kind op.action = .transfer := by
  have leg {coin amount} (hit : op ∈ move coin src dst amount) :
      AssetTrace.kind op.action = .transfer := by
    unfold move at hit
    split at hit
    · cases List.mem_singleton.mp hit; rfl
    · contradiction
  simp only [send,List.mem_append] at mem
  exact mem.elim (fun h => h.elim leg leg) leg

theorem proposed {c : Config n} {ctx : Context n} {s : Book} {k : Input n} {op : Ledger.Op n}
    (mem : op ∈ queue c ctx s k) : AssetTrace.kind op.action ∈ kinds (key k) := by
  cases k <;> simp only [queue,prepare] at mem <;> split at mem <;>
    simp only [Option.map_some,Option.map_none,Option.getD_some,Option.getD_none,
      depositPlan,burnPlan,claimPlan] at mem <;> try contradiction
  · rcases List.mem_append.mp mem with hit | hit
    · simp [sends hit,key,kinds]
    · cases List.mem_singleton.mp hit; simp [AssetTrace.kind,key,kinds]
  · rcases List.mem_append.mp mem with hit | hit
    · cases List.mem_singleton.mp hit; simp [AssetTrace.kind,key,kinds]
    · simp [sends hit,key,kinds]
  · simp [sends mem,key,kinds]

structure Attempt (n : Nat) where
  ctx : Context n
  input : Input n
  tag : Option CanonicalRequest.Accepted

def call (r : Key → Entry) (c : Config n) (s : Book) (x : Attempt n) : SignedHistory.Call n :=
  ⟨⟨r (key x.input),x.ctx.auth,queue c x.ctx s x.input⟩,x.tag⟩

theorem one (r : Key → Entry) (c : Config n) (s : Book) (l : Ledger.State n) (x : Attempt n) :
    let b := commit c x.ctx s l x.input
    let inv := (call r c s x).inv
    Ledger.commit x.ctx.auth l inv.ops = b.2 ∧
      ∀ tail, log l (call r c s x :: tail) =
        b.1.ops.map (Row.mk x.tag (r (key x.input))) ++ log b.2 tail := by
  dsimp only [call,commit,queue,execute,Ledger.commit]
  cases h : prepare c x.ctx s x.input with
  | none => simp [log,Ledger.run]
  | some p =>
    cases ran : Ledger.run x.ctx.auth l p.ops <;> simp [log,ran]

structure Report (n : Nat) where
  book : Book
  ledger : Ledger.State n
  paid : Nat
  calls : List (SignedHistory.Call n)
  journal : List (Row n)

def process (r : Key → Entry) (c : Config n) (s : Book) (l : Ledger.State n) :
    List (Attempt n) → Report n
  | [] => ⟨s,l,0,[],[]⟩
  | x :: xs =>
    let t := commit c x.ctx s l x.input
    let later := process r c t.1.book t.2 xs
    ⟨later.book,later.ledger,collected x.input t.1 + later.paid,call r c s x :: later.calls,
      t.1.ops.map (Row.mk x.tag (r (key x.input))) ++ later.journal⟩

theorem trace (link : Linked bundle root) (c : Config n) (s : Book) (l : Ledger.State n)
    (xs : List (Attempt n)) :
    let y := process root c s l xs
    AssetTrace.Mapped bundle (y.calls.map SignedHistory.Call.inv) ∧
      AssetTrace.execute l (y.calls.map SignedHistory.Call.inv) = y.ledger ∧
      log l y.calls = y.journal ∧
      ∀ paid, Invariant c s l paid → Invariant c y.book y.ledger (paid + y.paid) := by
  induction xs generalizing s l with
  | nil => exact ⟨(fun _ h => by cases h),rfl,rfl,fun _ h => h⟩
  | cons x xs ih =>
    let t := commit c x.ctx s l x.input
    let later := process root c t.1.book t.2 xs
    obtain ⟨mapped,ledger,logged,valid⟩ := ih t.1.book t.2
    obtain ⟨step,record⟩ := one root c s l x
    dsimp only [process,List.map_cons]
    refine ⟨?_,?_,?_,?_⟩
    · intro inv mem
      rcases List.mem_cons.mp mem with eq | more
      · subst inv
        have node := link (key x.input)
        exact ⟨node.1,fun _ hit => (node.2.2.2.2 _).mpr (proposed hit)⟩
      · exact mapped inv more
    · change AssetTrace.execute (Ledger.commit x.ctx.auth l (call root c s x).inv.ops)
        (later.calls.map SignedHistory.Call.inv) = later.ledger
      rw [step]
      exact ledger
    · rw [record,logged]
    · intro paid prior
      rw [← Nat.add_assoc]
      exact valid _ (preserved prior x.ctx x.input)

/-- Sum only net custody debits actually posted by claim_fees.
    Each row carries its own asset. The sum uses the hub's common unit. -/
def disbursed (vault : Fin n) (rows : List (Row n)) : Nat :=
  (rows.map fun row =>
    if row.entry.name = name .fees then
      Ledger.debit vault row.op.action - Ledger.credit vault row.op.action
    else 0).sum

private theorem append (vault : Fin n) (xs ys : List (Row n)) :
    disbursed vault (xs ++ ys) = disbursed vault xs + disbursed vault ys := by
  simp [disbursed]

private theorem payment (vault dst : Fin n) (sep : dst ≠ vault) (coin : Ledger.Asset)
    (q : Nat) (tag : Option CanonicalRequest.Accepted) (e : Entry) (label : e.name = name .fees) :
    disbursed vault ((move coin vault dst q).map (Row.mk tag e)) = q := by
  cases q <;> simp [disbursed,move,label,Ledger.debit,Ledger.credit,Ne.symm sep]

private theorem other (vault : Fin n) (ops : List (Ledger.Op n))
    (tag : Option CanonicalRequest.Accepted) (e : Entry) (label : e.name ≠ name .fees) :
    disbursed vault (ops.map (Row.mk tag e)) = 0 := by
  induction ops with
  | nil => rfl
  | cons o xs ih => simpa [disbursed,label] using ih

theorem claim_rows (link : Linked bundle root) (c : Config n) (s : Book) (l : Ledger.State n)
    (x : Attempt n) :
    let p := (commit c x.ctx s l x.input).1
    disbursed c.hub.vault (p.ops.map (Row.mk x.tag (root (key x.input)))) = collected x.input p := by
  obtain ⟨ctx,k,tag⟩ := x
  dsimp only [commit]
  cases ok : execute c ctx s l k with
  | none => cases k <;> rfl
  | some pair =>
    obtain ⟨p,m⟩ := pair
    cases k with
    | deposit => exact other _ _ _ _ (by rw [key,(link _).2.1]; decide)
    | burn => exact other _ _ _ _ (by rw [key,(link _).2.1]; decide)
    | tolerance => exact other _ _ _ _ (by rw [key,(link _).2.1]; decide)
    | claimFees a =>
      obtain ⟨⟨_,_,_,sep,_⟩,rfl,_⟩ := claim_iff.mp ok
      have pay := fun coin q => payment c.hub.vault a sep coin q tag _ (link .fees).2.1
      simp only [claimPlan,key,send,List.map_append,append,pay,collected,Option.getD_some,reserves]

theorem reconciled_fees (link : Linked bundle root) (c : Config n) (s : Book) (l : Ledger.State n)
    (xs : List (Attempt n)) :
    let y := process root c s l xs
    disbursed c.hub.vault y.journal = y.paid := by
  induction xs generalizing s l with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [process]
    rw [append,claim_rows link,ih]

/-- The fee total is the sum of successful claim return values only.
    Replay reconstructs the same ledger with separate positions for
    repeated asset definitions and equal transfers. -/
def Checked (bundle : List Entry) : Prop :=
  ∃ root, Linked bundle root ∧ ∀ {n : Nat} (c : Config n) (l : Ledger.State n)
    (xs : List (Attempt n)),
    let y := process root c emptyBook l xs
    disbursed c.hub.vault y.journal = y.paid ∧
      (l.supply c.hub.token = 0 → (∀ a, l.balance a c.hub.vault = c.hub.surplus a) →
        Invariant c y.book y.ledger (disbursed c.hub.vault y.journal)) ∧
      AssetTrace.Mapped bundle (y.calls.map SignedHistory.Call.inv) ∧
      AssetTrace.execute l (y.calls.map SignedHistory.Call.inv) = y.ledger ∧
      log l y.calls = y.journal ∧
      AssetReplay.replay l (y.journal.map Row.drop) = some y.ledger ∧
      (Ledger.Backed l → Ledger.Backed y.ledger) ∧
      (∀ coin, AssetHistory.Reconciled coin l y.ledger (y.journal.map Row.drop)) ∧
      ∀ before row after, y.journal = before ++ row :: after →
        AssetTrace.Attributed bundle row.entry row.op ∧
          AssetReplay.AdmittedAt l y.calls before row after

theorem checked (policy : approved bundle = true) (all : complete bundle) : Checked bundle := by
  obtain ⟨pick,link⟩ := roots all
  refine ⟨pick,link,?_⟩
  intro n c l xs
  let y := process pick c emptyBook l xs
  obtain ⟨mapped,ledger,logged,valid⟩ := trace link c emptyBook l xs
  obtain ⟨result,_,atRow⟩ := AssetReplay.checked policy l y.calls mapped
  have replay : AssetReplay.replay l (y.journal.map Row.drop) = some y.ledger := by
    rw [← logged, ← ledger]
    exact result
  obtain ⟨backed,flow⟩ := AssetReplay.reconciles replay
  have fees := reconciled_fees link c emptyBook l xs
  refine ⟨fees,?_,mapped,ledger,logged,replay,backed,flow,
    fun pre row post split => atRow pre row post (logged.trans split)⟩
  intro zero held
  rw [fees]
  simpa only [Nat.zero_add] using valid 0 (start zero held)

end SoraSwap.N3xJournal
