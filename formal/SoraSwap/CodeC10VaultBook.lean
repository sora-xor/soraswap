/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Cells
import SoraSwap.VaultBatch

/-! Check registered vault terms, accounting fields and the permanent
request table. Include unused names and the next insertion point.
The vault and request universes are supplied by the application. -/
namespace SoraSwap.CodeC10VaultBook
open VaultBatch (Registry Ready)
open CodeVaultDirectory (Directory project)
open CodeC10Cells (Claim Query Holds All Trust)
open AssetValues (Value)
open AssetABI (Kind)
open StatePoint (Store Proof commitment)
open StateRoot (Word)
open StateCell (Codec)
open PostedHistory (Policy)

structure Names (n v : Nat) where
  account : Fin n → String
  asset : Ledger.Asset → String
  strategy : Fin v → Nat

variable {n m v : Nat} {c : Registry n m v} {s t : Directory n m v}
    {d : Policy n} {names : Names n v} {k : Fin v} {i : Fin m}
    {codec : Codec} {db : Store} {ps : List Proof}

def owner := "vaults.manager"

def field (label : String) (key : Option Value) (kind : Kind)
    (fallback : Option Value := none) : Query :=
  ⟨⟨⟨label,key.map Value.kind,.scalar kind⟩,0,"",kind⟩,key,fallback⟩

def put (label : String) (key val : Value) : Claim :=
  ⟨field label (some key) val.kind,some val⟩

def count (c : Registry n m v) (asset : Ledger.Asset) :=
  ((List.finRange v).filter fun k => decide ((c.cfg k).underlying = asset)).length

def terms (names : Names n v) (c : Registry n m v) (k : Fin v) :=
  let cfg := c.cfg k
  let id := Value.name (c.name k)
  let coin := Value.asset (names.asset cfg.underlying)
  let share := Value.asset (names.asset cfg.share)
  [put "VaultOwner" id (.account (names.account cfg.owner)),
   put "VaultUnderlyingAsset" id coin,
   put "VaultShareAsset" id share,
   put "VaultCustodyAccount" id (.account (names.account cfg.custody)),
   put "VaultStrategyCode" id (.integer (names.strategy k)),
   put "VaultAsyncRedeem" id (.integer (if cfg.asynchronous then 1 else 0)),
   put "VaultByShareAsset" share id,
   put "UnderlyingAssetVaultCount" coin (.integer (count c cfg.underlying))]

def totals (c : Registry n m v) (s : Directory n m v) (k : Fin v) :=
  let id := Value.name (c.name k)
  let a := s.totals k
  let delay : Claim :=
    if (c.cfg k).asynchronous then
      ⟨field "VaultRedeemDelaySlots" (some id) .integer (some (.integer 1)),some (.integer a.delay)⟩
    else ⟨field "VaultRedeemDelaySlots" (some id) .integer,none⟩
  [put "VaultTotalAssets" id (.quantity a.assets),
   put "VaultTotalShares" id (.quantity a.shares),
   put "VaultPendingAssets" id (.quantity a.pending),delay]

def status : Vault.Status → Int
  | .waiting => 1
  | .paid => 2
  | .ready => 3

def request (names : Names n v) (c : Registry n m v) (s : Directory n m v) (i : Fin m) :=
  let id := some (Value.name (c.request i))
  let row := s.rows i
  [Claim.mk (field "RequestOwner" id .account) (row.map fun p => .account (names.account p.2.owner)),
   ⟨field "RequestVault" id .name,row.map fun p => .name (c.name p.1)⟩,
   ⟨field "RequestShares" id .quantity,row.map fun p => .quantity p.2.amount⟩,
   ⟨field "RequestClaimSlot" id .integer,row.map fun p => .integer p.2.due⟩,
   ⟨field "RequestStatus" id .integer,row.map fun _ => .integer (status (s.status i))⟩]

def counter (s : Directory n m v) : Claim :=
  ⟨field "NextRequestIndex" none .integer,some (.integer s.index.next)⟩

def entry (c : Registry n m v) (s : Directory n m v) (p : Nat) : Claim :=
  ⟨field "RequestByIndex" (some (.integer p)) .name,
    (s.index.byIndex p).map (fun i => .name (c.request i))⟩

def claims (names : Names n v) (c : Registry n m v) (s : Directory n m v) :=
  [counter s] ++ ((List.range s.index.next).map fun p => entry c s (p+1)) ++
  ((List.finRange v).flatMap fun k => terms names c k ++ totals c s k) ++
  (List.finRange m).flatMap (request names c s)

def agrees (names : Names n v) (d : Policy n) (cfg : Vault.Config n) : Bool :=
  decide (d.resolve.account (names.account cfg.owner) = some cfg.owner ∧
    d.resolve.account (names.account cfg.custody) = some cfg.custody ∧
    d.resolve.asset (names.asset cfg.underlying) = some cfg.underlying ∧
    d.resolve.asset (names.asset cfg.share) = some cfg.share ∧
    d.resolve.storage.scale cfg.underlying = cfg.scale.val)

def compatible (names : Names n v) (c : Registry n m v) (s : Directory n m v) (d : Policy n) :=
  (List.finRange v).all (fun k => agrees names d (c.cfg k)) &&
    (List.finRange m).all fun i => (s.rows i).all fun row =>
      decide (d.resolve.account (names.account row.2.owner) = some row.2.owner)

def check (codec : Codec) (names : Names n v) (c : Registry n m v) (s : Directory n m v)
    (d : Policy n) (root : Word) (ps : List Proof) :=
  compatible names c s d && CodeC10Cells.check codec owner c.address root (claims names c s) ps

structure Bound (codec : Codec) (names : Names n v) (c : Registry n m v) (s : Directory n m v)
    (d : Policy n) (db : Store) : Prop where
  ready : Ready c s
  config : ∀ k, agrees names d (c.cfg k) = true
  accounts : ∀ i row, s.rows i = some row →
    d.resolve.account (names.account row.2.owner) = some row.2.owner
  vault : ∀ k, All codec owner c.address db (terms names c k) ∧
    All codec owner c.address db (totals c s k)
  rows : ∀ i, All codec owner c.address db (request names c s i)
  next : Holds codec owner c.address db (counter s)
  index : ∀ p, 0 < p → p ≤ s.index.next → Holds codec owner c.address db (entry c s p)

theorem authenticated (ready : Ready c s) (trust : Trust db ps)
    (ok : check codec names c s d (commitment db) ps = true) :
    Bound codec names c s d db ∧ ps.map Proof.path =
      CodeC10Cells.paths codec c.address (claims names c s) ∧
    (ps.map Proof.path).Nodup ∧ StateJournal.verified (commitment db) ps = true := by
  obtain ⟨compatible',checked⟩ := Bool.and_eq_true_iff.mp ok
  simp only [compatible,Bool.and_eq_true,List.all_eq_true,Option.all_eq_true,
    decide_eq_true_eq] at compatible'
  obtain ⟨paths,distinct,all⟩ := CodeC10Cells.bound trust checked
  rw [claims,CodeC10Cells.append,CodeC10Cells.append,CodeC10Cells.append] at all
  obtain ⟨⟨⟨count',indexes⟩,each⟩,requests⟩ := all
  refine ⟨⟨ready,fun k => compatible'.1 k (List.mem_finRange _),
    fun i => compatible'.2 i (List.mem_finRange _),?_,?_,count' _ List.mem_cons_self,?_⟩,
    paths,distinct,((CodeC10Cells.accepted trust).mp checked).2.1⟩
  · intro k
    apply CodeC10Cells.append.mp
    exact fun h mem => each h (List.mem_flatMap.mpr ⟨k,List.mem_finRange _,mem⟩)
  · exact fun i h mem => requests h (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,mem⟩)
  · rintro (_|p) pos le
    · contradiction
    · exact indexes _ (List.mem_map.mpr ⟨p,List.mem_range.mpr le,rfl⟩)

theorem financial (ok : Bound codec names c s d db) (k : Fin v) :
    let a := s.totals k
    let cfg := c.cfg k
    All codec owner c.address db (totals c s k) ∧ a.assets = a.shares ∧
    s.ledger.supply cfg.share = a.shares ∧
    a.assets + a.pending ≤ s.ledger.balance cfg.underlying cfg.custody ∧
    a.pending = Vault.obligations (project s k) ∧
    Vault.quantum cfg = 10 ^ (28 - d.resolve.storage.scale cfg.underlying) := by
  have sound := (ok.ready.2 k).sound
  have scale := of_decide_eq_true (ok.config k)
  exact ⟨(ok.vault k).2,sound.oneToOne,sound.supply,sound.custody,sound.pending,
    by rw [scale.2.2.2.2]; rfl⟩

theorem funded (ok : Bound codec names c s d db) {r : Vault.Request n}
    (found : s.rows i = some (k,r)) (openRow : s.status i ≠ .paid) :
    All codec owner c.address db (request names c s i) ∧
    d.resolve.account (names.account r.owner) = some r.owner ∧
    0 < r.amount ∧ r.amount % Vault.quantum (c.cfg k) = 0 ∧
    (s.totals k).assets + r.amount ≤ s.ledger.balance (c.cfg k).underlying (c.cfg k).custody ∧
    Ledger.allowed s.ledger (c.cfg k).underlying (VaultRelease.payment (c.cfg k) r).action = true := by
  have row := CodeVaultDirectory.located.mpr found
  have unpaid : (project s k).status i ≠ .paid := by
    simp [project,CodeVaultDirectory.binding,found,openRow]
  exact ⟨ok.rows i,ok.accounts i _ found,((ok.ready.2 k).sound.terms i r row).1,
    VaultRelease.funded (ok.ready.2 k) row unpaid⟩

theorem address (ok : Bound codec names c s d db) {r : Vault.Request n}
    (found : s.rows i = some (k,r)) :
    ∃ p, s.index.byIndex p = some i ∧ 0 < p ∧ p < s.index.next ∧
      Holds codec owner c.address db
        ⟨field "RequestByIndex" (some (.integer p)) .name,some (.name (c.request i))⟩ ∧
      (∀ q, s.index.byIndex q = some i → q = p) ∧
      ∀ j, j ≠ k → (project s j).request i = none := by
  obtain ⟨⟨p,seen,unique⟩,other⟩ := CodeVaultDirectory.unique ok.ready.1
    (CodeVaultDirectory.located.mpr found)
  obtain ⟨pos,lt⟩ := CodeVaultIndex.Valid.bounds ok.ready.1 seen
  have stored := ok.index p pos (Nat.le_of_lt lt)
  simp only [entry,seen,Option.map_some] at stored
  exact ⟨p,seen,pos,lt,stored,unique,other⟩

theorem nextEmpty (ok : Bound codec names c s d db) :
    ∃ path, StateCell.path codec c.address "RequestByIndex" (some (.integer s.index.next)) =
      some path ∧ StatePoint.read db path = none := by
  have stored := ok.index _ ok.ready.1.positive (Nat.le_refl _)
  simp only [entry,CodeVaultIndex.Valid.unused ok.ready.1,Option.map_none] at stored
  obtain ⟨_,_,path,loc,h⟩ := CodeC10Cells.evidence stored
  exact ⟨path,loc,h.elim And.left (by rintro ⟨_,_,_,bad,_⟩; contradiction)⟩

theorem fixed (one : Bound codec names c s d db) (two : Bound codec names c t d db)
    (i : Fin m) :
    s.rows i = t.rows i ∧ (s.rows i ≠ none → s.status i = t.status i) := by
  have same (j : Nat) (lt : j < 5) :
      ((request names c s i)[j]'lt).expected = ((request names c t i)[j]'lt).expected := by
    have a := one.rows i _ (List.getElem_mem (l := request names c s i) (n := j) lt)
    have b := two.rows i _ (List.getElem_mem (l := request names c t i) (n := j) lt)
    have query : ((request names c s i)[j]'lt).query = ((request names c t i)[j]'lt).query := by
      match j with
      | 0 | 1 | 2 | 3 | 4 => rfl
      | _+5 => omega
    exact Option.some.inj (a.symm.trans (by rw [query]; exact b))
  have who := same 0 (by decide)
  have vault := same 1 (by decide)
  have shares := same 2 (by decide)
  have due := same 3 (by decide)
  have state := same 4 (by decide)
  cases h : s.rows i with
  | none =>
    cases g : t.rows i <;> simp [request,h,g] at who ⊢
  | some p =>
    cases g : t.rows i with
    | none => simp [request,h,g] at who
    | some q =>
      obtain ⟨k,a,amount,slot⟩ := p
      obtain ⟨j,b,quantity,deadline⟩ := q
      simp [request,h,g] at who vault shares due state
      have keq := c.vaults k j vault
      have ae := one.accounts i _ h
      have be := two.accounts i _ g
      have eq : a = b := Option.some.inj
        (ae.symm.trans ((congrArg d.resolve.account who).trans be))
      have stat : s.status i = t.status i := by
        cases x : s.status i <;> cases y : t.status i <;> simp [status,x,y] at state ⊢
      simp [keq,eq,shares,stat]
      omega

theorem sameTotals (one : Bound codec names c s d db) (two : Bound codec names c t d db)
    (k : Fin v) : s.totals k = t.totals k := by
  have x := (one.vault k).2
  have y := (two.vault k).2
  have eq (j : Nat) (h : j < 4) :
      ((totals c s k)[j]'h).expected = ((totals c t k)[j]'h).expected := by
    have a := x _ (List.getElem_mem (l := totals c s k) (n := j) h)
    have b := y _ (List.getElem_mem (l := totals c t k) (n := j) h)
    have query : ((totals c s k)[j]'h).query = ((totals c t k)[j]'h).query := by
      match j with
      | 0 | 1 | 2 => rfl
      | 3 => cases flag : (c.cfg k).asynchronous <;> simp [totals,flag]
      | _+4 => omega
    exact Option.some.inj (a.symm.trans (by rw [query]; exact b))
  have assets := eq 0 (by decide)
  have shares := eq 1 (by decide)
  have pending := eq 2 (by decide)
  have delay := eq 3 (by decide)
  have left := (one.ready.2 k).sound.delay
  have right := (two.ready.2 k).sound.delay
  cases h : (c.cfg k).asynchronous <;>
    simp [h,totals,project,put] at assets shares pending delay left right <;>
    cases a : s.totals k <;> cases b : t.totals k <;>
    simp [a,b] at assets shares pending left right ⊢ <;> grind

theorem sameIndex (one : Bound codec names c s d db) (two : Bound codec names c t d db) :
    s.index = t.index := by
  have next : s.index.next = t.index.next := by
    have eq := CodeC10Cells.unique one.next two.next
    simp at eq
    omega
  have each : s.index.byIndex = t.index.byIndex := by
    funext p
    by_cases used : s.index.byIndex p = none
    · rw [used]
      apply Classical.byContradiction
      intro present
      have bounds := (two.ready.1.dense p).mp (Ne.symm present)
      rw [← next] at bounds
      exact ((one.ready.1.dense p).mpr bounds) used
    · obtain ⟨pos,lt⟩ := (one.ready.1.dense p).mp used
      have bound := Nat.le_of_lt lt
      have a := one.index p pos bound
      rw [next] at bound
      have b := two.index p pos bound
      have eq := CodeC10Cells.unique a b
      cases j : s.index.byIndex p <;> cases k : t.index.byIndex p <;>
        simp [j,k] at eq ⊢
      exact c.unique _ _ eq
  cases a : s.index <;> cases b : t.index <;> simp [a,b] at next each ⊢
  exact ⟨next,each⟩

end SoraSwap.CodeC10VaultBook
