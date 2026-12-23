/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SponsorLocks
import SoraSwap.SponsorPool

/-! Project the authenticated authority's decoded direct and role
permissions onto the exact sponsor and global source asset. Preserve
the distinction between subject-scoped management and account equality. -/
namespace SoraSwap.SponsorMandate

open SigningFiles (Bytes)
open SponsorLocks (Key Rows Usage)
open FeeLedger (Layout)

inductive Life where
  | staged | paused | active | closing | closed
  deriving DecidableEq

inductive Action where
  | fund | withdraw
  deriving DecidableEq

inductive Permission where
  | manage (subject : Bytes)
  | transfer (account asset : Bytes)
  | definition (asset : Bytes)
  deriving DecidableEq

structure Identity where
  actor : Bytes
  direct : List Permission
  roles : List (List Permission)
  genesisBlock : Bool
  priorHashes : Bool

structure Program where
  sponsor : Bytes
  payout : Bytes
  life : Life
  scheduled : Bool
  deriving DecidableEq

structure Call where
  key : Key
  action : Action
  amount : Nat

def initial (i : Identity) := i.genesisBlock && !i.priorHashes

def grants (i : Identity) := i.direct ++ i.roles.flatten

def funding (i : Identity) (subject : Bytes → Bytes) (owner a : Bytes) :=
  initial i || i.actor == owner ||
    ((grants i).contains (.manage (subject owner)) &&
      ((grants i).contains (.transfer owner a) || (grants i).contains (.definition a)))

def eligible (i : Identity) (subject : Bytes → Bytes) (g : Program) (c : Call) :=
  match c.action with
  | .fund => funding i subject g.sponsor c.key.asset && g.life != Life.closing && g.life != Life.closed
  | .withdraw => i.actor == g.sponsor && (g.life == Life.paused || g.life == Life.closing) && !g.scheduled

def Has (i : Identity) (p : Permission) :=
  p ∈ i.direct ∨ ∃ r ∈ i.roles, p ∈ r

variable {i : Identity} {f : Bytes → Bytes} {g : Program} {c : Call} {p : Permission}

theorem sources : (grants i).contains p = true ↔ Has i p := by
  simp [grants,Has]

theorem delegated (act : c.action = .fund) (auth : eligible i f g c)
    (ordinary : initial i = false) (other : i.actor ≠ g.sponsor) :
    Has i (.manage (f g.sponsor)) ∧
      (Has i (.transfer g.sponsor c.key.asset) ∨ Has i (.definition c.key.asset)) := by
  simp only [eligible,act,funding,ordinary,Bool.or_eq_true,Bool.and_eq_true,sources,
    beq_iff_eq] at auth
  grind

theorem fund (act : c.action = .fund) :
    eligible i f g c = true ↔
      (i.genesisBlock = true ∧ i.priorHashes = false ∨ i.actor = g.sponsor ∨
        Has i (.manage (f g.sponsor)) ∧
          (Has i (.transfer g.sponsor c.key.asset) ∨ Has i (.definition c.key.asset))) ∧
      g.life ≠ .closing ∧ g.life ≠ .closed := by
  simp only [eligible,act,funding,initial,Bool.or_eq_true,Bool.and_eq_true,sources,
    beq_iff_eq,bne_iff_ne,Bool.not_eq_true']
  grind

theorem withdrawal (act : c.action = .withdraw) :
    eligible i f g c = true ↔ i.actor = g.sponsor ∧
      (g.life = .paused ∨ g.life = .closing) ∧ g.scheduled = false := by
  simp [eligible,act,and_assoc]

variable {n : Nat}

structure Context (n : Nat) where
  layout : Layout n
  identity : Identity
  subject : Bytes → Bytes
  program : Bytes → Option Program
  custody : Bytes
  peer : Fin n
  globalAsset : Bytes → Bool
  registered : Bytes → Bool
  leases : Rows
  usage : Usage
  authorize : Ledger.Admit n

def counterparty (g : Program) : Action → Bytes
  | .fund => g.sponsor
  | .withdraw => g.payout

def target (h : Context n) (a : Action) :=
  match a with
  | .fund => h.layout.gasPayer
  | .withdraw => h.peer

def source (h : Context n) (a : Action) :=
  match a with
  | .fund => h.peer
  | .withdraw => h.layout.gasPayer

def op (h : Context n) (c : Call) : Ledger.Op n :=
  ⟨h.layout.index c.key.asset,.transfer (source h c.action) (target h c.action) c.amount⟩

def accepts (h : Context n) (c : Call) :=
  (h.program c.key.program).any fun g =>
    eligible h.identity h.subject g c && h.globalAsset c.key.asset &&
    h.layout.owner h.layout.gasPayer == h.custody &&
    h.layout.owner h.peer == counterparty g c.action &&
    h.registered (h.layout.owner (target h c.action)) &&
    decide (0 < c.amount) && FeeDecimal.fits c.amount

variable {h : Context n}

theorem approved : accepts h c = true ↔ ∃ g, h.program c.key.program = some g ∧
    eligible h.identity h.subject g c ∧ h.globalAsset c.key.asset ∧
    h.layout.owner h.layout.gasPayer = h.custody ∧
    h.layout.owner h.peer = counterparty g c.action ∧
    h.registered (h.layout.owner (target h c.action)) ∧
    0 < c.amount ∧ FeeDecimal.Fits c.amount := by
  simp [accepts,Option.any_eq_true,and_assoc,FeeDecimal.fits_iff]

theorem payout (act : c.action = .withdraw) (ok : accepts h c) :
    ∃ g, h.program c.key.program = some g ∧ h.identity.actor = g.sponsor ∧
      (g.life = .paused ∨ g.life = .closing) ∧ g.scheduled = false ∧
      h.layout.owner (source h c.action) = h.custody ∧
      h.layout.owner (target h c.action) = g.payout ∧ h.registered g.payout := by
  obtain ⟨g,get,eligible,_,owner,peer,registered,_⟩ := approved.mp ok
  obtain ⟨auth,stage,schedule⟩ := (withdrawal act).mp eligible
  simp [act,counterparty] at peer
  simp [act,target,peer] at registered
  exact ⟨g,get,auth,stage,schedule,by simpa [act,source] using owner,by simpa [act,target] using peer,registered⟩

end SoraSwap.SponsorMandate
