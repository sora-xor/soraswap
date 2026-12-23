/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FeeSchedule
import SoraSwap.ManifestFees

/-! Authorization for a direct sponsored executable. Preserve the wire
identity of a native instruction and the pinned code and entrypoint of
a contract call. A typed selector supplies an observed resolution at
the operation's index. Model acceptance only, including local refusal. -/
namespace SoraSwap.SponsorPolicy

open SigningFiles (Bytes)
open ManifestFees (Intent)
open FeeSchedule (max64)

inductive Op where
  | instruction (wire : Bytes) (asset : Option Bytes)
  | call (address code entry : Bytes)
  | ivm (code : Bytes) (proved : Bool)
  | multisig (action account : Bytes)
  deriving DecidableEq

inductive Selector where
  | instruction (wire : Bytes) (asset : Option Bytes)
  | call (address code : Bytes) (entries : List Bytes)
  | ivm (code : Bytes) (proved : Bool)
  | multisig (actions accounts : List Bytes)
  | enrolled (key : Nat)
  deriving DecidableEq

abbrev Observe := Nat → Nat → Option Bool

def test (obs : Observe) (i : Nat) : Selector → Op → Option Bool
  | .enrolled k, _ => obs k i
  | .instruction w a, .instruction v b => some (w == v && a.all (fun x => b == some x))
  | .call a h es, .call b g e => some (a == b && h == g && (es.isEmpty || es.contains e))
  | .ivm h p, .ivm g q => some (h == g && p == q)
  | .multisig acts ids, .multisig a id => some (acts.contains a && ids.contains id)
  | _, _ => some false

structure Rules where
  deny : List Selector
  allow : List Selector

def permits (rs : Rules) (obs : Observe) (i : Nat) (op : Op) :=
  (rs.deny.all fun s => test obs i s op == some false) &&
  (rs.allow.all fun s => (test obs i s op).isSome) &&
  rs.allow.any fun s => test obs i s op == some true

def authorized (rs : Rules) (obs : Observe) (ops : List Op) :=
  !ops.isEmpty && ops.zipIdx.all fun p => permits rs obs p.2 p.1

def Covered (rs : Rules) (obs : Observe) (i : Nat) (op : Op) :=
  (∀ s ∈ rs.deny, test obs i s op = some false) ∧
  (∀ s ∈ rs.allow, ∃ b, test obs i s op = some b) ∧
  ∃ s ∈ rs.allow, test obs i s op = some true

variable {rs : Rules} {obs : Observe} {ops : List Op} {i : Nat} {op : Op}

theorem contract {a b h g e : Bytes} {es : List Bytes} :
    test obs i (.call a h es) (.call b g e) = some true ↔
    a = b ∧ h = g ∧ (es = [] ∨ e ∈ es) := by
  simp [test,and_assoc]

theorem instruction {w v : Bytes} {a b : Option Bytes} :
    test obs i (.instruction w a) (.instruction v b) = some true ↔
    w = v ∧ (a = none ∨ a = b) := by
  cases a <;> simp [test] <;> grind

theorem permitted : permits rs obs i op = true ↔ Covered rs obs i op := by
  simp [permits,Covered,List.all_eq_true,List.any_eq_true,Option.isSome_iff_exists,and_assoc]

theorem batch : authorized rs obs ops = true ↔
    ops ≠ [] ∧ ∀ o j, (o,j) ∈ ops.zipIdx → Covered rs obs j o := by
  simp [authorized,List.all_eq_true,permitted]

theorem deny (mem : (op,i) ∈ ops.zipIdx) {s : Selector} (rule : s ∈ rs.deny)
    (hit : test obs i s op ≠ some false) : authorized rs obs ops = false := by
  exact Bool.eq_false_iff.mpr fun ok => hit (((batch.mp ok).2 _ _ mem).1 s rule)

theorem unresolved (mem : (op,i) ∈ ops.zipIdx) {k : Nat}
    (rule : Selector.enrolled k ∈ rs.allow ∨ Selector.enrolled k ∈ rs.deny)
    (failed : obs k i = none) : authorized rs obs ops = false := by
  apply Bool.eq_false_iff.mpr
  intro ok
  have h := (batch.mp ok).2 _ _ mem
  rcases rule with allow | deny
  · simpa [test,failed] using h.2.1 _ allow
  · simpa [test,failed] using h.1 _ deny

structure Lease where
  program : Bytes
  revision : Nat
  expiry : Nat

def blocks (p : Bytes) (v h : Nat) (l : Lease) :=
  l.program == p && decide (l.revision < v ∧ h ≤ l.expiry)

def drained (p : Bytes) (v h : Nat) (rows : List (Option Lease)) :=
  rows.all fun row => row.any fun l => !(blocks p v h l)

inductive Life where
  | active | inactive | closing | closed
  deriving DecidableEq

structure Program where
  lifecycle : Life
  active : Option Nat
  scheduled : Option (Nat × Nat)
  leases : List (Option Lease)

def usable (p : Bytes) (v h : Nat) (rows : List (Option Lease)) :=
  rows.all fun row => row.any fun l => !blocks p v h l || decide (l.expiry < max64)

def due (p : Bytes) (h : Nat) (g : Program) : Option (Option Nat) :=
  match g.scheduled with
  | none => some none
  | some (v,atBlock) =>
    if atBlock > h then some none else
    if usable p v h g.leases then some (if drained p v h g.leases then some v else none)
    else none

def active (p : Bytes) (v h : Nat) (g : Program) :=
  (due p h g).any fun d =>
    (g.lifecycle == .active || (d.isSome && g.lifecycle != .closing && g.lifecycle != .closed)) &&
    d.orElse (fun _ => g.active) == some v

variable {p : Bytes} {v h : Nat} {g : Program}

theorem activation : due p h g = some (some v) ↔
    (∃ k, g.scheduled = some (v,k) ∧ k ≤ h) ∧
    ∀ row ∈ g.leases, ∃ l, row = some l ∧
      (l.program ≠ p ∨ v ≤ l.revision ∨ l.expiry < h) := by
  have clean : drained p v h g.leases = true ↔
      ∀ row ∈ g.leases, ∃ l, row = some l ∧
        (l.program ≠ p ∨ v ≤ l.revision ∨ l.expiry < h) := by
    simp [drained,List.all_eq_true,Option.any_eq_true,blocks]
  have safe (d : drained p v h g.leases) : usable p v h g.leases := by
    unfold drained at d
    unfold usable
    simp only [List.all_eq_true,Option.any_eq_true,Bool.or_eq_true] at d ⊢
    intro r mem
    obtain ⟨l,eq,k⟩ := d r mem
    exact ⟨l,eq,.inl k⟩
  rw [← clean]
  cases e : g.scheduled with
  | none => simp [due,e]
  | some t =>
    obtain ⟨rev,k⟩ := t
    simp only [due,e]
    split <;> simp <;> grind

theorem activated : active p v h g = true ↔
    (due p h g = some none ∧ g.lifecycle = .active ∧ g.active = some v) ∨
    (due p h g = some (some v) ∧ g.lifecycle ≠ .closing ∧ g.lifecycle ≠ .closed) := by
  cases e : due p h g with
  | none => simp [active,e]
  | some k => cases k <;> cases a : g.lifecycle <;> simp [active,a,e] <;> grind

structure Request where
  program : Bytes
  revision : Nat
  user : Bytes
  height : Nat
  space : Option Nat
  intent : Intent
  ops : List Op

structure Policy where
  programs : Bytes → Option Program
  revisions : Bytes → Nat → Option (Bytes × Bool × Rules)
  enrolled : Bytes → Bytes → Bool
  route : Nat → Option Bytes
  privateRoot : Bool
  observe : Observe

def eligible (f : Policy) (q : Request) (defaults : Bool) :=
  f.enrolled q.program q.user ||
  (defaults && q.space.any fun ds => f.route ds == some q.program)

def resolve (f : Policy) (q : Request) :=
  !f.privateRoot && q.intent.sponsor == some (q.program,q.revision) &&
  (f.programs q.program).any (active q.program q.revision q.height) &&
  (f.revisions q.program q.revision).any fun (owner,defaults,rules) =>
    owner == q.program && eligible f q defaults && authorized rules f.observe q.ops

structure Approved (f : Policy) (q : Request) : Prop where
  permitted : f.privateRoot = false
  signed : q.intent.sponsor = some (q.program,q.revision)
  available : ∃ g, f.programs q.program = some g ∧ active q.program q.revision q.height g
  selected : ∃ defaults rules,
    f.revisions q.program q.revision = some (q.program,defaults,rules) ∧
    (f.enrolled q.program q.user ∨
      (defaults ∧ ∃ ds, q.space = some ds ∧ f.route ds = some q.program)) ∧
    authorized rules f.observe q.ops

theorem exact {f : Policy} {q : Request} : resolve f q = true ↔ Approved f q := by
  simp only [resolve,eligible,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    Option.any_eq_true,and_assoc,Prod.exists]
  constructor
  · rintro ⟨a,b,c,d,deflt,r,eq,h,u,v⟩
    subst d
    exact ⟨a,b,c,deflt,r,eq,u,v⟩
  · rintro ⟨a,b,c,d,r,eq,u,v⟩
    exact ⟨a,b,c,q.program,d,r,eq,rfl,u,v⟩

end SoraSwap.SponsorPolicy
