import Lean
import Iroha.Isi.Registry.PermissionGrants
import Iroha.Isi.Registry.PermissionInvariants
import Iroha.Isi.Registry.PermissionPolicy
import Iroha.Isi.Registry.PermissionSpecial
import Iroha.Isi.Asset.NumericState

/-!
SoraSwap permission sites in the Iroha Initial executor model. Assume the
configured owner and address snapshot, successful execution_account lookup,
Admin authorization result and faithful decoding of the contract's instruction.
The outer authority and the native executing subject are distinct inputs.
Theorems about contract authority require an actual contract runtime context.
-/
namespace SoraSwap.NativePermissions
open Iroha Iroha.Isi.Registry.Permissions
open Iroha.Isi.Registry.Metadata.Trigger (pinned)

abbrev W := World Iroha.Isi.Registry.Permissions.State

/-- This is the role branch of Iroha's effective permission check. -/
def viaRole (z : Authz) (a : AccountId) (p : Perm) : Bool :=
  (z.roles a).any fun r => match z.rolePerms r with
    | some ps => ps.contains p
    | none => false

/-- The cache and direct row presence bit may change. Role membership,
    role contents, the contract catalog and the numeric ledger cannot. -/
structure Effect (w v : W) (a : AccountId) (p : Perm) (give : Bool) : Prop where
  ledger : v.ledger = w.ledger
  catalog : v.fam.special = w.fam.special
  roles : v.authz.roles = w.authz.roles
  contents : v.authz.rolePerms = w.authz.rolePerms
  account : w.ledger.account a = true
  before : p ∈ w.authz.direct a ↔ give = false
  after : p ∈ v.authz.direct a ↔ give = true
  holds : v.authz.holds a p = (give || viaRole w.authz a p)
  other : ∀ b q, b ≠ a ∨ q ≠ p →
    (q ∈ v.authz.direct b ↔ q ∈ w.authz.direct b) ∧ v.authz.holds b q = w.authz.holds b q

variable {w v : W} {a actor subject : AccountId} {p : Perm} {give : Bool} {addr : Nat}

/-- GrantPermission.exec and RevokePermission.exec specialize this same
    command. Even genesis has no path past a failed token classification. -/
theorem admitted
    (ok : ((Cmd.direct give a p).exec actor).run w = .ok ((), v)) :
    ∃ rule, classify p = some rule ∧ (w.fam.genesis = true ∨
      delegated w actor p rule ⟨exchange give, some a⟩ = .ok true) := by
  rcases direct_authority ok with gen | ⟨rule, cls, auth⟩
  · cases h : classify p with
    | some rule => exact ⟨rule, rfl, .inl gen⟩
    | none =>
      have denied := admission_of_ok ok (false, .closed)
        (List.mem_append_right _ (by simp [delegationGuards, h]))
      contradiction
  · exact ⟨rule, cls, .inr auth⟩

private theorem effects
    (ok : ((Cmd.direct give a p).exec actor).run w = .ok ((), v))
    (ordinary : aliasIdempotent p = false) : Effect w v a p give := by
  have native := native_of_ok ok
  have account := native (w.ledger.account a, .notFound) (by
    simp only [Cmd.native]; exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have prior : p ∈ w.authz.direct a ↔ give = false := by
    cases give with
    | true =>
      have check := native (!((w.authz.direct a).contains p) || aliasIdempotent p, .alreadyExists)
        (by simp only [Cmd.native, if_true]; exact List.mem_append_right _ List.mem_cons_self)
      simpa [ordinary] using check
    | false =>
      have check := native ((w.authz.direct a).contains p, .notFound)
        (by simp only [Cmd.native, Bool.false_eq_true, if_false]; exact List.mem_append_right _ List.mem_cons_self)
      simpa using check
  have now : p ∈ v.authz.direct a ↔ give = true := by
    cases give <;> simpa using (direct_exact (b := a) (q := p) ok)
  have frame : v.ledger = w.ledger ∧ v.fam.special = w.fam.special ∧
      v.authz.roles = w.authz.roles ∧ v.authz.rolePerms = w.authz.rolePerms := by
    rw [((exec_ok ..).mp ok).2]
    simp only [Cmd.after]
    split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨ledger, catalog, roles, contents⟩ := frame
  refine ⟨ledger, catalog, roles, contents, account, prior, now, ?_, ?_⟩
  · have eq : (v.authz.direct a).contains p = give := by
      cases give <;> simpa using now
    rw [Authz.holds, eq, roles, contents]
    rfl
  · intro b q other
    refine ⟨?_, direct_no_escalation ok other⟩
    rw [direct_exact ok]
    rcases other with h | h <;> simp [h]

private theorem context_guard
    (ok : ((Cmd.direct give a p).exec actor).run w = .ok ((), v)) :
    w.fam.special.contractMutation w.ledger actor p = true := by
  apply admission_of_ok ok (_, .unauthorized)
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

private theorem payout_guard
    (ok : ((Cmd.direct give a p).exec actor).run w = .ok ((), v)) :
    ∀ g ∈ payoutGuards w give (some a) p, g.1 = true := by
  intro g mem
  exact native_of_ok ok g (List.mem_append_left _
    (List.mem_append_left _ (List.mem_append_right _ mem)))

/-- A fourth element is a wire identity, retained in the direct table even
    though the fee guard checks the normalized three-component asset scope. -/
theorem asset_shape
    (ok : ((Cmd.direct give a p).exec actor).run w = .ok ((), v))
    (name : p.name = "CanTransferAsset") (head : p.scope.head? = some subject.id) :
    ∃ d b, p.scope = [subject.id,d,b] ∨ ∃ wire, p.scope = [subject.id,d,b,wire] := by
  have valid : Fee.transferOwner w.fam.fee w.ledger p ≠ .error .malformed := by
    intro err
    have guard := payout_guard ok
    simp [payoutGuards, name, err] at guard
  rcases p with ⟨n, sc⟩
  change n = _ at name
  subst n
  rcases sc with _ | ⟨x, rest⟩
  · contradiction
  simp at head
  subst x
  rcases rest with _ | ⟨d, _ | ⟨b, _ | ⟨wire, _ | ⟨extra, tail⟩⟩⟩⟩
  · exact False.elim (valid rfl)
  · exact False.elim (valid rfl)
  · exact ⟨d, b, .inl rfl⟩
  · exact ⟨d, b, .inr ⟨wire, rfl⟩⟩
  · exact False.elim (valid rfl)

/-- Address and grantee are configuration reads, never JSON inputs. -/
inductive Site where
  | routerToPool | hooksToRouter | factoryToExecutor | executorToPool

structure Deployment where
  owner : Site → AccountId
  destination : Site → Nat

def grantee (w : W) (d : Deployment) (site : Site) : AccountId :=
  w.fam.special.contracts.subjectId (d.destination site)

def dispatch (give : Bool) (actor dst : AccountId) (p : Perm) :=
  if give then GrantPermission.exec actor dst p else RevokePermission.exec actor dst p

private theorem dispatch_eq (give : Bool) (actor dst : AccountId) (p : Perm) :
    dispatch give actor dst p = (Cmd.direct give dst p).exec actor := by
  cases give <;> rfl

def setNested (w : W) (d : Deployment) (site : Site) (admin : Bool)
    (origin actor : AccountId) (p : Perm) (give : Bool) : Except Err (Unit × W) :=
  if admin && origin == d.owner site && p.name == "CanTransferAsset" then
    (dispatch give actor (grantee w d site) p).run w
  else .error .unauthorized

theorem nested {d : Deployment} {site : Site} {admin : Bool} {origin : AccountId}
    (ok : setNested w d site admin origin actor p give = .ok ((), v))
    (ctx : w.fam.special.contractContext = some (addr, subject)) :
    admin = true ∧ origin = d.owner site ∧ p.name = "CanTransferAsset" ∧
    actor = subject ∧ w.fam.special.contracts.subjectId addr = subject ∧
    (∃ d b, p.scope = [subject.id,d,b] ∨ ∃ wire, p.scope = [subject.id,d,b,wire]) ∧
    w.fam.special.liveSubject w.ledger addr subject = true ∧
    grantee v d site = grantee w d site ∧ Effect w v (grantee w d site) p give := by
  rw [setNested, dispatch_eq] at ok
  split at ok
  · rename_i guards
    simp only [Bool.and_eq_true, beq_iff_eq] at guards
    obtain ⟨⟨ha, ho⟩, name⟩ := guards
    have effect := effects ok (by rw [aliasIdempotent, name]; rfl)
    have accepted := context_guard ok
    simp [Special.contractMutation, ctx, name] at accepted
    split at accepted
    · contradiction
    rename_i identifies
    simp at identifies
    change (p.scope.head? == some subject.id && w.fam.special.liveSubject w.ledger addr subject) = true at accepted
    simp at accepted
    exact ⟨ha, ho, name, identifies.1, identifies.2, asset_shape ok name accepted.1, accepted.2,
      by rw [grantee, effect.catalog]; rfl, effect⟩
  · contradiction

/-- A pinned treasury payout cannot be voluntarily revoked from its vault. -/
theorem pinned_transfer
    (ok : ((Cmd.direct give a p).exec actor).run w = .ok ((), v))
    (name : p.name = "CanTransferAsset") (vault : AccountId)
    (pin : Fee.transferOwner w.fam.fee w.ledger p = .ok (some vault)) :
    a = vault ↔ give = true := by
  have guard := payout_guard ok
  cases give <;> simp [payoutGuards, name, pin] at guard ⊢ <;> exact guard

inductive Constructor where
  | pool | hooks | perps | escrow

def Constructor.trigger : Constructor → String
  | .pool => "soraswap_range_governor_tick"
  | .hooks => "soraswap_twamm_tick"
  | .perps => "soraswap_perps_lifecycle_tick"
  | .escrow => "soraswap_escrow_settle"

def Constructor.token (c : Constructor) (encode : String → Nat) : Perm :=
  ⟨match c with | .escrow => "CanExecuteTrigger" | _ => "CanModifyTriggerMetadata",
   [encode c.trigger]⟩

/-- The recipient of the four constructor grants is context::authority().
    Native authorization depends on the executing contract and trigger owner.
    The successful grant itself cannot change those bindings. -/
theorem constructor_grant (c : Constructor) (encode : String → Nat) (origin : AccountId)
    (ok : (GrantPermission.exec actor origin (c.token encode)).run w = .ok ((), v))
    (ctx : w.fam.special.contractContext = some (addr, subject)) :
    actor = subject ∧ w.fam.special.contracts.subjectId addr = subject ∧
    w.fam.special.liveSubject w.ledger addr subject = true ∧
    w.fam.special.triggerOwner (encode c.trigger) = some subject ∧
    pinned w.fam.special.triggerState (encode c.trigger) = false ∧
    Effect w v origin (c.token encode) true := by
  have effect := effects ok (by cases c <;> rfl)
  have accepted := context_guard ok
  have guard := payout_guard ok
  have selected : ["CanModifyTriggerMetadata", "CanExecuteTrigger"].contains (c.token encode).name = true :=
    by cases c <;> rfl
  have other : (c.token encode).name ≠ "CanUseContractPermission" ∧
      (c.token encode).name ≠ "CanTransferAsset" := by cases c <;> simp [Constructor.token]
  have head : (c.token encode).scope.head? = some (encode c.trigger) := rfl
  simp only [Special.contractMutation, ctx, selected, head, beq_eq_false_iff_ne.mpr other.1,
    beq_eq_false_iff_ne.mpr other.2, Bool.false_eq_true, if_false, if_true] at accepted
  split at accepted
  · contradiction
  rename_i identifies
  simp at identifies
  change (w.fam.special.liveSubject w.ledger addr subject &&
    w.fam.special.triggerOwner (encode c.trigger) == some subject) = true at accepted
  simp at accepted
  refine ⟨identifies.1, identifies.2, accepted.1, accepted.2, ?_, effect⟩
  cases c <;> simpa [payoutGuards, Constructor.token] using guard

/-! ## Canonical scope correspondence

The registry and numeric handler use different abstract encodings of the
same balance key. A raw Authz table cannot be shared blindly. The numeric
result assumes aligned typed reads, separately in each snapshot. -/

open Iroha.Isi.Asset.Numeric (sourceAuthority tokenKey)

def registryToken (k : AssetKey) : Perm :=
  ⟨"CanTransferAsset", [k.account.id, k.definition.id,
    match k.scope with | .global => 0 | .dataspace d => d.id + 1]⟩

def numericToken (k : AssetKey) : Perm := ⟨"CanTransferAsset", tokenKey k⟩

def wide (k : AssetKey) : Perm := ⟨"CanTransferAssetWithDefinition", [k.definition.id]⟩

theorem different_encodings (k : AssetKey) : registryToken k ≠ numericToken k := by
  rcases k with ⟨a, d, _ | ds⟩ <;> simp [registryToken, numericToken, tokenKey]

theorem same_bucket (j k : AssetKey) :
    (registryToken j = registryToken k ↔ j = k) ∧ (numericToken j = numericToken k ↔ j = k) := by
  rcases j with ⟨⟨a⟩, ⟨d⟩, _ | ⟨x⟩⟩ <;>
    rcases k with ⟨⟨b⟩, ⟨e⟩, _ | ⟨y⟩⟩ <;> simp [registryToken, numericToken, tokenKey]
  cases x; cases y; simp

abbrev NumericWorld := Iroha.Isi.Asset.Numeric.W

/-- Boundary assumption on the two projections of a single World. This is
    about canonical permissions only. The optional fourth wire component is
    not silently equated with the three-component direct grant. -/
structure Aligned (r : W) (n : NumericWorld) : Prop where
  ledger : n.ledger = r.ledger
  bucket : ∀ b k, n.authz.holds b (numericToken k) = r.authz.holds b (registryToken k)
  definition : ∀ b k, n.authz.holds b (wide k) = r.authz.holds b (wide k)

private theorem role_check (z : Authz) (rs : List RoleId) (p q : Perm) :
    (rs.any fun r => (z.rolePerms r).any (fun ps => ps.contains p || ps.contains q)) =
    ((rs.any fun r => match z.rolePerms r with | some ps => ps.contains p | none => false) ||
     (rs.any fun r => match z.rolePerms r with | some ps => ps.contains q | none => false)) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.any_cons, ih]
    cases z.rolePerms r <;> simp only [Option.any, Bool.false_or] <;> ac_rfl

private theorem read_authority {r : W} {n : NumericWorld} (view : Aligned r n)
    (b : AccountId) (k : AssetKey) (existsAccount : r.ledger.account b = true) :
    sourceAuthority n b k = (b == k.account ||
      r.authz.holds b (registryToken k) || r.authz.holds b (wide k)) := by
  rw [← view.bucket, ← view.definition]
  simp only [sourceAuthority, view.ledger, existsAccount, Bool.true_and, role_check, Authz.holds,
    numericToken, wide]
  ac_rfl

/-- Revoking the exact canonical token can leave owner, role or
    definition-wide authority. An unrelated transfer check cannot change. -/
theorem transfer_check {k : AssetKey} {old new : NumericWorld}
    (effect : Effect w v a (registryToken k) give) (pre : Aligned w old) (post : Aligned v new) :
    sourceAuthority new a k = (a == k.account || (give || viaRole w.authz a (registryToken k)) ||
      w.authz.holds a (wide k)) ∧
    ∀ b j, w.ledger.account b = true → b ≠ a ∨ j ≠ k →
      sourceAuthority new b j = sourceAuthority old b j := by
  have general (b j) : v.authz.holds b (wide j) = w.authz.holds b (wide j) :=
    (effect.other b (wide j) (.inr (by simp [wide, registryToken]))).2
  constructor
  · rw [read_authority post a k (by rw [effect.ledger]; exact effect.account),
      effect.holds, general]
  · intro b j live other
    have distinct : b ≠ a ∨ registryToken j ≠ registryToken k := by
      simpa only [ne_eq, (same_bucket j k).1] using other
    rw [read_authority post b j (by rwa [effect.ledger]), read_authority pre b j live,
      (effect.other b _ distinct).2, general]

end SoraSwap.NativePermissions

open Lean in
run_elab do
  for name in #[`SoraSwap.NativePermissions.admitted, `SoraSwap.NativePermissions.asset_shape,
      `SoraSwap.NativePermissions.nested, `SoraSwap.NativePermissions.pinned_transfer,
      `SoraSwap.NativePermissions.constructor_grant, `SoraSwap.NativePermissions.different_encodings,
      `SoraSwap.NativePermissions.same_bucket, `SoraSwap.NativePermissions.transfer_check] do
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  logInfo "Checked nested permissions and constructor grants against Iroha handler models"
