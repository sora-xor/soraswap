/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Policy

/-! Project named selectors and invocation policies from the authenticated C10
interface. Contract names here are local manifest keys. Deployment addresses,
active grants and the lifecycle transition are separate checks. -/
namespace SoraSwap.CodeC10Selectors

inductive Kind where
  | kotoage | view | hajimari | kaizen
  deriving DecidableEq, Repr

inductive Authorization where
  | anyone | permission (name : String) | runtimeLifecycle
  deriving DecidableEq, Repr

structure Row where
  contract : String
  selector : String
  pc : Nat
  kind : Kind
  authorization : Authorization
  deriving DecidableEq, Repr

def lookup (rows : List Row) (contract selector : String) : Option Row :=
  rows.find? fun r => r.contract == contract && r.selector == selector

/-- Ordinary named calls. Only nested calls can invoke a view, and neither
raw top-level nor nested calls can invoke lifecycle methods. -/
def ordinary (r : Row) (nested : Bool) : Option Authorization :=
  match r.kind with
  | .kotoage => some r.authorization
  | .view => if nested then some r.authorization else none
  | .hajimari | .kaizen => none

def resolve (rows : List Row) (contract selector : String) (nested : Bool) :
    Option Authorization := do
  ordinary (← lookup rows contract selector) nested

/-- Deployed ContractCall selection can additionally request a runtime
lifecycle transition. This alone does not authorize the transition. -/
def deployed (rows : List Row) (contract selector : String) :
    Option Authorization := do
  let r ← lookup rows contract selector
  match r.kind with
  | .hajimari | .kaizen => some .runtimeLifecycle
  | _ => ordinary r false

open AssetAccess (Entry Role)
open CodeC10Image (Root File header)
open CodeC10Policy (Loaded inventory Match)
open CodeC10Header (Header part next skip chars alpha)

def Row.name (r : Row) : String := r.contract ++ "." ++ r.selector

def expected : Role → Authorization
  | .assetOps => .permission "AssetOps"
  | .admin => .permission "Admin"
  | .oracle => .permission "Oracle"
  | .entry => .permission "Entry"
  | .anyone => .anyone
  | .initializer => .runtimeLifecycle

structure Table where
  seiyaku : String
  permissions : List String
  rows : List Row
  deriving DecidableEq

/-- Only the compact ASCII identifiers of the local contracts. -/
def identifier (s : Header) : Option String := do
  let (raw,rest) ← next s
  guard (rest.size == 0 && alpha (raw.raw % 256))
  return String.ofList (← chars raw.size raw.raw)

/-- A named permission in the local profile always has Instance scope.
Reject a chain import or an unrecognized discriminator. -/
def instanceName (s : Header) : Option String := do
  let (name,rest) ← next s
  let (scope,tail) ← next rest
  guard (tail.size == 0 && scope.size == 4 && scope.raw == 0)
  identifier name

def vectorRows {α : Type} (read : Header → Option α) : Nat → Header → Option (List α)
  | 0, s => if s.size = 0 then some [] else none
  | n+1, s => do
    let (row,rest) ← next s
    return (← read row) :: (← vectorRows read n rest)

def vector {α : Type} (read : Header → Option α) (s : Header) : Option (List α) := do
  let count := part s.raw 0 8
  guard (8 + count ≤ s.size)
  vectorRows read count ⟨s.size - 8,s.raw >>> 64⟩

def kind (s : Header) : Option Kind := do
  guard (s.size == 4)
  match s.raw with
  | 0 => some .kotoage
  | 1 => some .view
  | 2 => some .hajimari
  | 3 => some .kaizen
  | _ => none

/-- In particular, Anyone is exactly four zero bytes. Missing data does
not grant public access. The Permission payload contains one compact Name. -/
def authorization (s : Header) : Option Authorization := do
  guard (4 ≤ s.size)
  match part s.raw 0 4 with
  | 0 =>
    guard (s.size == 4)
    return .anyone
  | 1 =>
    let (name,tail) ← next ⟨s.size - 4,s.raw >>> 32⟩
    guard (tail.size == 0)
    return .permission (← identifier name)
  | 2 =>
    guard (s.size == 4)
    return .runtimeLifecycle
  | _ => none

/-- Keep the existing name/byte-PC reader for fields 0 and 12. Project
the EntryPointKind and EntrypointAuthorizationV1 from fields 1 and 6
of that same EmbeddedEntrypointDescriptor. -/
def descriptor (contract : String) (s : Header) : Option Row := do
  let (selector,pc) ← CodeHeader.entry s
  let (k,rest) ← next (← skip 1 s)
  let (a,_) ← next (← skip 4 rest)
  return ⟨contract,selector,pc,← kind k,← authorization a⟩

/-- The companion Certified proof validates the frame, ABI, checksum and
executable extents. Here we decode the additional interface fields. -/
def decode (contract : String) (h : Header) : Option Table := do
  let b := CodeC10Header.body h
  let (name,rest) ← next b
  let (permissions,_) ← next (← skip 4 rest)
  let (_,_,methods) ← CodeC10Header.interface b
  return ⟨← identifier name,← vector instanceName permissions,← vector (descriptor contract) methods⟩

def declared (t : Table) (r : Row) : Bool :=
  match r.kind,r.authorization with
  | .hajimari,.runtimeLifecycle => r.selector == "hajimari"
  | .kaizen,.runtimeLifecycle => r.selector == "kaizen"
  | .kotoage,.anyone | .view,.anyone => true
  | .kotoage,.permission n | .view,.permission n => decide (n ∈ t.permissions)
  | _,_ => false

def location (r : Row) := (r.contract,r.selector,r.pc)
def address (f : File) (root : Root) := (f.owner,root.method,root.address)

def project (x : Loaded) : Option Table := do
  let t ← decode x.file.owner (header x.file)
  guard (decide t.permissions.Nodup && t.rows.all (declared t) &&
    t.rows.map location == x.directory.map (address x.file))
  return t

def source (e : Entry) := (e.name,e.mutable,expected e.role)
def summary (r : Row) := (r.name,r.kind == .kotoage,r.authorization)

/-- Indices point into the sorted source bundle. The kernel checks the
actual values at every index, including the authorization and mutability. -/
def agrees (rows : List Row) (bundle : List Entry) (indices : List Nat) :=
  (rows.map fun r => some (summary r)) == indices.map ((bundle.map source)[·]?)

structure Aligned (x : Loaded) (t : Table) : Prop where
  decoded : decode x.file.owner (header x.file) = some t
  distinct : t.permissions.Nodup
  declarations : ∀ r ∈ t.rows, declared t r = true
  directory : t.rows.map location = x.directory.map (address x.file)

variable {files : List Loaded} {bundle : List Entry} {rows : List Row}
  {x : Loaded} {t : Table} {r : Row} {e : Entry} {u : Root}

theorem aligned (h : project x = some t) : Aligned x t := by
  simp only [project,Option.bind_eq_bind,Option.bind_eq_some_iff] at h
  obtain ⟨table,read,_,valid,eq⟩ := h
  cases eq
  simp only [guard] at valid
  split at valid
  · rename_i ok
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ok
    exact ⟨read,ok.1.1,ok.1.2,ok.2⟩
  · contradiction

theorem Aligned.instanceScope {n : String} (h : Aligned x t) (mem : r ∈ t.rows)
    (permission : r.authorization = .permission n) : n ∈ t.permissions := by
  have ok := h.declarations r mem
  cases k : r.kind <;> simp [declared,k,permission] at ok <;> exact ok

theorem unique {α : Type} {xs : List α} {a b : α} {name : α → String}
    (once : (xs.map name).Nodup) (left : a ∈ xs) (right : b ∈ xs)
    (same : name a = name b) : a = b := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.map_cons,List.nodup_cons] at once
    rcases List.mem_cons.mp left with rfl | l <;>
      rcases List.mem_cons.mp right with rfl | r
    · rfl
    · exact (once.1 (List.mem_map.mpr ⟨_,r,same.symm⟩)).elim
    · exact (once.1 (List.mem_map.mpr ⟨_,l,same⟩)).elim
    · exact ih once.2 l r

theorem found (once : (rows.map Row.name).Nodup) (mem : r ∈ rows) :
    lookup rows r.contract r.selector = some r := by
  unfold lookup
  cases h : rows.find? (fun v => v.contract == r.contract && v.selector == r.selector) with
  | none => exact (List.find?_eq_none.mp h r mem (by simp)).elim
  | some v =>
    have eq := List.find?_some h
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    exact congrArg some (unique once (List.mem_of_find?_eq_some h) mem
      (by simp only [Row.name,eq.1,eq.2]))

structure Verified (files : List Loaded) (bundle : List Entry) (rows : List Row) : Prop where
  control : CodeC10Policy.Verified files bundle
  names : (bundle.map Entry.name).Nodup
  selectors : (rows.map Row.name).Nodup
  methods : ∀ x ∈ files, ∃ t, Aligned x t ∧ t.rows ⊆ rows
  embedded : ∀ r ∈ rows, ∃ x ∈ files, ∃ t, Aligned x t ∧ r ∈ t.rows
  roles : ∀ r ∈ rows, ∃ e ∈ bundle, source e = summary r

theorem verified (control : CodeC10Policy.Verified files bundle)
    (tables : List Table) (indices : List Nat)
    (read : files.map project = tables.map some)
    (names : (bundle.map Entry.name).Nodup)
    (selectors : ((tables.flatMap Table.rows).map Row.name).Nodup)
    (roles : agrees (tables.flatMap Table.rows) bundle indices = true) :
    Verified files bundle (tables.flatMap Table.rows) := by
  refine ⟨control,names,selectors,?_,?_,?_⟩
  · intro y mem
    have seen := List.mem_map_of_mem (f := project) mem
    rw [read] at seen
    obtain ⟨table,hit,eq⟩ := List.mem_map.mp seen
    exact ⟨table,aligned eq.symm,fun _ m => List.mem_flatMap.mpr ⟨table,hit,m⟩⟩
  · intro row hit
    obtain ⟨table,mem,there⟩ := List.mem_flatMap.mp hit
    have seen := List.mem_map_of_mem (f := some) mem
    rw [← read] at seen
    obtain ⟨y,m,eq⟩ := List.mem_map.mp seen
    exact ⟨y,m,table,aligned eq,there⟩
  · intro row hit
    have seen := List.mem_map_of_mem (f := fun q => some (summary q)) hit
    rw [show (tables.flatMap Table.rows).map (fun q => some (summary q)) =
      indices.map ((bundle.map source)[·]?) from eq_of_beq roles] at seen
    obtain ⟨_,_,eq⟩ := List.mem_map.mp seen
    exact List.mem_map.mp (List.mem_of_getElem? eq)

/-- A selector identifies exactly the certified byte PC and the same
source plan used by the principal-write execution theorem. -/
structure Linked (rows : List Row) (r : Row) (x : Loaded) (u : Root) (e : Entry) : Prop where
  selected : lookup rows r.contract r.selector = some r
  contract : r.contract = x.file.owner
  selector : r.selector = u.method
  pc : r.pc = u.address
  checked : Match x.file u e
  name : e.name = r.name
  mutable : e.mutable = (r.kind == .kotoage)
  authorization : r.authorization = expected e.role
  interface : ∃ t, Aligned x t ∧ r ∈ t.rows

theorem Verified.link (h : Verified files bundle rows)
    (read : Aligned x t) (row : r ∈ rows) (member : r ∈ t.rows)
    (key : location r = address x.file u) (entry : e ∈ bundle) (pair : Match x.file u e) :
    Linked rows r x u e := by
  obtain ⟨a,mem,eq⟩ := h.roles r row
  simp only [source,summary,Prod.mk.injEq] at eq
  simp only [location,address,Prod.mk.injEq] at key
  have same : e.name = r.name := by rw [pair.named,Row.name,key.1,key.2.1]
  have id := unique h.names mem entry (eq.1.trans same.symm)
  subst a
  exact ⟨found h.selectors row,key.1,key.2.1,key.2.2,pair,same,eq.2.1,eq.2.2.symm,t,read,member⟩

theorem Verified.forRow (h : Verified files bundle rows) (row : r ∈ rows) :
    ∃ x ∈ files, ∃ u ∈ x.directory, ∃ e ∈ bundle, Linked rows r x u e := by
  obtain ⟨y,file,table,read,member⟩ := h.embedded r row
  have loc := List.mem_map_of_mem (f := location) member
  rw [read.directory] at loc
  obtain ⟨root,atRoot,eq⟩ := List.mem_map.mp loc
  have hit : (y.file,root) ∈ inventory files :=
    List.mem_flatMap.mpr ⟨y,file,List.mem_map_of_mem atRoot⟩
  obtain ⟨entry,mem,pair⟩ := h.control.methods _ _ hit
  exact ⟨y,file,root,atRoot,entry,mem,h.link read row member eq.symm mem pair⟩

theorem Verified.forEntry (h : Verified files bundle rows) (mem : e ∈ bundle) :
    ∃ r ∈ rows, ∃ x ∈ files, ∃ u ∈ x.directory, Linked rows r x u e := by
  obtain ⟨_,_,hit,pair⟩ := h.control.entries e mem
  obtain ⟨y,file,root⟩ := List.mem_flatMap.mp hit
  obtain ⟨v,atRoot,eq⟩ := List.mem_map.mp root
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  obtain ⟨table,read,sub⟩ := h.methods y file
  have loc := List.mem_map_of_mem (f := address y.file) atRoot
  rw [← read.directory] at loc
  obtain ⟨row,member,key⟩ := List.mem_map.mp loc
  exact ⟨row,sub member,y,file,v,atRoot,h.link read (sub member) member key mem pair⟩

theorem Verified.forLookup (h : Verified files bundle rows) {contract selector : String}
    (selected : lookup rows contract selector = some r) :
    r.contract = contract ∧ r.selector = selector ∧
    ∃ x ∈ files, ∃ u ∈ x.directory, ∃ e ∈ bundle, Linked rows r x u e := by
  have key := List.find?_some selected
  simp only [Bool.and_eq_true,beq_iff_eq] at key
  exact ⟨key.1,key.2,h.forRow (List.mem_of_find?_eq_some selected)⟩

theorem Linked.instanceScope (h : Linked rows r x u e) {n : String}
    (policy : r.authorization = .permission n) :
    ∃ t, decode x.file.owner (header x.file) = some t ∧ n ∈ t.permissions ∧ r ∈ t.rows := by
  obtain ⟨table,read,mem⟩ := h.interface
  exact ⟨table,read.decoded,read.instanceScope mem policy,mem⟩

theorem Linked.public (h : Linked rows r x u e) :
    r.authorization = .anyone ↔ e.role = .anyone := by
  rw [h.authorization]
  cases e.role <;> simp [expected]

theorem Linked.transaction (h : Linked rows r x u e) (mutates : e.mutable = true) :
    r.kind = .kotoage ∧
    deployed rows r.contract r.selector = some (expected e.role) ∧
    ∀ nested, resolve rows r.contract r.selector nested = some (expected e.role) := by
  have k := eq_of_beq (h.mutable.symm.trans mutates)
  simp [deployed,resolve,h.selected,k,ordinary,h.authorization]

/-- An actual declaration in field 5 of this CNTR carries the exact name
and the four-byte zero Instance discriminator with no further payload. -/
def InstanceScope (h : Header) (n : String) : Prop :=
  ∃ front permissions after i start field rest name scopes scope tail,
    skip 5 (CodeC10Header.body h) = some front ∧ next front = some (permissions,after) ∧
    i < part permissions.raw 0 8 ∧
    skip i ⟨permissions.size - 8,permissions.raw >>> 64⟩ = some start ∧
    next start = some (field,rest) ∧ next field = some (name,scopes) ∧
    identifier name = some n ∧ next scopes = some (scope,tail) ∧
    scope.size = 4 ∧ scope.raw = 0 ∧ tail.size = 0

theorem occurrence {s : Header} {k : Nat} {names : List String} {n : String}
    (read : vectorRows instanceName k s = some names) (hit : n ∈ names) :
    ∃ i < k, ∃ start field rest, skip i s = some start ∧ next start = some (field,rest) ∧
      instanceName field = some n := by
  induction k generalizing s names with
  | zero =>
    rw [vectorRows] at read
    split at read <;> simp_all
  | succ k ih =>
    simp only [vectorRows,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
    obtain ⟨⟨field,rest⟩,step,a,first,as,more,eq⟩ := read
    cases eq
    rcases List.mem_cons.mp hit with rfl | later
    · exact ⟨0,Nat.zero_lt_succ _,s,field,rest,rfl,step,first⟩
    obtain ⟨i,lt,start,item,tail,steps,atItem,perm⟩ := ih more later
    exact ⟨i+1,Nat.succ_lt_succ lt,start,item,tail,by simp [CodeHeader.skip,step,steps],
      atItem,perm⟩

theorem instanceBytes {h : Header} {contract n : String}
    (read : decode contract h = some t) (hit : n ∈ t.permissions) : InstanceScope h n := by
  simp only [decode,Option.bind_eq_bind,Option.bind_eq_some_iff] at read
  obtain ⟨⟨_,_⟩,step,front,four,⟨permissions,after⟩,atPermissions,_,_,_,_,_,vectorOK,_,_,eq⟩ := read
  cases eq
  simp only [vector,Option.bind_eq_bind,Option.bind_eq_some_iff] at vectorOK
  obtain ⟨_,_,all⟩ := vectorOK
  obtain ⟨i,lt,start,field,rest,steps,atField,permission⟩ := occurrence all hit
  simp only [instanceName,Option.bind_eq_bind,Option.bind_eq_some_iff] at permission
  obtain ⟨⟨name,scopes⟩,atName,⟨scope,tail⟩,atScope,_,valid,same⟩ := permission
  simp only [guard] at valid
  split at valid
  · rename_i ok
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    refine ⟨front,permissions,after,i,start,field,rest,name,scopes,scope,tail,
      ?_,atPermissions,lt,steps,atField,atName,same,atScope,ok.1.2,ok.2,ok.1.1⟩
    rw [CodeHeader.skip,step]
    exact four
  · contradiction

theorem Linked.instanceBytes (h : Linked rows r x u e) {n : String}
    (policy : r.authorization = .permission n) : InstanceScope (header x.file) n := by
  obtain ⟨_,read,member,_⟩ := h.instanceScope policy
  exact CodeC10Selectors.instanceBytes read member

end SoraSwap.CodeC10Selectors
