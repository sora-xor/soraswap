/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageProtection

/-!
An optional output for a reviewer. On failure emit nothing. On success
sort the distinct notices by address and fully qualified method. Prove
that the output reveals exactly the set of those targets, conditional on
fixed public snapshots and the trusted extraction and body codec.
-/
namespace SoraSwap.ImagePrivacy
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ComparedImages (Image)
open ImageDisclosure (Notice batch check verify Complete Issued)
open SignerTimeline (Population Event)
open MultiSigner (Directory Step events)
open SourceReplay (requests)
open SourceBatch (Inputs)

def name (a : Notice) := [a.address,a.method]

def le (a b : Notice) := decide (name a ≤ name b)

def ordered (rows : List (Option Notice)) := (rows.filterMap id).mergeSort le

def output (plan : Plan) (files : List Image) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (rows : List (Option Notice)) :=
  if rows.all (check plan files x store) then some (ordered rows) else none

def uses {p : Population} {n : Nat} (users : Directory)
    (s : Ledger.State n) (xs : List (Step p n)) (address method : String) :=
  ∃ key ∈ requests s xs, ∃ t, WriterBody.restore users key.1 key.2 = some t ∧
    t.address = address ∧ t.signature.root = method

variable {plan : Plan} {files : List Image} {x : Snapshot} {store : WriterArtifact.Snapshot}
  {p q : Population} {n m : Nat} {users other : Directory} {s : Ledger.State n} {z : Ledger.State m}
  {xs : List (Step p n)} {ys : List (Step q m)} {a b : Notice}

theorem ordered_mem {rows : List (Option Notice)} :
    a ∈ ordered rows ↔ some a ∈ rows := by
  rw [ordered,(List.mergeSort_perm _ _).mem_iff,List.mem_filterMap]
  simp

theorem distinct {rows : List (Option Notice)} (h : rows.Nodup) : (ordered rows).Nodup := by
  rw [ordered,(List.mergeSort_perm _ _).nodup_iff]
  induction rows with
  | nil => simp
  | cons item rest ih =>
    obtain ⟨absent,unique⟩ := List.nodup_cons.mp h
    cases item with
    | none => exact ih unique
    | some r =>
      rw [List.filterMap_cons_some (by rfl : id (some r) = some r),List.nodup_cons]
      exact ⟨by simpa using absent,ih unique⟩

theorem sorted (rows : List (Option Notice)) :
    (ordered rows).Pairwise (fun a b => le a b = true) := by
  apply List.pairwise_mergeSort
  · intro a b c ab bc
    exact decide_eq_true (Std.le_trans (of_decide_eq_true ab) (of_decide_eq_true bc))
  intro a b
  simp only [le,Bool.or_eq_true,decide_eq_true_eq]
  exact Std.le_total

def Bound (x : Snapshot) (store : WriterArtifact.Snapshot) (a : Notice) :=
  a.network = x.network ∧ AssetBindings.owners.lookup a.method = some a.contract ∧
    a.address = a.image.target.address ∧ ImageReview.localFile store a.image = true

theorem bound {key : RequestBook.Ticket} {log : List (Event p)}
    (h : Issued plan files x store users log key a) : Bound x store a := by
  obtain ⟨one,t,ok,restored,rfl,_,passed⟩ := h
  have root := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp passed).1).1).1
  obtain ⟨net,owner⟩ := of_decide_eq_true root
  exact ⟨net,owner,Option.some.inj ((SourceDirectory.recovered restored).2.2.symm.trans ok.address),
    ok.localImage⟩

theorem fixed (left : Bound x store a) (right : Bound x store b) (same : name a = name b) :
    a = b := by
  obtain ⟨net,owner,addr,first⟩ := left
  obtain ⟨net',owner',addr',second⟩ := right
  simp only [name,List.cons.injEq,and_true] at same
  have address := same.1
  have method := same.2
  have file := ImageSummary.unique first second (addr.symm.trans (address.trans addr'))
  rw [method] at owner
  have contract := Option.some.inj (owner.symm.trans owner')
  have network := net.trans net'.symm
  cases a
  cases b
  congr

theorem obtained (h : Complete plan files x store users s xs)
    (mem : a ∈ ordered (batch users s xs)) :
    Bound x store a ∧ uses users s xs a.address a.method := by
  obtain ⟨key,hit,issued⟩ := h.only a (ordered_mem.mp mem)
  refine ⟨bound issued,key,hit,?_⟩
  obtain ⟨_,t,_,restore,rfl,_⟩ := issued
  exact ⟨t,restore,rfl,rfl⟩

theorem appears (h : Complete plan files x store users s xs)
    (address method : String) :
    uses users s xs address method ↔
      ∃ a ∈ ordered (batch users s xs), a.address = address ∧ a.method = method := by
  constructor
  · rintro ⟨key,hit,t,restored,rfl,rfl⟩
    obtain ⟨a,mem,_,u,_,read,eq,_⟩ := h.each key hit
    obtain rfl := Option.some.inj (restored.symm.trans read)
    exact ⟨a,ordered_mem.mpr mem,by rw [eq]; rfl,by rw [eq]; rfl⟩
  rintro ⟨a,mem,rfl,rfl⟩
  exact (obtained h mem).2

theorem present (h : Complete plan files x store users s xs)
    (valid : Bound x store a) :
    a ∈ ordered (batch users s xs) ↔ uses users s xs a.address a.method := by
  refine ⟨fun mem => (obtained h mem).2,?_⟩
  intro hit
  obtain ⟨b,mem,addr,method⟩ := (appears h _ _).mp hit
  have eq := fixed (obtained h mem).1 valid (by rw [name,name,addr,method])
  rwa [← eq]

theorem accepted (h : Complete plan files x store users s xs) :
    output plan files x store (batch users s xs) = some (ordered (batch users s xs)) := by
  apply ite_eq_left
  apply List.all_eq_true.mpr
  intro item mem
  cases item with
  | none => exact False.elim (h.valid mem)
  | some a =>
    obtain ⟨_,_,_,_,_,_,_,_,passed⟩ := h.only a mem
    exact passed

theorem suppressed (env : Inputs n) (s : Ledger.State n) (xs : List (Step p n))
    (codec : ∀ j, p.fields j = BodyCodec.decode) :
    output plan files x store (batch env.users s xs) = none ↔
      ImageInspection.check plan files x store env s xs = false := by
  rw [output,ImageDisclosure.equivalent env s xs codec]
  split <;> simp_all

theorem same (first : Complete plan files x store users s xs)
    (second : Complete plan files x store other z ys) :
    output plan files x store (batch users s xs) = output plan files x store (batch other z ys) ↔
      ∀ address method, uses users s xs address method ↔ uses other z ys address method := by
  rw [accepted first,accepted second,Option.some.injEq]
  constructor
  · intro eq address method
    rw [appears first,appears second,eq]
  intro targets
  refine List.Perm.eq_of_pairwise ?_ (sorted _) (sorted _) ?_
  · intro a b inLeft inRight ab ba
    exact fixed (obtained first inLeft).1 (obtained second inRight).1
      (Std.le_antisymm (of_decide_eq_true ab) (of_decide_eq_true ba))
  apply (List.perm_ext_iff_of_nodup (distinct first.distinct) (distinct second.distinct)).mpr
  intro a
  constructor
  · intro hit
    obtain ⟨valid,used⟩ := obtained first hit
    exact (present second valid).mpr ((targets _ _).mp used)
  intro hit
  obtain ⟨valid,used⟩ := obtained second hit
  exact (present first valid).mpr ((targets _ _).mpr used)

open ImageProtection (Result)
open ComparedImages (Report)
open ImageImports (Port)
open MultiSigner (ledger)

def invoked {p : Population} {n : Nat} (s : Ledger.State n)
    (xs : List (Step p n)) (address method : String) :=
  ∃ l call tail post k req,
    xs = l ++ .invoke call :: tail ∧
    Ledger.run call.inv.auth (ledger s l) call.inv.ops = some post ∧ call.inv.ops ≠ [] ∧
    call.tag = some (k,req) ∧ SourceDirectory.address req.val = some address ∧
    call.inv.entry.name = method

variable {reports : List Report} {ports : List Port} {env : Inputs n} {env' : Inputs m}

theorem actual (h : Result plan files reports ports x store env s xs)
    (address method : String) :
    uses env.users s xs address method ↔ invoked s xs address method := by
  constructor
  · rintro ⟨key,mem,t,restored,rfl,rfl⟩
    obtain ⟨b,member,tag⟩ := List.mem_filterMap.mp mem
    obtain ⟨l,call,tail,post,cut,rfl,paid,active⟩ := EdHistory.occurrence member
    obtain ⟨k,req,seen,_,_,u,r,_,_,_,_,_,_,_,_,name,proof,_⟩ :=
      h.each l call tail post cut paid active
    have eq : (k,req.val) = key := Option.some.inj (by
      simpa only [PostedHistory.batch,seen,Option.map_some] using tag)
    subst key
    have sameTicket : u = t := Option.some.inj (proof.source.parsed.restored.symm.trans restored)
    subst u
    exact ⟨l,call,tail,post,k,req,cut,paid,active,seen,(SourceDirectory.recovered restored).2.2,
      name.trans proof.source.parsed.name⟩
  rintro ⟨l,call,tail,post,k,req,cut,paid,active,tag,addr,name⟩
  obtain ⟨j,submitted,tags,_,_,t,r,_,_,_,_,_,_,_,_,methodEq,proof,_⟩ :=
    h.each l call tail post cut paid active
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (tags.symm.trans tag))
  have hit : (j,submitted.val) ∈ requests s xs := by
    refine List.mem_filterMap.mpr ⟨PostedHistory.batch call,?_,by simp [PostedHistory.batch,tags]⟩
    rw [PostedHistory.occurrence cut paid active]
    exact List.mem_append_right _ List.mem_cons_self
  have recovered := SourceDirectory.recovered proof.source.parsed.restored
  exact ⟨_,hit,t,proof.source.parsed.restored,Option.some.inj (recovered.2.2.symm.trans addr),
    proof.source.parsed.name.symm.trans (methodEq.symm.trans name)⟩

theorem observable (left : Result plan files reports ports x store env s xs)
    (right : Result plan files reports ports x store env' z ys) :
    output plan files x store (batch env.users s xs) =
      output plan files x store (batch env'.users z ys) ↔
    ∀ address method, invoked s xs address method ↔ invoked z ys address method := by
  rw [same left.reviewed right.reviewed]
  simp only [actual left,actual right]

end SoraSwap.ImagePrivacy
