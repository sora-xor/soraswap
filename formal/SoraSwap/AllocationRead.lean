/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Privacy

/-!
Trader allocation route. A selector pairs a reviewed field with a name,
before JSON quoting. Assume faithful name validation, quoting, parsing and
Torii lookup. The projection records exact JSON shape and type checks as
flags. Only availability of credentials affects authorization.
-/
namespace SoraSwap.AllocationRead

abbrev Selector := String × String
abbrev Values := List (String × String)

structure Request where
  scope : Privacy.Scope
  authority : String
  address : String
  factories : List String
  allocation : String
  exactBody : Bool

structure Entry where
  path : Selector
  /-- Exact present entry with a nonempty trimmed string, or exact absent entry. -/
  wellFormed : Bool
  value : Option String

structure Response where
  /-- Successful complete envelope, correct keys, list and integer types. -/
  complete : Bool
  address : String
  paths : List Selector
  entries : List Entry
  offset : Int
  limit : Int

namespace Projection

def allocationFields := ["AllocationSale", "AllocationBuyer", "AllocationPaymentAmount",
  "AllocationSaleAmount", "AllocationClaimed", "AllocationRefunded"]

def saleFields := ["SaleAsset", "PaymentAsset", "Closed", "Successful", "Seeded",
  "SeedDeadlineSlot", "ClaimInventory", "ClaimStartSlot", "ClaimEndSlot"]

def allocationPaths (r : Request) : List Selector :=
  allocationFields.map fun f => (f, r.allocation)

def fullPaths (r : Request) (sale : String) : List Selector :=
  allocationPaths r ++ saleFields.map fun f => (f, sale)

def authorize (name : String → Bool) (r : Request) : Bool := decide (
  r.exactBody ∧ r.scope.requestedEnv ≠ "" ∧ r.scope.check r.authority ∧
  r.address ≠ "" ∧ r.factories = [r.address] ∧ name r.allocation)

def decode : List Selector → List Entry → Option Values
  | [], [] => some []
  | p :: ps, e :: es =>
    if e.wellFormed ∧ e.path = p then
      match e.value with
      | some x => (decode ps es).map ((p.1, x) :: ·)
      | none => if p.1 = "SeedDeadlineSlot" then decode ps es else none
    else none
  | _, _ => none

def read (r : Request) (ps : List Selector) (d : Response) : Option Values :=
  if d.complete ∧ d.address = r.address ∧ d.paths = ps ∧ d.offset = 0 ∧
      d.limit = ps.length ∧ d.entries.length = ps.length then
    (decode ps d.entries).filter fun vs => vs.lookup "AllocationBuyer" == some r.authority
  else none

def discover (name : String → Bool) (r : Request) (first : Response) : Option String :=
  if authorize name r then
    ((read r ((allocationPaths r).take 2) first).bind fun vs =>
      vs.lookup "AllocationSale").filter name
  else none

def release (name : String → Bool) (r : Request) (first last : Response) : Option Values :=
  (discover name r first).bind fun sale =>
    (read r (fullPaths r sale) last).filter fun vs =>
      vs.lookup "AllocationSale" == some sale &&
      ((vs.lookup "Successful" == some "1") == (vs.lookup "SeedDeadlineSlot").isSome)

def connectionError (_url _path _exception : String) := "Torii request failed."

end Projection

open Projection
variable {r : Request} {name : String → Bool} {first last d : Response}
  {ps : List Selector} {es : List Entry} {vs : Values} {sale : String}

structure Bound (name : String → Bool) (r : Request) : Prop where
  exactBody : r.exactBody
  environment : r.scope.requestedEnv ≠ "" ∧ r.scope.requestedEnv = r.scope.signerEnv
  signer : r.scope.configured ∧ r.scope.hasPrivate ∧ r.scope.hasPublic ∧
    r.scope.account ≠ "" ∧ r.scope.network ≠ ""
  account : r.authority = r.scope.account
  deployed : r.address ≠ "" ∧ r.factories = [r.address]
  allocation : name r.allocation

theorem before_read : authorize name r ↔ Bound name r := by
  simp only [authorize, decide_eq_true_eq, Privacy.Scope.check, Bool.not_eq_true',
    Privacy.bound_signer, bne_iff_ne]
  constructor
  · rintro ⟨body, env, ⟨c, sk, pk, acc, net, same, scope⟩, address, unique, alloc⟩
    exact ⟨body, ⟨env, scope⟩, ⟨c, sk, pk, acc, net⟩, same, ⟨address, unique⟩, alloc⟩
  · rintro ⟨body, ⟨env, scope⟩, ⟨c, sk, pk, acc, net⟩, same, ⟨address, unique⟩, alloc⟩
    exact ⟨body, env, ⟨c, sk, pk, acc, net, same, scope⟩, address, unique, alloc⟩

def project (e : Entry) : Option (String × String) := e.value.map (e.path.1, ·)

/-- No extra fields, no substituted selectors and no silently skipped
    entries apart from an absent deadline. -/
theorem ordered (h : decode ps es = some vs) :
    es.map Entry.path = ps ∧ es.filterMap project = vs ∧
    ∀ e ∈ es, e.wellFormed ∧ (e.value = none → e.path.1 = "SeedDeadlineSlot") := by
  induction ps generalizing es vs with
  | nil =>
    cases es <;> simp [decode] at h
    simp [← h]
  | cons p ps ih =>
    cases es with
    | nil => simp [decode] at h
    | cons e es =>
      rw [decode] at h
      split at h
      · rename_i guard
        obtain ⟨valid, rfl⟩ := guard
        cases v : e.value with
        | some x =>
          simp only [v] at h
          obtain ⟨tail, rest, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨paths, values, checked⟩ := ih rest
          simp [paths, show project e = some (e.path.1, x) by
            simp [project, v], values, valid, v]
          exact checked
        | none =>
          simp only [v] at h
          split at h
          · rename_i deadline
            obtain ⟨paths, values, checked⟩ := ih h
            simp [paths, show project e = none by simp [project, v],
              values, valid, deadline]
            exact checked
          · contradiction
      · contradiction

structure Exact (r : Request) (ps : List Selector) (d : Response) (vs : Values) : Prop where
  complete : d.complete
  deployed : d.address = r.address
  requested : d.paths = ps
  entries : d.entries.map Entry.path = ps
  page : d.offset = 0 ∧ d.limit = ps.length ∧ d.entries.length = ps.length
  present : ∀ e ∈ d.entries, e.wellFormed ∧ (e.value = none → e.path.1 = "SeedDeadlineSlot")
  projection : d.entries.filterMap project = vs
  buyer : vs.lookup "AllocationBuyer" = some r.authority

theorem exact_read (ok : read r ps d = some vs) : Exact r ps d vs := by
  unfold Projection.read at ok
  split at ok
  · rename_i envelope
    obtain ⟨complete, address, requested, page⟩ := envelope
    obtain ⟨matched, buyer⟩ := Option.filter_eq_some_iff.mp ok
    obtain ⟨entries, values, checked⟩ := ordered matched
    exact ⟨complete, address, requested, entries, page, checked, values, eq_of_beq buyer⟩
  · contradiction

theorem discovery (ok : discover name r first = some sale) :
    Bound name r ∧ name sale ∧ ∃ data, Exact r ((allocationPaths r).take 2) first data ∧
      data.lookup "AllocationSale" = some sale := by
  unfold discover at ok
  split at ok
  · rename_i authorized
    obtain ⟨step, valid⟩ := Option.filter_eq_some_iff.mp ok
    obtain ⟨data, matched, result⟩ := Option.bind_eq_some_iff.mp step
    exact ⟨before_read.mp authorized, valid, data, exact_read matched, result⟩
  · contradiction

theorem two_reads (ok : release name r first last = some vs) :
    Bound name r ∧ ∃ sale data, name sale ∧
      Exact r ((allocationPaths r).take 2) first data ∧ Exact r (fullPaths r sale) last vs ∧
      data.lookup "AllocationSale" = some sale ∧ vs.lookup "AllocationSale" = some sale ∧
      (vs.lookup "Successful" = some "1" ↔ (vs.lookup "SeedDeadlineSlot").isSome) := by
  obtain ⟨sale, initial, final⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨bound, valid, data, seen, found⟩ := discovery initial
  obtain ⟨matched, agrees⟩ := Option.filter_eq_some_iff.mp final
  simp only [Bool.and_eq_true, beq_iff_eq] at agrees
  refine ⟨bound, sale, data, valid, seen, exact_read matched, found, agrees.1, ?_⟩
  rw [← agrees.2]
  simp

/-- List lookup and the response dictionary agree on which occurrence
    to return because no key can occur twice. -/
theorem distinct_fields (ok : release name r first last = some vs) :
    (vs.map Prod.fst).Nodup := by
  obtain ⟨_, sale, _, _, _, final, _⟩ := two_reads ok
  have subset (es : List Entry) : List.Sublist ((es.filterMap project).map Prod.fst)
      ((es.map Entry.path).map Prod.fst) := by
    induction es with
    | nil => exact .slnil
    | cons e es ih =>
      cases value : e.value with
      | none => simpa [project, value] using ih.cons e.path.1
      | some x => simpa [project, value] using ih.cons_cons e.path.1
  rw [← final.projection]
  apply (subset last.entries).nodup
  rw [final.entries]
  simp only [fullPaths, allocationPaths, List.map_append, List.map_map, Function.comp_def]
  decide

/-- Every field in the public record comes from the second read. In
    particular the first (discovery) record cannot supply a payout amount. -/
theorem only_requested (ok : release name r first last = some vs) :
    ∃ sale, vs.lookup "AllocationSale" = some sale ∧
      ∀ item ∈ vs, ∃ e ∈ last.entries, e.value = some item.2 ∧
        ((item.1 ∈ allocationFields ∧ e.path = (item.1, r.allocation)) ∨
         (item.1 ∈ saleFields ∧ e.path = (item.1, sale))) := by
  obtain ⟨_, sale, _, _, _, response, _, same, _⟩ := two_reads ok
  refine ⟨sale, same, ?_⟩
  intro item mem
  rw [← response.projection] at mem
  obtain ⟨e, belongs, eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨x, present, rfl⟩ := Option.map_eq_some_iff.mp eq
  have path := List.mem_map_of_mem (f := Entry.path) belongs
  rw [response.entries] at path
  refine ⟨e, belongs, present, ?_⟩
  rcases List.mem_append.mp path with alloc | payout
  · obtain ⟨f, inside, found⟩ := List.mem_map.mp alloc
    left
    simp [← found, inside]
  · obtain ⟨f, inside, found⟩ := List.mem_map.mp payout
    right
    simp [← found, inside]

theorem no_foreign_release
    (other : (first.entries.filterMap project).lookup "AllocationBuyer" ≠ some r.scope.account ∨
      (last.entries.filterMap project).lookup "AllocationBuyer" ≠ some r.scope.account) :
    release name r first last = none := by
  cases h : release name r first last with
  | none => rfl
  | some data =>
    obtain ⟨bound, _, _, _, initial, final, _⟩ := two_reads h
    rcases other with before | after
    · exact False.elim (before (by rw [initial.projection, initial.buyer, bound.account]))
    · exact False.elim (after (by rw [final.projection, final.buyer, bound.account]))

/-- Browser-facing proxy connection errors fix the whole text independently
    of URL, selector path and exception text, including their lengths. -/
theorem connection_private (url path error url' path' error' : String) :
    connectionError url path error = connectionError url' path' error' := rfl

end SoraSwap.AllocationRead
