/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeOperatorRuntime

/-!
The symbolic interpreter permits both answers to a precision check.
A concrete amount at scale 28 cannot fail the implicit scale check.
Every other branch has a host frame with valid pre-call funds. This is
a statement about a single invocation, with no assumption that a given
service can be reached by registering and funding it from an empty book.
-/
namespace SoraSwap.CodeOperatorPaths
open CodeOperatorMachine (Path)
open CodeOperatorSelect (Frame select tick)
open CodeOperatorSpec (spec paths exhaustive)
open CodeOperatorRuntime (inspect actual)
open OperatorExecution (Terms Service Limit Valid)
open OperatorExecution.Projection (delaySlots)

theorem implicitExact {n : Nat} (f : Frame n) : select f ≠ .request (.bad false) := by
  cases method : f.method <;> simp [select,method]
  cases present : f.row <;> cases precision : f.digits <;>
    simp [CodeOperatorSelect.request,present,precision,tick] <;>
    repeat' first | split | contradiction | simp

def sample (p : Path) : Frame 4 :=
  let actor : Fin 4 := if p.wrong then 3 else 0
  let terms : Terms 4 :=
    ⟨0,10,if p.self then 0 else 1,20,if p.self then 0 else 2,
     if p = .register .zero then 0 else 300⟩
  let bonded := if p ∈ [.bond .small,.heartbeat .small] then 0 else 500
  let pending := if p.previous ∧ p ≠ .withdraw (.zero true) then 200 else 0
  let fees := if p = .claim .zero then 0 else 50
  let healthy := decide (p ∉ [.bond .sick,.claim .jailed])
  let funds : Staking.Operator.State :=
    ⟨bonded,pending,if p.previous then 20 else 0,fees,bonded + pending,fees,
     healthy,decide (bonded < terms.minimum ∨ !healthy)⟩
  let row : Option (Service 4) := if p.bound then some ⟨terms,funds,10⟩ else none
  let q := match p with
    | .accrue .zero | .bond .zero | .request .zero => 0
    | .request .short => 501
    | .request (.bad _) => 101
    | _ => if p.jail then 300 else 200
  let slot : Int := match p with
    | .delay .low => 0
    | .delay .high => 1000001
    | .heartbeat .stale => 10
    | .heartbeat .future => 21
    | _ => 20
  let health : Int := match p with
    | .heartbeat .low => -1
    | .heartbeat .high => 10000 * 10^28 + 1
    | .heartbeat .jailed => 5000 * 10^28 - 1
    | _ => 5000 * 10^28
  ⟨p.action,actor,if p = .withdraw .early then 19 else 20,terms,q,slot,health,
    if p.configured then some 40 else none,row,decide (p ≠ .request .missing),
    if p.mode then some 26 else none⟩

def sane {n : Nat} (f : Frame n) :=
  decide (1 ≤ delaySlots f.delay ∧ delaySlots f.delay ≤ 1000000) &&
    f.row.all fun r =>
      let u := r.funds
      decide (0 < r.terms.minimum ∧ 0 < tick f.digits ∧
        u.bondCash = u.bonded + u.pending ∧ tick f.digits ∣ u.pending ∧ u.feeCash = u.fees ∧
        (u.jailed = false ↔ r.terms.minimum ≤ u.bonded ∧ u.healthy))

theorem records {n : Nat} {f : Frame n} (ok : sane f = true) :
    Limit f.delay ∧ ∀ r, f.row = some r → Valid (fun _ => tick f.digits) r := by
  obtain ⟨slots,rows⟩ := Bool.and_eq_true_iff.mp ok
  unfold Limit
  refine ⟨of_decide_eq_true slots,?_⟩
  intro r found
  rw [found,Option.all_some] at rows
  obtain ⟨positive,precision,correct⟩ := of_decide_eq_true rows
  exact ⟨positive,precision,correct⟩

def concrete := paths.filter (fun p => p != .request (.bad false))

set_option maxRecDepth 32768 in
theorem checked :
    concrete.length = 68 ∧ concrete.Nodup ∧
      (concrete.all fun p => select (sample p) == p && sane (sample p)) = true := by
  decide +kernel

theorem witness {p : Path} (possible : p ≠ .request (.bad false)) :
    select (sample p) = p ∧ sane (sample p) = true := by
  have mem : p ∈ concrete := List.mem_filter.mpr ⟨exhaustive p,by simp [possible]⟩
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked.2.2 p mem)
  exact ⟨eq_of_beq pair.1,pair.2⟩

theorem possible (p : Path) : (∃ n, ∃ f : Frame n, select f = p) ↔ p ≠ .request (.bad false) := by
  constructor
  · rintro ⟨_,f,rfl⟩
    exact implicitExact f
  · exact fun h => ⟨4,sample p,(witness h).1⟩

theorem traces {x : CodePolicy.Loaded} (ok : CodeOperatorImage.Checked x) {p : Path}
    (feasible : p ≠ .request (.bad false)) :
    let f := sample p
    inspect x.file f = some (spec p) ∧ Limit f.delay ∧
      ∀ r, f.row = some r → Valid (fun _ => tick f.digits) r := by
  obtain ⟨path,safe⟩ := witness feasible
  exact ⟨by rw [actual ok,path],records safe⟩

end SoraSwap.CodeOperatorPaths
