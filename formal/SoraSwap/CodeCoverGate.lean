/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeCoverCommit

/-! Match each typed asset operation to the exact public name, entry
mask and role. The host's permission check precedes ledger admission. -/
namespace SoraSwap.CodeCoverGate
open CoverExecution (State Call)
open CoverPosted (Manager Route)
open CodeCoverInputs (Definition Accurate)
open CodeCoverRuntime (Receipt)
open CodeCoverBlocks (Action)
open CodePolicy (Loaded)
open AssetAccess (Entry Role)
open CoverScan (Dense Indexed Table)

variable {n : Nat} {files : List Loaded} {entries : List Entry} {image : Loaded}
  {g : Definition} {c : Manager n} {s : State n} {b : Table} {i : Call n} {r : Route}
  {actor : Fin n} {auth : Ledger.Admit n} {now : Nat}

def action : Route → Action
  | .fund => .fund
  | .withdraw => .withdraw
  | .buy => .register
  | .claim => .route
  | .push => .push

def route : Call n → Option Route
  | .fund _ => some .fund
  | .withdraw .. => some .withdraw
  | .buy _ => some .buy
  | .claim _ false => some .claim
  | .claim _ true => some .push
  | _ => none

def selected (entries : List Entry) (r : Route) :=
  (entries.filter fun e => e.name == r.name).map fun e => (e.mutable,e.role)

theorem registry (h : CodeCoverImage.Bundle files entries) (r : Route) :
    selected entries r = [(true,Role.assetOps)] := by
  have hr := h.roles (action r)
  cases r <;> exact hr

theorem named (r : Route) :
    CodeCoverBlocks.owner ++ "." ++ (action r).name = r.name ∧ (action r).mask = 1 := by
  cases r <;> exact ⟨rfl,rfl⟩

theorem rooted (h : CodeCoverImage.Checked image) (r : Route) :
    CodeImage.Complete image.file ⟨(action r).name,4*(action r).entry,1⟩ := by
  rw [← (named r).2]
  exact h.declared _

theorem fromFields {ρ : AssetInstruction.Resolution n} {t : AssetIntent.Ticket}
    (fields : CoverPosted.Fields ρ t r i) : route i = some r := by
  cases i <;> cases r <;> try first | rfl | contradiction
  all_goals rename_i push; cases push <;> first | rfl | contradiction

abbrev Permit (n : Nat) := Fin n → Route → Role → Bool

def authorize (entries : List Entry) (permit : Permit n) (actor : Fin n) (r : Route) :=
  match selected entries r with
  | [(true,role)] => permit actor r role
  | _ => false

def invoke (file : CodeImage.File) (entries : List Entry) (permit : Permit n)
    (g : Definition) (c : Manager n) (auth : Ledger.Admit n) (s : State n)
    (b : Table) (actor : Fin n) (now : Nat) (r : Route) (i : Call n) : Option (Receipt n) := do
  guard (route i = some r ∧ authorize entries permit actor r = true)
  CodeCoverRuntime.run file g c.config c.controls auth s b actor now i

theorem gated (bundle : CodeCoverImage.Bundle files entries) (h : CodeCoverImage.Checked image)
    (acc : Accurate g c.config) (dense : Dense b) (indexed : Indexed b s)
    (permit : Permit n) (auth : Ledger.Admit n) (actor : Fin n) (now : Nat)
    (r : Route) (i : Call n) :
    invoke image.file entries permit g c auth s b actor now r i =
      if route i = some r ∧ permit actor r .assetOps = true then
        CodeCoverCommit.expected c.config c.controls auth s b actor now i
      else none := by
  simp only [invoke,authorize,registry bundle r,guard,CodeCoverCommit.exactCall h acc dense indexed]
  split <;> rfl

theorem accepted (bundle : CodeCoverImage.Bundle files entries) (h : CodeCoverImage.Checked image)
    (acc : Accurate g c.config) (dense : Dense b) (indexed : Indexed b s)
    {permit : Permit n} {v : Receipt n} :
    invoke image.file entries permit g c auth s b actor now r i = some v ↔
      route i = some r ∧ permit actor r .assetOps = true ∧
      CoverPosted.transfer c.config s actor i = some v.payment ∧
      CoverExecution.Projection.execute c.config c.controls auth s actor now i = some v.after ∧
      v.table = CodeCoverLive.update b s i ∧ v.value = CodeCoverCommit.returned s v.payment i := by
  rw [gated bundle h acc dense indexed]
  split
  · rename_i valid
    rw [← CodeCoverCommit.exactCall h acc dense indexed,CodeCoverCommit.accepts h acc dense indexed]
    constructor
    · rintro ⟨op,t,sent,executed,rfl⟩
      exact ⟨valid.1,valid.2,sent,executed,rfl,rfl⟩
    · rintro ⟨_,_,sent,executed,table,result⟩
      exact ⟨_,_,sent,executed,by cases v; simp_all [CodeCoverCommit.record]⟩
  · grind

end SoraSwap.CodeCoverGate
