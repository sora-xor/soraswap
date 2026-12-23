/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10N3xBatch

/-!
Construct an observer for the symbolic C10 selection and publication
windows. Resolve expressions independently of the expected packet.
Publication preserves the expression itself. The witness at each site
is a local activation, with no claim that all sites execute together or
that hardware pointers implement this symbolic interpretation.
-/
namespace SoraSwap.CodeC10N3xObserver
open CodeC10N3xBatch (Site card present expected Ready Visit Reached meaning)
open CodeC10Policy (Loaded)
open CodeC10Image (File)
open CodeC10Header (part chars)
open CodeC10Literals (body)
open CodeC10Activation (Activation)
open CodeC10Origin (Scalar start)
open CodeC10Recipes (entry)
open CodeC10Values (Run)
open CodeC10Visible (Reads observe)
open CodeRecipes (Job Goal profile)
open CodeResolved (Dependency)
open CodeFacts (Bank)
open CodeSelection (Expr symbolic eval)
open CodeOrigin (term)
open CodeCatalog (Place Card)
open CodePublicFrame (Names)
open N3xExecution.Projection

/-- Read the actual state key from its literal, then require the
corresponding scalar descriptor and look up its declared ABI kind. -/
def scalar (f : File) (j : Job) (k schema : Nat) : Option Dependency := do
  let len := part f.raw (body f k) 1
  let raw := part f.raw (body f k + 1) len
  let name ← (chars len raw).map String.ofList
  guard (Scalar f name k schema)
  let ty ← AssetBindings.scalars.lookup (j.owner,name)
  return .scalar name ty

def memory (j : Job) (s : Bank) (loc : Place) :=
  ((CodeC10Track.inspect loc).run s).bind (CodeC10Resolved.decode j)

def dependency (f : File) (j : Job) (s : Bank) : Expr → Option Dependency
  | .authority => some .authority
  | .subject => some .subject
  | .zero => some .scope
  | .reg r => memory j s (.reg r)
  | .load .frame n => memory j s (.stack n)
  | .load (.reg r) n => memory j s (.load r n)
  | .load (.load .frame i) n => memory j s (.dereference i n)
  | .load (.unpack (.literal schema) (.read (.literal k))) 8 => scalar f j k schema
  | _ => none

variable {x : Loaded} {j : Job} {s : Bank} {g : Goal} {i : Site}

theorem resolved (key : String) (k schema : Nat) (ty : AssetABI.Kind)
    (valid : Scalar x.file key k schema)
    (found : AssetBindings.scalars.lookup (j.owner,key) = some ty) :
    scalar x.file j k schema = some (.scalar key ty) := by
  have name := valid.1.2.2.2.2
  simp only [scalar,name,Option.bind_eq_bind,Option.bind_some,guard,ite_eq_left valid,
    Option.pure_def,found]

theorem reads (x : Loaded) (j : Job) (s : Bank) :
    Reads x j s symbolic (dependency x.file j s) some := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro key k schema ty valid found
    exact resolved key k schema ty valid found
  · intro loc w d known typed
    have hit : memory j s loc = some d := Option.bind_eq_some_iff.mpr ⟨w,known,typed⟩
    cases loc <;> first | exact hit | contradiction

/-- The N3x transfer, mint and burn sequences publish each expression
unchanged. They use neither of the registration-only constructors. -/
def publisher : CodePublish.Primitives Expr :=
  ⟨fun _ => .zero,.literal,fun _ value => value⟩

theorem preserves {α : Type} (c : Card) (view : Expr → α) :
    CodeDelivery.Preserves c symbolic publisher view :=
  fun _ _ _ => rfl

/-- Both observations recover every dependency. In particular an unknown
memory cell or scalar cannot serve as a selected packet argument. -/
theorem recovered (activation : Activation x (card i) j present g)
    (path : Run x.file (profile j present) (entry j) (start (card i)) s) :
    observe x.file (card i) symbolic publisher (dependency x.file j s) =
      some ((expected i).map some,(expected i).map some) := by
  obtain ⟨_,ds,found,packet⟩ := CodeC10Activation.exactPacket activation path
    (reads x j s) (preserves _ _)
  have eq := Option.some.inj (found.symm.trans (CodeC10N3xBatch.binding activation).2.2)
  rw [eq] at packet
  exact packet

def view (f : File) (j : Job) (s : Bank) (render : Dependency → String) (e : Expr) :=
  ((dependency f j s e).map render).getD ""

theorem interpreted (x : Loaded) (j : Job) (s : Bank) (render : Dependency → String) :
    Reads x j s symbolic (view x.file j s render) render := by
  refine ⟨rfl,rfl,rfl,?_,?_⟩
  · intro key k schema ty valid found
    rw [view,(reads x j s).state key k schema ty valid found]
    rfl
  · intro loc w d known typed
    rw [view,(reads x j s).memory loc w d known typed]
    rfl

variable {n : Nat}

def visit (x : Loaded) (names : Names n) (c : Config n) (ctx : Context n)
    (book : Book) (input : Input n) (scope : String) (fallback : Dependency → String)
    (j : Job) (g : Goal) (s : Bank) : Visit Expr :=
  ⟨j,g,s,symbolic,publisher,view x.file j s (meaning names c ctx book input scope fallback),
    fallback⟩

theorem atSite (activation : Activation x (card i) j present g)
    (path : Run x.file (profile j present) (entry j) (start (card i)) s)
    (names : Names n) (c : Config n) (ctx : Context n) (book : Book)
    (input : Input n) (scope : String) (fallback : Dependency → String) :
    Reached x names c ctx book input scope i
      (visit x names c ctx book input scope fallback j g s) :=
  ⟨activation,path,interpreted x j s _,preserves _ _⟩

/-- The image and activation proofs alone suffice for symbolic visits.
The supplied interpretation of account, asset and quantity dependencies
is shared by all sites. -/
theorem reached (ok : Ready x) (names : Names n) (c : Config n) (ctx : Context n)
    (book : Book) (input : Input n) (scope : String) :
    ∃ values : Site → Visit Expr, ∀ i, Reached x names c ctx book input scope i (values i) := by
  apply Classical.axiomOfChoice
  intro site
  obtain ⟨caller,goal,activation,⟨bank,path⟩,_⟩ := ok.all site
  exact ⟨_,atSite activation path names c ctx book input scope (fun _ => "")⟩

end SoraSwap.CodeC10N3xObserver
