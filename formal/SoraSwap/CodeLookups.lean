/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRanks
import SoraSwap.CodeWalk
import SoraSwap.CodeData

/-!
A private result used by the bridge and the redemption market must first
be produced by a call with the indicated input table. Resolve that word
using the output of a separate checked activation of the same helper.
The outcomes of the two activations are modeled independently.
-/
namespace SoraSwap.CodeLookups
open CodeFacts
open CodeImage (File text)
open CodeValues (Run Presence step)
open CodeFlow (instruction)
open CodeRecipes (Job goals jobs returned scenarios profile indexed one)
open CodePolicy (Loaded)

private def carries (target : Nat) : Word → Prop
  | .result t n i a => t = target ∧ n = 1 ∧ i = 0 ∧ a = .pair (.param 0) (.num 0)
  | .encode _ k | .path _ k | .raw k _ | .unpack _ k | .value _ k => carries target k
  | _ => False

private def contains (t : Nat) (s : Bank) := ∃ k w, s k = some w ∧ carries t w

variable {t i q entry : Nat} {s u : Bank} {w a : Word} {f : File} {m : Presence}

private theorem bindSome {α β : Type} {x : Query α} {g : α → Query β} {v : β} :
    (x >>= g).run s = some v ↔ ∃ z, x.run s = some z ∧ (g z).run s = some v :=
  Option.bind_eq_some_iff

private theorem fromReg (h : (reg i).run s = some w) (use : carries t w) : contains t s := by
  by_cases eq : i = 0
  · simp [reg,eq,pure,Pure.pure,constant] at h
    subst w
    contradiction
  · exact ⟨.reg i,w,by simpa [reg,eq,CodeFacts.read] using h,use⟩

private theorem fromLoad (h : (load a i).run s = some w) (use : carries t w) :
    carries t a ∨ contains t s := by
  unfold load at h
  split at h
  · split at h
    · change some _ = _ at h
      cases h
      contradiction
    · contradiction
  · split at h
    · change some _ = _ at h
      cases h
      exact Or.inl use
    · contradiction
  · obtain ⟨k,_,hit⟩ := bindSome.mp h
    exact Or.inr ⟨k,w,hit,use⟩

private theorem fromHost (op : Nat) (k : Loc) (b : Option Bool)
    (h : (host i op b k).run s = some w) (use : carries t w) : contains t s := by
  unfold host at h
  split at h
  · split at h
    · exact ⟨_,_,h,use⟩
    split at h
    · contradiction
    split at h
    · cases h; contradiction
    split at h
    · split at h
      · cases h; contradiction
      obtain ⟨x,hx,h⟩ := bindSome.mp h
      cases h
      exact fromReg hx use
    split at h
    · obtain ⟨_,_,h⟩ := bindSome.mp h
      split at h <;> try contradiction
      obtain ⟨_,hx,h⟩ := bindSome.mp h
      cases h
      exact fromReg hx use
    split at h
    · obtain ⟨_,_,h⟩ := bindSome.mp h
      split at h <;> try contradiction
      obtain ⟨_,hp,h⟩ := bindSome.mp h
      obtain ⟨_,_,h⟩ := bindSome.mp h
      split at h <;> try contradiction
      obtain ⟨_,hx,h⟩ := bindSome.mp h
      cases h
      exact (fromLoad hx use).elim (fromReg hp) id
    split at h
    · obtain ⟨_,_,h⟩ := bindSome.mp h
      split at h <;> try contradiction
      obtain ⟨_,hx,h⟩ := bindSome.mp h
      cases h
      exact fromReg hx use
    split at h <;> try contradiction
    obtain ⟨_,_,h⟩ := bindSome.mp h
    split at h <;> try contradiction
    cases h
    contradiction
  · split at h
    · contradiction
    exact ⟨_,_,h,use⟩
  · exact ⟨_,_,h,use⟩

private theorem fromAdd (h : (add a i).run s = some w) (use : carries t w) : carries t a := by
  unfold add at h
  split at h
  · cases h; exact use
  split at h
  · cases h; contradiction
  · split at h
    · cases h; contradiction
    · contradiction
  · contradiction

private theorem fromCompute (h : (CodeValues.compute f i).run s = some w)
    (use : carries t w) : contains t s := by
  simp only [CodeValues.compute] at h
  split at h
  · cases h; contradiction
  split at h
  · split at h
    · contradiction
    · cases h; contradiction
  obtain ⟨_,hx,h⟩ := bindSome.mp h
  split at h
  · exact (fromLoad h use).elim (fromReg hx) id
  split at h
  · exact fromReg hx (fromAdd h use)
  split at h
  · obtain ⟨_,_,h⟩ := bindSome.mp h
    split at h <;> try contradiction
    exact fromReg hx (fromAdd h use)
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := bindSome.mp h
  obtain ⟨_,_,h⟩ := bindSome.mp h
  cases h
  simp [choose] at use
  split at use <;> contradiction

/-- The input and output pointers are frame-relative. Both tables contain
    one word. The input word is the caller's parameter zero. -/
def Passed (f : File) (t i : Nat) (s : Bank) :=
  instruction (text f) i = .call t ∧
    ∃ first, s (.reg 12) = some (.frame first) ∧ s (.reg 13) = some (.num 1) ∧
      first % 8 = 0 ∧ args.run s = some (.pair (.param 0) (.num 0))

private theorem fromCall (k : Loc) (dst : Nat) (inst : instruction (text f) i = .call dst)
    (h : (call dst k).run s = some w) (use : carries t w) :
    contains t s ∨ Passed f t i s := by
  unfold call at h
  split at h
  · split at h <;> try contradiction
    exact Or.inl ⟨_,_,h,use⟩
  · obtain ⟨_,hx,h⟩ := bindSome.mp h
    split at h <;> try contradiction
    obtain ⟨_,hy,h⟩ := bindSome.mp h
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i aligned
    split at h
    · exact Or.inl ⟨_,_,h,use⟩
    obtain ⟨_,ha,h⟩ := bindSome.mp h
    cases h
    obtain ⟨rfl,rfl,_,rfl⟩ := use
    simp at aligned
    exact Or.inr ⟨inst,_,hx,hy,aligned.1,ha⟩
  · exact Or.inl ⟨_,_,h,use⟩

private theorem source (hit : contains t (step f m i s)) :
    contains t s ∨ Passed f t i s := by
  obtain ⟨k,w,h,use⟩ := hit
  simp only [step,CodeValues.effect] at h
  split at h
  · rename_i dst inst
    exact fromCall _ _ inst h use
  · exact Or.inl (fromHost _ _ _ h use)
  · left
    split at h
    · unfold CodeValues.store at h
      split at h
      · exact ⟨_,_,h,use⟩
      obtain ⟨_,_,h⟩ := bindSome.mp h
      obtain ⟨_,_,h⟩ := bindSome.mp h
      split at h <;> try contradiction
      split at h
      · exact fromReg h use
      · exact ⟨_,_,h,use⟩
    split at h
    · exact fromCompute h use
    · exact ⟨_,_,h,use⟩
  · exact Or.inl ⟨_,_,h,use⟩

theorem Passed.input (p : Passed f t i s) :
    ∃ off, s (.reg 10) = some (.frame off) ∧ s (.reg 11) = some (.num 1) ∧
      s (.stack off) = some (.param 0) := by
  obtain ⟨_,_,_,_,_,h⟩ := p
  unfold args at h
  obtain ⟨_,hx,h⟩ := bindSome.mp h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  · cases h
  obtain ⟨_,hy,h⟩ := bindSome.mp h
  split at h <;> try contradiction
  rename_i n _ _ _ _ off
  cases n with
  | zero => contradiction
  | succ n =>
    rw [arguments] at h
    obtain ⟨_,hp,h⟩ := bindSome.mp h
    obtain ⟨_,hr,h⟩ := bindSome.mp h
    cases h
    cases n with
    | zero => exact ⟨off,hy,hx,hp⟩
    | succ n =>
      rw [arguments] at hr
      obtain ⟨_,_,hr⟩ := bindSome.mp hr
      obtain ⟨_,_,hr⟩ := bindSome.mp hr
      cases hr

/-- A nonempty sequence of transitions in the caller, from the earlier
    private call to the selected operand. -/
inductive Later (f : File) (m : Presence) (pc : Nat) (before : Bank) : Nat → Bank → Prop
  | first {j : Nat} {after : Bank} : j ∈ CodeValues.next f pc before →
      Extends (step f m pc before) after → Later f m pc before j after
  | more {i j : Nat} {a b : Bank} : Later f m pc before i a →
      j ∈ CodeValues.next f i a → Extends (step f m i a) b → Later f m pc before j b

def Earlier (f : File) (m : Presence) (entry target i : Nat) (s : Bank) :=
  ∃ pc before, Run f m entry pc before ∧ Passed f target pc before ∧ Later f m pc before i s

/-- Forget arbitrary extensions while following exactly the same edges.
    The certificate still requires the selected word in this smaller bank.
    Any call found here supplies the same input in the original execution. -/
private theorem restrictRun (run : Run f m entry i s) (target : Nat) :
    ∃ u, Run f m entry i u ∧ Extends u s ∧ (contains target u → Earlier f m entry target i s) := by
  induction run with
  | start h =>
    refine ⟨CodeValues.initial,.start (fun _ _ known => known),h,?_⟩
    rintro ⟨k,w,eq,use⟩
    unfold CodeValues.initial at eq
    split at eq <;> cases eq <;> contradiction
  | @more i q a b before edge keep ih =>
    obtain ⟨u,path,sub,issued⟩ := ih
    have next := CodeValues.narrow sub edge
    refine ⟨_,.more path next (fun _ _ known => known),(CodeValues.advance sub).trans keep,?_⟩
    intro hit
    rcases source hit with old | new
    · obtain ⟨pc,z,reach,callAt,tail⟩ := issued old
      exact ⟨pc,z,reach,callAt,.more tail edge keep⟩
    · obtain ⟨inst,first,address,size,aligned,input⟩ := new
      exact ⟨i,a,before,⟨inst,first,sub _ _ address,sub _ _ size,aligned,
        args.stable sub _ input⟩,.first edge keep⟩

/-- Instantiate a parameter in an operand, including inside a private input table. -/
def supply (x : Word) : Word → Word
  | .param 0 => x
  | .encode k a => .encode k (supply x a)
  | .path n a => .path n (supply x a)
  | .value k a => .value k (supply x a)
  | .raw a b => .raw (supply x a) b
  | .unpack k a => .unpack k (supply x a)
  | .pair a b => .pair (supply x a) (supply x b)
  | .result d n j a => .result d n j (supply x a)
  | w => w

/-- Only substitute a single returned word from the correct target and
    arity. The market uses the result as a key in another lookup. -/
def splice (target : Nat) (value : Word) : Word → Option Word
  | .result dst 1 0 (.pair arg (.num 0)) =>
    if dst = target then some (supply arg value) else none
  | .value k (.path n (.encode schema a)) => (splice target value a).map (indexed k schema n)
  | _ => none

structure Site where
  owner : String
  caller : Job
  helper : Job
  parameter : AssetABI.Param
  selection : Nat
  label : String
  place : CodeCatalog.Place
  readPC : Nat
  exit : Nat
  fields : List CodeData.Field
  outer : Word → Word
  lookup : Bool → Word → Word

def localAsset (caller : Job) (pc r : Nat) : Site :=
  ⟨CodeRecipes.bridge,caller,jobs[2],CodeRecipes.route,pc,"local_asset",.reg r,4109,4147,
    [⟨57,"RouteLocalAsset",some 3,31,.asset⟩,⟨45,"ListingFeeAsset",none,31,.asset⟩],
    id, fun b arg => if b then indexed 31 3 57 arg else .value 31 (.lit 45)⟩

def inbound := localAsset jobs[0] 2001 6
def outbound := localAsset jobs[1] 2681 4
def settle : Site :=
  ⟨CodeRecipes.market,jobs[8],jobs[9],CodeRecipes.redemption,2606,"nav_asset",.stack 56,734,766,
    [⟨30,"RedemptionMarket",some 1,1,.name⟩,⟨25,"MarketNavAsset",some 1,15,.asset⟩],
    indexed 15 1 25, fun b arg => if b then indexed 1 1 30 arg else arg⟩

def sites := [inbound,outbound,settle]
def Site.result (u : Site) := u.outer (one u.helper.root 1 0)
def Site.outcome (u : Site) (b : Bool) := profile u.helper (fun _ => b)
def Site.resolve (u : Site) (caller child : Bank) (actual : Word) : Option Word := do
  let term ← (CodeTrack.inspect u.place).run caller
  let value ← child (.out 0)
  splice u.helper.root value (supply actual term)

private structure Exact (u : Site) : Prop where
  listed : u.caller ∈ jobs ∧ u.helper ∈ jobs
  owner : u.caller.owner = u.owner ∧ u.helper.owner = u.owner
  parameter : u.caller.params.head? = some u.parameter ∧ u.helper.params = [u.parameter]
  fields : u.fields ⊆ CodeData.fields u.owner
  goal : ∀ marks, ∃ g ∈ goals u.caller marks, g.start = u.selection ∧
    (u.label,u.place,u.result) ∈ g.terms
  reads : ∀ b, u.outcome b = [(u.readPC,b)] ∧ u.outcome b ∈ scenarios u.helper ∧
    returned u.helper (u.outcome b) = some (u.exit,u.lookup b (.param 0))
  direct : ∀ s, (CodeTrack.inspect u.place).run s = some u.result → contains u.helper.root s
  output : ∀ b actual, splice u.helper.root (u.lookup b (.param 0)) (supply actual u.result) =
    some (u.outer (u.lookup b actual))

private theorem exactSite {u : Site} (mem : u ∈ sites) : Exact u := by
  simp only [sites,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  all_goals
    refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_,?_,?_,?_,?_⟩
    · intro a member
      simp [inbound,outbound,settle,localAsset] at member
      rcases member with rfl | rfl <;> decide +kernel
    · intro marks
      exact ⟨_,List.mem_cons_self,rfl,List.mem_cons_of_mem _ List.mem_cons_self⟩
    · intro b
      cases b <;> decide +kernel
    · intro s hit
      first
        | exact ⟨.reg 6,_,hit,rfl,rfl,rfl,rfl⟩
        | exact ⟨.reg 4,_,hit,rfl,rfl,rfl,rfl⟩
        | exact ⟨.stack 56,_,hit,rfl,rfl,rfl,rfl⟩
    · intro b actual
      cases b <;> rfl


def Selecting (x : Loaded) (u : Site) (found : Nat → Bool) (s : Bank) :=
  Run x.file (profile u.caller found) u.caller.entry u.selection s

def Returning (x : Loaded) (u : Site) (b : Bool) (pc : Nat) (s : Bank) :=
  Run x.file (u.outcome b) u.helper.entry pc s ∧ instruction (text x.file) pc = .ret

def Available (u : Site) (found : Nat → Bool) := ∀ i ∈ u.caller.required, found i = true

structure Checked (x : Loaded) (u : Site) : Prop where
  headers : CodeTrack.header x u.caller = true ∧ CodeTrack.header x u.helper = true
  parameter : u.caller.params.head? = some u.parameter ∧ u.helper.params = [u.parameter]
  typed : ∀ a ∈ u.fields, CodeData.valid x.file a
  mode : ∀ b, u.outcome b = [(u.readPC,b)]
  selected : ∀ found s, Selecting x u found s →
    Available u found ∧ (CodeTrack.inspect u.place).run s = some u.result ∧
    Earlier x.file (profile u.caller found) u.caller.entry u.helper.root u.selection s
  result : ∀ b pc child, Returning x u b pc child →
    pc = u.exit ∧ child (.out 0) = some (u.lookup b (.param 0))
  expand : ∀ found b pc s child, Selecting x u found s → Returning x u b pc child →
    ∀ actual, u.resolve s child actual = some (u.outer (u.lookup b actual))
  reachable : ∀ found b, Available u found ↔
    ∃ s child, Selecting x u found s ∧ Returning x u b u.exit child

variable {x : Loaded} {site : Site} {files : List Loaded}

private theorem scenario {found : Nat → Bool} (ok : Available site found) :
    profile site.caller found ∈ scenarios site.caller := by
  have none : site.caller.required.find? (fun pc => !found pc) = none := by
    apply List.find?_eq_none.mpr
    intro pc mem
    simp [ok pc mem]
  simp only [profile,none,scenarios]
  exact List.mem_map.mpr ⟨_,CodeRecipes.covered _ _,rfl⟩

def All (files : List Loaded) :=
  ∀ u ∈ sites, ∀ x ∈ files, x.file.owner = u.owner → Checked x u

theorem verified (tracked : CodeTrack.All files) (paths : CodeWalk.All files)
    (ranks : CodeRanks.All files) (typed : CodeData.All files) : All files := by
  intro u listed x mem owner
  have spec := exactSite listed
  have parent := spec.owner.1.trans owner.symm
  have helper := spec.owner.2.trans owner.symm
  have caller := CodeTrack.instanceOf tracked mem spec.listed.1 parent
  have callee := CodeTrack.instanceOf tracked mem spec.listed.2 helper
  have walks := CodeWalk.atImage paths mem
  obtain ⟨p,rank⟩ := CodeRanks.instanceOf ranks mem spec.listed.2 helper
  have chosen (found : Nat → Bool) (s : Bank) (run : Selecting x u found s) :
      Available u found ∧ (CodeTrack.inspect u.place).run s = some u.result ∧
        Earlier x.file (profile u.caller found) u.caller.entry u.helper.root u.selection s := by
    obtain ⟨g,used,pc,term⟩ := spec.goal (profile u.caller found)
    have rule := (caller found).2.words g used
    rw [pc] at rule
    obtain ⟨ok,values⟩ := rule s run
    obtain ⟨z,before,_,origin⟩ := restrictRun run u.helper.root
    exact ⟨CodeTrack.required ok,values _ term,origin (spec.direct z ((rule z before).2 _ term))⟩
  have result (b : Bool) (pc : Nat) (child : Bank) (atEnd : Returning x u b pc child) :
      pc = u.exit ∧ child (.out 0) = some (u.lookup b (.param 0)) := by
    obtain ⟨_,_,output⟩ := spec.reads b
    have fixed := rank.expected _ (CodeRecipes.classified _ (fun _ => b)) _ _ output
    have eq := ((rank.run atEnd.1).2.1 atEnd.2).trans fixed.symm
    subst pc
    exact ⟨rfl,((callee (fun _ => b)).2.result _ _ output).2 child atEnd.1⟩
  refine ⟨⟨(caller (fun _ => true)).1,(callee (fun _ => true)).1⟩,
    spec.parameter,?_,fun b => (spec.reads b).1,chosen,result,?_,?_⟩
  · intro a field
    exact typed.typed x mem a (owner.symm ▸ spec.fields field)
  · intro found b pc s child start finish actual
    unfold Site.resolve
    rw [(chosen found s start).2.1,(result b pc child finish).2]
    exact spec.output b actual
  · intro found b
    constructor
    · intro ok
      obtain ⟨g,used,pc,_⟩ := spec.goal (profile u.caller found)
      obtain ⟨s,start⟩ := walks u.caller
        (List.mem_filter.mpr ⟨spec.listed.1,beq_iff_eq.mpr parent⟩) _ (scenario ok)
        u.selection (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨g,used,pc⟩)))
      obtain ⟨_,mode,output⟩ := spec.reads b
      obtain ⟨child,finish⟩ := walks u.helper
        (List.mem_filter.mpr ⟨spec.listed.2,beq_iff_eq.mpr helper⟩) _ mode
        u.exit (by simp [CodeWalk.stops,output])
      have ret := ((callee (fun _ => b)).2.result _ _ output).1
      exact ⟨s,child,start,finish,by rw [instruction,ret]; rfl⟩
    · rintro ⟨s,_,start,_⟩
      exact (chosen found s start).1

end SoraSwap.CodeLookups

