/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SiteTick

/-!
Enumerate distinct predicted payment batches for one request with no
branch witness. Preserve the network, directory, resolver and pricing
inputs. For a TWAMM tick there is at most one price, so use the indexed
site machine to test existence without enumerating all loop histories.
-/
namespace SoraSwap.SiteCandidates
open AssetAccess (Entry)
open AssetBinding (Function)
open AssetInstruction (Resolution)
open AssetIntent (Ticket)
open AssetAlignment (align)
open AssetPath (Site Rule Runs)
open CanonicalRequest (Bytes Request)
open SourceBatch (Inputs Tick predict quote tickPlan)
open Ledger (Op)

structure Context (n : Nat) where
  network : Bytes
  users : MultiSigner.Directory
  resolve : Resolution n
  entries : List Entry
  table : List Rule
  functions : List Function
  pool : Ticket → SwapIntent.Venue n
  hub : Ticket → N3xIntent.Snapshot n
  tick : Ticket → Option (Tick n)

variable {n : Nat} {e : Context n} {env : Inputs n} {k : Nat} {q : Request}
  {r : Rule} {t : Ticket} {ops : List (Op n)} {w : List Site}

def forget (env : Inputs n) : Context n :=
  ⟨env.network,env.users,env.resolve,env.model.entries,env.model.table,
    env.model.functions,env.model.pool,env.model.hub,env.tick⟩

def Context.atWord (e : Context n) (w : List Site) : Inputs n :=
  ⟨e.network,e.users,e.resolve,⟨e.entries,e.table,e.functions,fun _ => w,e.pool,e.hub⟩,e.tick⟩

def price (e : Context n) (t : Ticket) (w : List Site) :=
  quote (e.atWord w).model e.users e.resolve e.tick t

def search (e : Context n) (t : Ticket) (r : Rule) : List (List (Op n)) :=
  if t.signature.root = AmountRoute.root then
    ((tickPlan e.tick t).filter
      (SiteTick.accepts e.functions e.resolve t r.entry.name r.body)).toList
  else
    (SiteMachine.words r.entry.name r.body).filterMap fun w =>
      (price e t w).filter (align e.functions e.resolve t w)

def candidates (e : Context n) (k : Nat) (q : Request) : List (List (Op n)) :=
  match WriterBody.restore e.users k q with
  | none => []
  | some t =>
    if AssetIntent.Ticket.check e.network e.users AssetSignatures.all t then
      (e.table.flatMap fun r =>
        if r.entry.name = t.signature.root then search e t r else []).eraseDups
    else []

theorem distinct (e : Context n) (k : Nat) (q : Request) : (candidates e k q).Nodup := by
  unfold candidates
  split
  · exact .nil
  split
  · apply SiteMachine.nodup
  exact .nil

theorem search_iff :
    ops ∈ search e t r ↔ ∃ w, Runs r.entry.name r.body w ∧ price e t w = some ops ∧
      align e.functions e.resolve t w ops = true := by
  unfold search
  split
  · rename_i tick
    have eq : ∀ w, price e t w = tickPlan e.tick t := by
      intro w
      simp [price,quote,tick]
    simp only [Option.mem_toList,Option.filter_eq_some_iff,SiteTick.exact _ _ tick,eq]
    grind
  simp only [List.mem_filterMap,SiteMachine.words_iff,Option.filter_eq_some_iff]

theorem exact :
    ops ∈ candidates e k q ↔ ∃ w, predict (e.atWord w) k q = some ops := by
  simp only [SourceValidity.iff_parsed]
  constructor
  · intro mem
    unfold candidates at mem
    split at mem
    · contradiction
    rename_i ticket restored
    split at mem
    · rename_i valid
      rw [List.mem_eraseDups,List.mem_flatMap] at mem
      obtain ⟨rule,inside,hit⟩ := mem
      split at hit
      · rename_i named
        obtain ⟨word,path,priced,aligned⟩ := search_iff.mp hit
        exact ⟨word,ticket,rule,restored,AssetIntent.check_iff.mp valid,inside,named,
          path,priced,aligned⟩
      contradiction
    contradiction
  rintro ⟨word,ticket,rule,ok⟩
  have restored : WriterBody.restore e.users k q = some ticket := ok.restored
  have valid : Ticket.check e.network e.users AssetSignatures.all ticket = true :=
    AssetIntent.check_iff.mpr ok.valid
  simp only [candidates,restored,valid,ite_true,List.mem_eraseDups,List.mem_flatMap]
  refine ⟨rule,ok.found,?_⟩
  rw [ite_eq_left ok.name]
  exact search_iff.mpr ⟨word,ok.runs,ok.priced,ok.aligned⟩

theorem build_eq {a b : WriterAmounts.Model n} (same : a.functions = b.functions)
    (ρ : Resolution n) (t : Ticket) (i : Nat) (ss : List Site) :
    SourceBatch.build a ρ t i ss = SourceBatch.build b ρ t i ss := by
  induction ss generalizing i with
  | nil => rfl
  | cons s ss ih => simp only [SourceBatch.build,SourceBatch.line,same,ih]

theorem price_eq (env : Inputs n) (t : Ticket) :
    price (forget env) t (env.model.word t) =
      quote env.model env.users env.resolve env.tick t := by
  unfold price quote
  have same : ((forget env).atWord (env.model.word t)).model.functions = env.model.functions := rfl
  rw [build_eq same]; rfl

theorem included (ok : predict env k q = some ops) :
    ops ∈ candidates (forget env) k q := by
  obtain ⟨ticket,rule,parsed⟩ := SourceValidity.iff_parsed.mp ok
  apply exact.mpr
  refine ⟨env.model.word ticket,SourceValidity.iff_parsed.mpr
    ⟨ticket,rule,parsed.restored,parsed.valid,parsed.found,parsed.name,parsed.runs,?_,parsed.aligned⟩⟩
  exact (price_eq env ticket).trans parsed.priced

/-- The omitted path function is arbitrary, including its behavior on
    other tickets. All other inputs remain fixed. -/
theorem range :
    ops ∈ candidates e k q ↔ ∃ other : Inputs n, forget other = e ∧ predict other k q = some ops := by
  constructor
  · intro mem
    obtain ⟨word,hit⟩ := exact.mp mem
    exact ⟨e.atWord word,rfl,hit⟩
  rintro ⟨other,rfl,hit⟩
  exact included hit

end SoraSwap.SiteCandidates
