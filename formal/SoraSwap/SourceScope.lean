/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SourceDirectory
import SoraSwap.SourceCertificate

/-!
Scope the evidence for computing a list of complete requests. Exclude
unselected profiles, targets, ticket paths, quotes and position-indexed
observations. The general identifier and state resolvers, mapAt, scales
and public source models remain fixed. This does not hide the request
bodies themselves, nor does it authenticate the retained evidence.
-/
namespace SoraSwap.SourceScope
open SourceBatch (Inputs predict quote path)
open SourceDirectory (directory)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open WriterBody (restore)
open RequestBook (book)
open MultiSigner (Step)
open SourceAudit (calculate reconstruct)
open SourceReplay (requests replay)
open SourceBudget (amount value)

abbrev Keys := List RequestBook.Ticket

structure Defaults (n : Nat) where
  pool : SwapIntent.Venue n
  hub : N3xIntent.Snapshot n

variable {n : Nat} {env : Inputs n} {ks : Keys} {f : Defaults n}
  {t : Ticket} {q : CanonicalRequest.Request} {k i : Nat}

def selected (ks : Keys) (t : Ticket) := (t.key,t.request) ∈ ks

instance (ks : Keys) (t : Ticket) : Decidable (selected ks t) := by
  unfold selected; infer_instance

def keep (env : Inputs n) (ks : Keys) (t : Ticket) (addr : String) (i : Nat) :=
  decide (selected ks t ∧ addr = t.address ∧ i < (env.model.word t).length)

def trimmed (env : Inputs n) (ks : Keys) : Resolution n :=
  let r := env.resolve
  { r with storage := { r.storage with
      observed := fun t a key i =>
        if keep env ks t a i then r.storage.observed t a key i else none
      amountAt := fun t a name key i =>
        if keep env ks t a i then r.storage.amountAt t a name key i else none } }

def restrict (env : Inputs n) (ks : Keys) (f : Defaults n) : Inputs n :=
  { env with
    users := directory env.users ks
    resolve := AmountPrivacy.replace env.resolve (trimmed env ks)
    model := { env.model with
      word := fun t => if selected ks t then env.model.word t else []
      pool := fun t => if selected ks t ∧ (SwapIntent.route t.signature.root).isSome then
        env.model.pool t else f.pool
      hub := fun t => if selected ks t ∧ (N3xIntent.route t.signature.root).isSome then
        env.model.hub t else f.hub }
    tick := fun t => if selected ks t ∧ t.signature.root = AmountRoute.root then env.tick t else none }

theorem hidden {addr : String} (off : ¬selected ks t ∨ addr ≠ t.address ∨
    (env.model.word t).length ≤ i) (f : Defaults n) :
    let s := (restrict env ks f).resolve.storage
    (∀ key, s.observed t addr key i = none) ∧
      ∀ name key, s.amountAt t addr name key i = none := by
  have absent : keep env ks t addr i = false := by
    simp only [keep,decide_eq_false_iff_not]
    rintro ⟨used,eq,lt⟩
    exact off.elim (· used) (fun other => other.elim (· eq) (Nat.not_le_of_lt lt))
  simp [restrict,AmountPrivacy.replace,trimmed,absent]

theorem outside (env : Inputs n) (f : Defaults n) (off : ¬selected ks t) :
    let e := restrict env ks f
    e.model.word t = [] ∧ e.model.pool t = f.pool ∧ e.model.hub t = f.hub ∧ e.tick t = none := by
  simp [restrict,off]

theorem retained (used : selected ks t) (inside : i < (env.model.word t).length) :
    AmountPrivacy.Agrees env.resolve (trimmed env ks) t i := by
  simp [AmountPrivacy.Agrees,trimmed,keep,used,inside]

theorem price (env : Inputs n) (f : Defaults n) (used : selected ks t) :
    let e := restrict env ks f
    quote env.model env.users env.resolve env.tick t = quote e.model e.users e.resolve e.tick t := by
  intro e
  rw [SourceReads.plan (τ := trimmed env ks) (fun _ h => retained used h)]
  have who : (env.users t.key).account = (e.users t.key).account :=
    (SourceDirectory.retains env.users (show (t.key,t.request) ∈ ks from used)).1
  have word : e.model.word t = env.model.word t := ite_eq_left used
  by_cases hook : t.signature.root = AmountRoute.root
  · simp only [quote,hook,ite_true,SourceBatch.tickPlan]
    have tick : e.tick t = env.tick t := ite_eq_left ⟨used,hook⟩
    rw [tick]
  simp only [quote,ite_eq_right hook]
  cases swap : SwapIntent.route t.signature.root with
  | some r =>
    have same : e.model.pool t = env.model.pool t := ite_eq_left ⟨used,by rw [swap]; rfl⟩
    simp only [same,SwapIntent.price,who]
    rfl
  | none =>
    cases hub : N3xIntent.route t.signature.root with
    | some r =>
      have same : e.model.hub t = env.model.hub t := ite_eq_left ⟨used,by rw [hub]; rfl⟩
      simp only [same,N3xIntent.price,who]
      rfl
    | none =>
      rw [word]
      suffices ∀ (i : Nat) (ss : List AssetPath.Site),
          SourceBatch.build env.model e.resolve t i ss = SourceBatch.build e.model e.resolve t i ss
        from this 0 _
      intro i ss
      induction ss generalizing i with
      | nil => rfl
      | cons site rest ih =>
        rw [SourceBatch.build,SourceBatch.build,ih]
        rfl

theorem predict_eq (env : Inputs n) (f : Defaults n) (hit : (k,q) ∈ ks) :
    predict env k q = predict (restrict env ks f) k q := by
  have agree := SourceDirectory.retains env.users hit
  let e := restrict env ks f
  have same : restore env.users k q = restore e.users k q := SourceDirectory.same agree
  change predict env k q = predict e k q
  rw [predict,predict,← same]
  cases restored : restore env.users k q with
  | none => rfl
  | some t =>
    obtain ⟨key,req,addr⟩ := SourceDirectory.recovered restored
    subst k q
    have selectedHere : selected ks t := hit
    have word : e.model.word t = env.model.word t := ite_eq_left selectedHere
    have authority : (env.users t.key).account = (e.users t.key).account := agree.1
    have resolve : (env.users t.key).resolve t.address = (e.users t.key).resolve t.address :=
      agree.2 _ addr
    have route : path env.model t = path e.model t := by
      rw [path,path,word]; rfl
    have quoted : quote env.model env.users env.resolve env.tick t =
        quote e.model e.users e.resolve e.tick t := price env f selectedHere
    have aligned : AssetAlignment.align env.model.functions env.resolve t (env.model.word t) =
        AssetAlignment.align e.model.functions e.resolve t (env.model.word t) :=
      AmountPrivacy.align (τ := trimmed env ks) (fun _ h => retained selectedHere h)
    simp only [Option.bind_eq_bind,Option.bind_some,AssetIntent.Ticket.check,authority,resolve,route,
      quoted,word,aligned]
    rfl

theorem calculate_eq (env : Inputs n) (f : Defaults n) (hit : (k,q) ∈ ks) :
    calculate env (k,q) = calculate (restrict env ks f) (k,q) := by
  have rs : restore env.users k q = restore (restrict env ks f).users k q :=
    SourceDirectory.same (SourceDirectory.retains env.users hit)
  simp only [calculate,rs,predict_eq env f hit]

theorem identical (env : Inputs n) (f : Defaults n) {used : Keys} (sub : used ⊆ ks) :
    reconstruct env used = reconstruct (restrict env ks f) used := by
  unfold reconstruct
  induction used with
  | nil => rfl
  | cons k rest ih =>
    obtain ⟨k,q⟩ := k
    rw [List.mapM_cons,List.mapM_cons,calculate_eq env f (sub List.mem_cons_self),
      ih (fun _ h => sub (List.mem_cons_of_mem _ h))]

theorem amount_eq (env : Inputs n) (f : Defaults n) {used : Keys} (sub : used ⊆ ks)
    (a : Ledger.Asset) (metric : Ledger.Action n → Nat) :
    amount env a metric used = amount (restrict env ks f) a metric used := by
  unfold amount
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨k,q⟩ hit
  simp only [value,predict_eq env f (sub hit)]

theorem replay_eq (env : Inputs n) (f : Defaults n) {used : Keys} (sub : used ⊆ ks)
    (s : Ledger.State n) : replay env s used = replay (restrict env ks f) s used := by
  rw [replay,replay,identical env f sub]

end SoraSwap.SourceScope
