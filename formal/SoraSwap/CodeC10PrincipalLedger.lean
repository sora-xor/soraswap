/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalBatch
import SoraSwap.EffectAudit

/-! Re-decode principal operations from the exact guest cuts and
compare them with the signed journal, including registration domains.
Replacing all the supplied readers with these concrete ones preserves
the full queue, prices, rejection and ledger result. -/
namespace SoraSwap.CodeC10PrincipalLedger
open CodeC10PrincipalBatch (Policy Checked scan)
open CodeC10PrincipalValue (Context)
open CodeC10PrincipalTree (Visit collect)
open CodeC10HostFrame (Word Request decode)
open CodeC10GuestQueue (Window Settings requests reads replay send settings)
open CodeC10HostQueue (State Pricing Input change)
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestJournal (windows Effects)
open CodeC10GuestIsolation (Same Children)
open CodeC10GuestLedger (settle Receipt Exact)
open CodeC10Exposure (Run ops)
open CodeC10Queue (Catalog Valid)
open CodeC10HostBatch (stage effects)
open Ledger (Admit)

deriving instance DecidableEq for CodeC10HostFrame.Request

variable {n : Nat}

def verify (c : Context n) (fuel : Nat) (j : Invocation) (xs : List Tree)
    (ms : List Policy) (items : List (Input n)) (ps : List Principal) (os : List (Ledger.Op n)) := do
  let ds ← scan c fuel j xs ms items
  let rs ← reads (windows ps) ds
  guard (rs = requests items os)
  return ds

variable {c : Context n} {ms : List Policy} {fuel : Nat} {j k : Invocation} {xs ys : List Tree}
    {items : List (Input n)} {ps : List Principal} {rs : List (Request n)}
    {ws : List Window} {ds es : List (Settings n)} {os : List (Ledger.Op n)}
    {s : State n} {query : Option Catalog} {fees : Pricing n}
    {r : Run n Word} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
    {table : CodeC10Dispatch.Table}

theorem sameQueue (left : reads ws ds = some rs) (right : reads ws es = some rs)
    (origins : ds.map Settings.origin = es.map Settings.origin) :
    replay query fees s ws ds = replay query fees s ws es := by
  induction ws generalizing ds es rs s with
  | nil =>
    cases ds <;> cases es <;> first | rfl | contradiction
  | cons w ws ih =>
    cases ds <;> cases es <;> try contradiction
    simp only [reads,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at left right
    obtain ⟨req,head,tail,next,rfl⟩ := left
    obtain ⟨z,front,more,after,eq⟩ := right
    obtain ⟨rfl,rfl⟩ := List.cons.inj eq
    simp only [List.map_cons,List.cons.injEq] at origins
    simp only [replay,send,head,front,origins.1,fun t => ih (s := t) next after origins.2]

theorem isolated (same : Same j k) (rest : Children xs ys) :
    verify c fuel j xs ms items ps os = verify c fuel k ys ms items ps os := by
  simp only [verify,CodeC10PrincipalBatch.isolated same rest]

structure Certified (c : Context n) (fuel : Nat) (j : Invocation) (xs : List Tree)
    (ms : List Policy) (items : List (Input n)) (ps : List Principal) (r : Run n Word)
    (s : State n) (query : Option Catalog) (fees : Pricing n) (ds : List (Settings n)) : Prop where
  visits : ∃ us, collect fuel j xs = some us ∧ us.map Visit.window = windows ps ∧
    Checked c us ms (items.map Input.origin) ds (requests items (ops r))
  policies : ms.length = ps.length
  origins : ds.map Settings.origin = items.map Input.origin
  decoded : reads (windows ps) ds = some (requests items (ops r))
  queue : replay query fees s (windows ps) ds = stage query fees s (effects items (ops r))
  payment : ∀ (auth : Admit n) (bank : Ledger.State n),
    settle query fees auth s bank (windows ps) ds =
      settle query fees auth s bank (windows ps) (items.map settings)
  ledger : ∀ {auth : Admit n} {bank : Ledger.State n} {out : Receipt n},
    settle query fees auth s bank (windows ps) ds = some out →
    out.requests.map Request.op = ops r ∧ Exact bank out.ledger (ops r)

theorem certified (closed : Closed files bundle table j xs ps)
    (guest : Effects r items ps s query fees)
    (ok : verify c fuel j xs ms items ps (ops r) = some ds) :
    Certified c fuel j xs ms items ps r s query fees ds := by
  simp only [verify,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨ds,scanned,rs,read,_,agree,rfl⟩ := ok
  simp [guard] at agree
  subst rs
  obtain ⟨us,seen,found⟩ := Option.bind_eq_some_iff.mp scanned
  obtain ⟨order,all⟩ := CodeC10PrincipalTree.ordered closed seen
  have cert := CodeC10PrincipalBatch.checked all found (show reads (us.map Visit.window) ds =
      some (requests items (ops r)) by rw [order]; exact read)
  obtain ⟨len,_,same⟩ := CodeC10PrincipalBatch.lengths cert
  have count : ms.length = ps.length := by
    have eq := congrArg List.length order
    simp [windows] at eq
    exact len.symm.trans eq
  have queue := sameQueue (s := s) (query := query) (fees := fees) read guest.decoded
    (by rw [same,List.map_map]; rfl)
  refine ⟨⟨_,seen,order,cert⟩,count,same,read,queue.trans guest.queue,?_,?_⟩
  · intro auth bank
    simp only [settle,read,guest.decoded,queue]
  · intro auth bank out paid
    obtain ⟨got,_,_,finished⟩ := CodeC10GuestLedger.accepted.mp paid
    have eq : out.requests.map Request.op = ops r := by
      rw [Option.some.inj (got.symm.trans read),guest.operations]
    rw [eq] at finished
    exact ⟨eq,CodeC10GuestLedger.exact finished⟩

end SoraSwap.CodeC10PrincipalLedger
