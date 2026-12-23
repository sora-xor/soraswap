/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Protection
import SoraSwap.EffectAudit

/-!
Compare a submitted view against the public reconstruction before applying
the protected-account policy. The caller supplies the checked public
operations, registration domains and stamps, and a trusted opening world.
-/
namespace SoraSwap.NativeC10Verification
open Iroha (AccountId AssetKey)
open NativeC10Routing (Domains rules)
open NativeC10Privacy (View observe preview)
open NativeC10Protection (Protected check)
open NativeScale (Layout Matches)
open NativeProgram (Store)
open NativeDirect (Row segments)
open NativeEffects (trace)
open CodeC10HostQueue (Input State Pricing change stamp)
open CodeC10HostPrivacy (SamePublic stamps)
open CodeC10Queue (Valid Catalog)
open CodeC10HostBatch (prepared)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)

deriving instance DecidableEq for CodeC10HostQueue.Instruction
deriving instance DecidableEq for CodeC10HostQueue.Effect
deriving instance DecidableEq for CodeC10HostCapture.Trace
deriving instance DecidableEq for NativeC10Transaction.Record
deriving instance DecidableEq for View

variable {n : Nat}

def compare (m : Layout n) (protect : AccountId → Bool) (limit : AssetKey → Nat)
    (l : Iroha.Ledger) (os : List (Ledger.Op n)) (predicted : Option (View n))
    (observed : View n) :=
  decide (predicted = some observed) && check m protect limit l os observed

def compatible (m : Layout n) (w : Store) (os : List (Ledger.Op n)) (tr : View n) : Bool :=
  let fits (i : CodeC10HostQueue.Instruction n) : Decidable (NativeC10Host.consistent m i) := by
    cases i with
    | move _ _ _ _ scope => cases scope <;> unfold NativeC10Host.consistent <;> infer_instance
    | _ => unfold NativeC10Host.consistent; infer_instance
  (tr.host.rows.all fun e => @decide _ (fits e.instruction)) &&
    os.all fun o => decide (w.numeric.ledger.spec (m.id o.asset) ≠ none →
                             rules w (m.id o.asset) = false)

structure Public (n : Nat) where
  journal : List (Ledger.Op n)
  homes : List String
  tags : List CodeC10HostQueue.Stamp

def publicInput (r : Run n Word) (xs : List (Input n)) : Public n :=
  ⟨ops r,CodeC10Exposure.domains r.calls,stamps xs⟩

def Public.rows (p : Public n) :=
  CodeC10HostPrivacy.describe p.tags p.journal p.homes

/-- Reject missing or surplus entries in any of the three lists. -/
def Public.complete (p : Public n) :=
  decide (p.rows.map CodeC10HostQueue.Effect.origin = p.tags ∧
          p.rows.filterMap CodeC10HostPrivacy.registration = p.homes ∧
          p.rows.mapM (fun e => CodeC10HostQueue.project e.instruction) = some p.journal)

def predict (m : Layout n) (d : Domains) (w : Store) (query : Option Catalog)
    (fees : Pricing n) (s : State n) (names : CodePublicFrame.Names n)
    (lit : Literals) (p : Public n) :=
  let extras := CodeC10Exposure.rebuild lit (p.journal.map fun o => AssetTrace.kind o.action) p.homes
  let packets := CodeC10Privacy.projected names p.journal extras
  (CodeC10HostBatch.stage query fees s p.rows).map fun (_,gs) =>
    NativeC10Privacy.attach m d w ⟨packets,p.rows,gs⟩

def verify (m : Layout n) (protect : AccountId → Bool) (limit : AssetKey → Nat)
    (d : Domains) (w : Store) (query : Option Catalog) (fees : Pricing n) (s : State n)
    (names : CodePublicFrame.Names n) (lit : Literals) (p : Public n) (tr : View n) :=
  p.complete && compatible m w p.journal tr &&
    compare m protect limit w.numeric.ledger p.journal (predict m d w query fees s names lit p) tr

variable {m : Layout n} {d : Domains} {w : Store} {tr : View n}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry} {table : CodeC10Dispatch.Table}
  {names : CodePublicFrame.Names n} {lit : Literals} {r u : Run n Word} {xs ys : List (Input n)}
  {s : State n} {fees : Pricing n} {query : Option Catalog}
  {protect : AccountId → Bool} {limit : AssetKey → Nat}

theorem compatible_iff {os : List (Ledger.Op n)} {opening : Ledger.State n}
    (prior : Matches m opening w.numeric.ledger) :
    compatible m w os tr = true ↔
      (∀ e ∈ tr.host.rows, NativeC10Host.consistent m e.instruction) ∧
      NativeC10Scope.Opening m (rules w) opening os := by
  simp only [compatible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,prior.spec,
    NativeScale.Layout.visible,NativeC10Scope.Opening]
  apply and_congr_right
  intro _
  refine forall_congr' fun o => forall_congr' fun _ => ?_
  split <;> simp_all

theorem complete (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls) :
    (publicInput r xs).complete = true := by
  have recd := CodeC10HostAudit.recording ok h events
  have rows := CodeC10HostPrivacy.representation recd
  rw [events] at rows
  simp only [Public.complete,Public.rows,publicInput,rows.2.2,decide_eq_true_eq]
  exact ⟨rows.1,rows.2.1,CodeC10HostBatch.projects recd⟩

theorem predicted :
    predict m d w query fees s names lit (publicInput r xs) =
      preview m d w query fees s names lit r (stamps xs) := by
  simp only [predict,publicInput,Public.rows,preview,CodeC10HostCapture.preview,
    CodeC10Slices.predicted,Option.map_map]
  rfl

theorem verified (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued) :
    verify m protect limit d w query fees s names lit (publicInput r xs) tr = true ↔
      compatible m w (ops r) tr = true ∧ observe m d w query fees s xs = some tr ∧
      check m protect limit w.numeric.ledger (ops r) tr = true := by
  rw [NativeC10Privacy.predict ok h events ready valid,verify,complete ok h events,predicted,Bool.true_and]
  simp only [compare,Bool.and_eq_true,decide_eq_true_eq,publicInput]

/-- Recover the entire disclosed operation history from the submitted rows.
No opening world, policy or signing credentials are needed to read it. -/
def recover (tr : View n) : Option (Public n) := do
  let journal ← tr.host.rows.mapM fun e => CodeC10HostQueue.project e.instruction
  return ⟨journal,tr.host.rows.filterMap CodeC10HostPrivacy.registration,
    tr.host.rows.map CodeC10HostQueue.Effect.origin⟩

theorem recovered {p : Public n}
    (pass : verify m protect limit d w query fees s names lit p tr = true) :
    recover tr = some p := by
  simp only [verify,Public.complete,compare,Bool.and_eq_true,decide_eq_true_eq] at pass
  obtain ⟨⟨⟨tags,homes,body⟩,_⟩,seen,_⟩ := pass
  unfold predict at seen
  obtain ⟨⟨_,_⟩,_,rfl⟩ := Option.map_eq_some_iff.mp seen
  simp only [recover,NativeC10Privacy.attach,body,Option.bind_eq_bind,Option.bind_some,tags,homes]
  rfl

/-- Even changing the layout, resolver, cost model, store and selected
accounts cannot make one view validate two different public histories. -/
theorem binding {p q : Public n} {m' : Layout n} {protect' : AccountId → Bool}
    {limit' : AssetKey → Nat} {d' : Domains} {w' : Store} {query' : Option Catalog}
    {fees' : Pricing n} {s' : State n} {names' : CodePublicFrame.Names n} {lit' : Literals}
    (pass : verify m protect limit d w query fees s names lit p tr = true)
    (also : verify m' protect' limit' d' w' query' fees' s' names' lit' q tr = true) :
    p = q :=
  Option.some.inj ((recovered pass).symm.trans (recovered also))

theorem unique {p : Public n} {other : View n}
    (pass : verify m protect limit d w query fees s names lit p tr = true)
    (also : verify m protect limit d w query fees s names lit p other = true) :
    tr = other := by
  simp only [verify,compare,Bool.and_eq_true,decide_eq_true_eq] at pass also
  exact Option.some.inj (pass.2.1.symm.trans also.2.1)

/-- Changes outside the public projections cannot change the decision
about any particular submitted observation. -/
theorem independent (fixed : SamePublic r u xs ys) :
    verify m protect limit d w query fees s names lit (publicInput r xs) tr =
    verify m protect limit d w query fees s names lit (publicInput u ys) tr := by
  simp only [publicInput,fixed.1,fixed.2.1,fixed.2.2]

/-- With fixed verification inputs, two independently accepted receipts
coincide exactly when their public projections coincide. -/
theorem same_iff {other : View n}
    (pass : verify m protect limit d w query fees s names lit (publicInput r xs) tr = true)
    (also : verify m protect limit d w query fees s names lit (publicInput u ys) other = true) :
    tr = other ↔ SamePublic r u xs ys := by
  constructor
  · rintro rfl
    have eq := binding pass also
    exact ⟨congrArg Public.tags eq,congrArg Public.journal eq,congrArg Public.homes eq⟩
  · intro fixed
    rw [independent fixed] at pass
    exact unique pass also

theorem accepted (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (start : w.consistent) (prior : Matches m r.s w.numeric.ledger)
    (aligned : NativePolicy.Aligned m r.s w)
    (pass : verify m protect limit d w query fees s names lit (publicInput r xs) tr = true) :
    ∃ v cs rs log, tr.outcome = some ⟨none,log⟩ ∧
      NativeC10Transaction.settle m d w tr.host.rows = some (v,⟨none,log⟩) ∧
      NativeC10Audit.Prefixes m d w v r.s (MultiSigner.ledger r.s r.xs) tr.host.rows (ops r) cs rs ∧
      v.consistent ∧ rs.map Row.actor = xs.map (fun i => AccountId.mk (stamp i.origin).authority) ∧
      log = trace (segments rs) ∧ Protected m protect limit w v (ops r) rs log := by
  obtain ⟨fits,seen,pass⟩ := (verified ok h events ready valid).mp pass
  obtain ⟨layout,routing⟩ := (compatible_iff prior).mp fits
  exact NativeC10Protection.accepted ok h events ready valid seen layout routing start prior aligned pass

/-- Bind a scan of the supplied bytes to the accepted execution. -/
theorem disclosed (ok : CodeC10Coverage.Verified files bundle table)
    (h : Checked files bundle names lit r) (events : xs.map Input.event = r.calls)
    (ready : prepared r.d.resolve xs) (valid : Valid change s.queued)
    (pass : verify m protect limit d w query fees s names lit (publicInput r xs) tr = true)
    {c : ResponseTokens.Codecs} {k : ClientEcho.Credentials} {idle : List Nat}
    {texts : List String} {enc : NativeC10Privacy.Codec n}
    {order : List NativeC10Privacy.Slice} {reads : List (Bool × SigningFiles.Bytes)}
    (scan : NativeC10Privacy.approve c k (MultiSigner.events r.xs) idle texts enc tr order reads = true) :
    observe m d w query fees s xs = some tr ∧
    NativeC10Privacy.select enc tr order = some (CodeC10Slices.captured reads) ∧
    (∀ piece ∈ reads, piece.1 = true) ∧
    ∀ bs, List.IsPrefix bs (CodeC10Slices.captured reads) →
      CodeC10Slices.Safe c (MultiSigner.events r.xs) idle texts bs := by
  have seen := ((verified ok h events ready valid).mp pass).2.1
  obtain ⟨bytes,all,safe⟩ := NativeC10Privacy.approval.mp scan
  exact ⟨seen,bytes,all,fun bs cut => CodeC10Slices.safeOfScan (safe bs cut)⟩

end SoraSwap.NativeC10Verification
