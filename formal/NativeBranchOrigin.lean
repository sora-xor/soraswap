/- SPDX-License-Identifier: Apache-2.0 -/
import NativeBranchReplay
import NativeImageReplay

/-!
For each credential and request, cut its piece out of a private choice
list using the preceding signed requests. Check that it names exactly
the batch in the signed image receipt. Locate each payment in the physical
trace and recover the ledger immediately after that call.
-/
namespace SoraSwap.NativeBranchOrigin
open Iroha (AccountId LedgerEvent)
open NativeDisclosure (capture verifier)
open NativeContinuity (Window)
open NativeDirect (Row)
open NativeProgram (Store Call)
open NativeRestart (Chain)
open NativeScale (Layout Matches)
open NativeOwnerRules (Encoding)
open NativeCompact (Record)
open NativeEffects (trace)
open NativePhysicalTrace (relevant)
open NativeSlice (rows)
open NativeSourceTrace (Boundary)
open NativeSourceReview (policy evidence)
open NativeShared (constrained Limit)
open MultiSigner (Directory Step invocations ledger)
open SignerTimeline (Population)
open SignerAudit (inputs)
open AssetAccess (Entry)
open AssetPath (Rule Site)
open AssetIntent (Ticket)
open AssetInstruction (Resolution)
open AssetPermit (Approval)
open CanonicalRequest (Bytes)
open PostedHistory (Policy posted Batch)
open SourceBatch (Inputs)
open SharedSafety (Coherent)
open ImageCatalog (Plan)
open ImageEvidence (Snapshot)
open ImageImports (Port)
open ComparedImages (Image Report)

variable {n : Nat} {p : Population} {entries : List Entry} {table : List Rule}
  {fs : List AssetBinding.Function} {m : Layout n} {out : Record}
  {s t : Ledger.State n} {xs l tail : List (Step p n)} {v : SourcePrivate.View n}
  {w z : Store} {call : MultiSigner.Call n}


open NativeBranchReplay (Result)
open NativeImageReplay (Located)
open SourceReplay (requests)
open SiteCandidates (Context forget)
open SiteJournal (payments)
open BranchArchive (width)
open BranchTape (replay)
open NativeBranchCapture (extract)

variable {d : Policy n} {window : Window n} {env : Inputs n}
  {limits : List (Limit n)} {tape : List Nat}
  {plan : Plan} {files : List Image} {reports : List Report} {ports : List Port}
  {x : Snapshot} {store : WriterArtifact.Snapshot}

def slice (e : Context n) (tape : List Nat) (front : List RequestBook.Ticket)
    (key : RequestBook.Ticket) :=
  (tape.drop (width e front)).take (width e [key])

theorem isolate (ok : Result d window env s xs m w z out limits tape)
    (cut : xs = l ++ .invoke call :: tail)
    (ran : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some t)
    (active : call.inv.ops ≠ []) {k : Nat} {req : CanonicalRequest.Accepted}
    (tag : call.tag = some (k,req)) :
    let key := (k,req.val)
    let code := slice (forget env) tape (requests s l) key
    replay (forget env) (ledger s l) [key] code = some ([call.inv.ops],t) ∧
      ∀ other, BranchTape.read (forget env) [key] other = some [call.inv.ops] → other = code := by
  obtain ⟨before,after⟩ := ok.cuts l (.invoke call :: tail) cut
  have single : posted (ledger s l) (.invoke call :: tail) =
      PostedHistory.batch call :: posted t tail :=
    PostedHistory.occurrence (l := []) (x := call) (r := tail) (s := ledger s l) rfl ran active
  have paymentsEq : payments (ledger s l) (.invoke call :: tail) =
      [call.inv.ops] ++ payments t tail := by rw [payments,single]; rfl
  have tags : requests (ledger s l) (.invoke call :: tail) =
      [(k,req.val)] ++ requests t tail := by
    simp [requests,SourceAudit.keys,single,PostedHistory.batch,tag]
  have rest := (BranchTape.replay_iff.mp after).1
  rw [paymentsEq,tags] at rest
  have head := (BranchArchive.split (front := [(k,req.val)]) (first := [call.inv.ops]) rest rfl).1
  have paid := (BranchTape.replay_iff.mp after).2
  rw [paymentsEq,List.flatten_append,SiteReplay.append] at paid
  obtain ⟨u,first,_⟩ := Option.bind_eq_some_iff.mp paid
  simp only [List.flatten_cons,List.flatten_nil,List.append_nil] at first
  have same := SwapPosted.same_run first ran
  subst u
  exact ⟨BranchTape.replay_iff.mpr ⟨head,by simpa using first⟩,fun _ h => BranchTape.canonical h head⟩

def Bound (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (x : Snapshot) (store : WriterArtifact.Snapshot) (env : Inputs n)
    (s : Ledger.State n) (xs : List (Step p n)) (m : Layout n)
    (w z : Store) (out : Record) (tape : List Nat) :=
  ∀ key ∈ requests s xs, ∃ l call tail t k req,
    xs = l ++ MultiSigner.Step.invoke call :: tail ∧ call.tag = some (k,req) ∧ key = (k,req.val) ∧
    Ledger.run call.inv.auth (ledger s l) call.inv.ops = some t ∧ call.inv.ops ≠ [] ∧
    SharedSafety.Protected xs k ∧
    ImageJournal.Receipt plan files reports ports x store env xs l call tail t k req ∧
    Located s t xs l call tail m w z out ∧
    let code := slice (forget env) tape (requests s l) key
    replay (forget env) (ledger s l) [key] code = some ([call.inv.ops],t) ∧
      ∀ other, BranchTape.read (forget env) [key] other = some [call.inv.ops] → other = code

theorem bound (ok : Result d window env s xs m w z out limits tape)
    (signed : ImageProtection.Result plan files reports ports x store env s xs)
    (f : RequestBook.Ticket → SourceScope.Defaults n) :
    Bound plan files reports ports x store env s xs m w z out tape := by
  intro key hit
  have full := signed.prefixes xs [] (List.append_nil _).symm f
  obtain ⟨l,c,r,t,req,cut,ran,active,tag,body,_,_⟩ := full.each _ hit
  obtain ⟨k,q,seen,receipt⟩ := signed.each l c r t cut ran active
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (tag.symm.trans seen))
  have eq : key = (key.1,req.val) := by rw [body]
  refine ⟨l,c,r,t,key.1,req,cut,tag,eq,ran,active,full.secret hit,receipt,
    NativeImageReplay.positions (ok.original f).physical cut ran active,?_⟩
  simpa only [body] using isolate ok cut ran active tag

def At (plan : Plan) (files : List Image) (reports : List Report) (ports : List Port)
    (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) (x : Snapshot) :=
  ∀ {n : Nat} {p : Population} (network : Bytes) (users : Directory) (ρ : Resolution n)
    (word : Ticket → List Site) (window : Window n) (book : List (Approval n))
    (s : Ledger.State n) (xs : List (Step p n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (w : Store) (cs : List Call) (rs : List Row)
    (z : Store) (out : Record) (limits : List (Limit n)),
    window.initial s → Coherent (MultiSigner.events xs) →
    (∀ k, p.fields k = BodyCodec.decode) →
    Matches m s w.numeric.ledger → LedgerScale.Safe m.scale s →
    LedgerScale.Budget m.scale s (ScaleHistory.planned (invocations xs)) →
    Chain w cs rs z →
    constrained table fs (AssetPath.internal table s (invocations xs)) (verifier p)
      network users ρ word window book chain enc protect m limits
      (capture s (inputs xs) protect w.numeric.ledger rs cs) = some out →
    let d := policy network users ρ book s xs
    ∀ ticks, (posted s xs).all (HookEvidence.check d ticks) = true →
      let env := evidence entries table fs d word window ticks
      ∀ store, ρ.storage.imported = x.imported →
        (ImageDisclosure.batch env.users s xs).all (ImageDisclosure.check plan files x store) = true →
        ∃ tape, Result d window env s xs m w z out limits tape ∧
          ∀ f : RequestBook.Ticket → SourceScope.Defaults n,
            SourceProtection.Protected (SourcePrivate.isolate env f) s xs xs ∧
            NativeImageIndex.Bijection s xs m out ∧
            NativeImageIndex.Joined plan files reports ports x store env s xs m w z out ∧
            Bound plan files reports ports x store env s xs m w z out tape

theorem verified (books : NativeBranchReplay.Checked entries table fs)
    (images : NativeImageReplay.At plan files reports ports entries table fs x) :
    At plan files reports ports entries table fs x := by
  intro n p network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made d ticks hooks env store imports inspected
  obtain ⟨code,ok⟩ := books network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made ticks hooks
  obtain ⟨signed,all⟩ := images network users ρ word window book s xs chain enc protect m w cs rs z out limits
    initial directory codec start safe budget exec made ticks hooks store imports inspected
  refine ⟨code,ok,?_⟩
  intro f
  exact ⟨(ok.original f).verified xs [] (List.append_nil _).symm,(all f).2.1,(all f).2.2.1,bound ok signed f⟩

end SoraSwap.NativeBranchOrigin
