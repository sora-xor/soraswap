/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRouteApproval
import SoraSwap.CodeLogProtection

/-!
A routed receipt exposes the transfers, the new history record and its
event. Earlier rows, other state, scratch and other host answers may
vary. Ledger admission is an additional observation. Separately require
a passing credential scan on the complete rendered receipt.
-/
namespace SoraSwap.CodeRoutePrivacy
open CodeRouteApproval (Replay Bound proposal expected record)
open CodeRouteLedger (Plan prepare plan settle)
open CodeRouteRecord (Store head receipt Action)
open CodeRoutePool (Snapshot Child Ready)
open CodeRouteEval (Answer)
open CodeQuoteEval (Inputs)
open CodeRoutePrograms (side code)
open CodeRouteTable (Method Verified)
open CodePublicFrame (Names render)
open PrivateCoverage (Protected scan)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open SignerTimeline (Population)
open CanonicalRequest (Accepted)
open SwapIntent (Venue Route Quote)
open BrowserSubmission (Delivery)
open Privacy (Secrets)

variable {n : Nat} {file : CodeImage.File} {v : Venue n} {i : Fin n} {m : Method}
  {amount limit : Nat} {direction : Int}

theorem independent (ok : Verified file) (history : CodeRouteRecord.Checked file)
    (venue : Secrets → Venue n) (e : Secrets → Inputs) (a : Secrets → Answer)
    (state : Secrets → Store) (address : Secrets → Nat)
    (snap : ∀ k, Snapshot (venue k) (e k) i (address k))
    (ready : ∀ k, Ready (venue k) (e k))
    (child : ∀ k, Child (venue k) (address k) (a k))
    (dir : ∀ k, side m direction = code (venue k).base) (write : m ≠ .direct)
    (same : ∀ k j, (venue k).router = (venue j).router ∧ (venue k).vault = (venue j).vault ∧
      (venue k).input = (venue j).input ∧ (venue k).output = (venue j).output ∧
      state k head = state j head ∧
      (SwapExecution.execute (venue k).pool amount limit true).map Prod.snd =
      (SwapExecution.execute (venue j).pool amount limit true).map Prod.snd) :
    ∀ k j height d d',
      prepare file (venue k) (e k) (a k) (state k) height d m amount direction limit =
      prepare file (venue j) (e j) (a j) (state j) height d' m amount direction limit := by
  intro k j height d d'
  rw [CodeRouteLedger.prepared ok history (snap k) (ready k) (child k) (dir k) write,
      CodeRouteLedger.prepared ok history (snap j) (ready j) (child j) (dir j) write]
  obtain ⟨router,vault,src,dst,h,output⟩ := same k j
  have plans : plan (venue k) i (state k) height amount limit =
      plan (venue j) i (state j) height amount limit := by
    funext paid
    have entries := (CodeRouteRecord.fullDisclosure (state k) (state j)
      (CodeRouteLedger.input (venue k) i height amount limit paid)
      (CodeRouteLedger.input (venue j) i height amount limit paid)).2
        ⟨h,by simp only [CodeRouteLedger.input,← dir]⟩
    simp only [plan,CodeRouteLedger.transfers,router,vault,src,dst,entries]
  simp only [plans]
  simpa only [Option.map_map,Function.comp_def] using
    congrArg (Option.map (plan (venue j) i (state j) height amount limit)) output

def visible (auth : Ledger.Admit n) (l : Ledger.State n) (s : Store) (p : Plan n) :=
  (settle auth l s p).map Prod.fst

theorem admission (auth other : Ledger.Admit n) (l z : Ledger.State n) (s t : Store) (p : Plan n) :
    visible auth l s p = visible other z t p ↔
      (Ledger.run auth l p.ops).isSome = (Ledger.run other z p.ops).isSome := by
  unfold visible settle
  cases Ledger.run auth l p.ops <;> cases Ledger.run other z p.ops <;> simp

def fields : Action → List Nat
  | .save c w => [c.name] ++ c.index.toList ++ [w]
  | .emit ordinal xs => ordinal :: xs

def chunks (names : Names n) (scope : String) (r : Plan n) :=
  let frames := r.ops.map fun op => render names op [scope]
  CodeLogProtection.chunks frames ++
    (r.history.flatMap fields ++ [r.result]).map fun w => (true,utf8 (toString w))

def stream (names : Names n) (scope : String) (r : Plan n) :=
  ((chunks names scope r).map Prod.snd).flatten

variable {p : Population} {k j : Nat} {delivery : Delivery (p.context j)}
  {names : Names n} {scope : String} {codecs : Codecs} {creds : Credentials}
  {texts : List String} {x : CodePolicy.Loaded} {route : Route} {q : Quote n}
  {users : MultiSigner.Directory} {ρ : AssetInstruction.Resolution n} {req : Accepted}
  {ops : List (Ledger.Op n)} {a : AssetPermit.Approval n} {book : List (AssetPermit.Approval n)}
  {l z : Ledger.State n} {s t : Store} {auth : Ledger.Admit n} {out : Plan n}
  {e : Inputs} {child : Answer} {address height depth : Nat}

theorem protectedReceipt (bound : Bound x v route q users ρ book k req ops a p j delivery)
    (snap : Snapshot v e q.trader address) (ready : Ready v e) (link : Child v address child)
    (committed : (proposal x v route q e child s height depth).bind (settle auth l s) =
      some (out,z,t))
    (safe : scan codecs creds [SignerTimeline.Event.send (p := p) j (.browser delivery)]
      [] texts (chunks names scope (expected v q s height)) = true) :
    let raw := stream names scope out
    out.ops = ops ∧ Protected (p.secret k) raw ∧ PrivateRecordPrivacy.TextSafe (p.secret k) raw ∧
    ∀ text ∈ texts, ∀ token, token ≠ "" →
      (token = text ∨ token = codecs.jsonEscape text ∨ token = codecs.urlQuote text ∨
       token = codecs.base64 text) →
      ¬ List.IsInfix (utf8 token) raw ∧
      ¬ List.IsInfix (utf8 token) (OutputEscapes.decode raw) := by
  rw [bound.toReplay.execution snap ready link] at committed
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp committed
  obtain ⟨rfl,_⟩ := Prod.mk.inj eq
  have used : CredentialBinding.Uses [SignerTimeline.Event.send (p := p) j (.browser delivery)] j :=
    .inl ⟨_,List.mem_cons_self⟩
  rw [bound.signed.same]
  exact ⟨bound.ordered _ _,PrivateCoverage.signer safe (.inl used),
    PrivateCoverage.signer_text safe (.inl used),
    fun _ hit _ nonempty form => PrivateCoverage.sensitive safe hit nonempty form⟩

end SoraSwap.CodeRoutePrivacy
