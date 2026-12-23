/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeBasketApproval
import SoraSwap.CodeLogProtection

/-!
A conditional exclusion result for a concatenated disclosure of the
ledger arguments, state key indices, decoded numeric values and response.
Scan the independent plan, then transport the result to the compiled
receipt. No runtime logging or encryption assumption is inferred.
-/
namespace SoraSwap.CodeBasketProtection
open CodeBasketEval (Receipt expected run)
open CodeBasketApproval (Bound)
open CodePublicFrame (Names render)
open PrivateCoverage (Protected scan)
open ClientEcho (Credentials utf8)
open ResponseTokens (Codecs)
open SignerTimeline (Population)
open CanonicalRequest (Bytes Accepted)
open N3xExecution.Projection (Input Plan)
open N3xIntent (Snapshot Route)
open BrowserSubmission (Delivery)

variable {n : Nat}

def chunks (names : Names n) (scope : String) (r : Receipt n) :=
  let frames := r.ops.map fun op => render names op [scope]
  let changes := r.writes.flatMap fun entry => [toString entry.1,toString entry.2]
  CodeLogProtection.chunks frames ++
    (changes ++ [toString r.result]).map fun s => (true,utf8 s)

def stream (names : Names n) (scope : String) (r : Receipt n) :=
  ((chunks names scope r).map Prod.snd).flatten

variable {p : Population} {k j : Nat} {delivery : Delivery (p.context j)}
  {names : Names n} {scope : String} {codecs : Codecs} {creds : Credentials}
  {texts : List String} {x : CodePolicy.Loaded} {s : Snapshot n} {route : Route}
  {users : MultiSigner.Directory} {ρ : AssetInstruction.Resolution n} {req : Accepted}
  {ops : List (Ledger.Op n)} {a : AssetPermit.Approval n} {book : List (AssetPermit.Approval n)}
  {sc : Nat → Option Nat} {i : Input n} {plan : Plan n} {l m : Ledger.State n}
  {t : CodeQuoteEval.Table} {depth : Nat} {out : Receipt n}

theorem protectedReceipt
    (bound : Bound x s route users ρ book k req ops a p j delivery sc i plan)
    (committed : run x.file s.cfg s.ctx s.state l sc t depth i = some (out,m))
    (safe : scan codecs creds [SignerTimeline.Event.send (p := p) j (.browser delivery)]
      [] texts (chunks names scope (expected i plan)) = true) :
    let raw := stream names scope out
    out.ops = ops ∧ Protected (p.secret k) raw ∧ PrivateRecordPrivacy.TextSafe (p.secret k) raw ∧
    ∀ text ∈ texts, ∀ token, token ≠ "" →
      (token = text ∨ token = codecs.jsonEscape text ∨ token = codecs.urlQuote text ∨
       token = codecs.base64 text) →
      ¬ List.IsInfix (utf8 token) raw ∧
      ¬ List.IsInfix (utf8 token) (OutputEscapes.decode raw) := by
  rw [bound.ledger] at committed
  obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp committed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  have used : CredentialBinding.Uses [SignerTimeline.Event.send (p := p) j (.browser delivery)] j :=
    .inl ⟨_,List.mem_cons_self⟩
  rw [bound.signed.same]
  exact ⟨bound.ordered,PrivateCoverage.signer safe (.inl used),PrivateCoverage.signer_text safe (.inl used),
    fun _ hit _ nonempty form => PrivateCoverage.sensitive safe hit nonempty form⟩

end SoraSwap.CodeBasketProtection
