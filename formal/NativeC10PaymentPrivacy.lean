/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Deposit

/-!
The verifier can be run with the caller label and ABI root, without an
approval book, private signer timeline or request body. Quantify over
publisher histories preserving the observations used by the check.
-/
namespace SoraSwap.NativeC10PaymentPrivacy
open NativeC10Controller (History)
open NativeC10Registry (Context Capture)
open NativeC10Disclosure (reconstruct)
open NativeC10Selection (method)
open NativeC10Route (Site)
open NativeC10Single (count)
open Iroha (AccountId AssetKey LedgerEvent)
open NativeC10Routing (Domains)
open NativeC10Privacy (View)
open NativeC10Authority (Invocation)
open NativeC10Gate (project Evidence)
open NativeC10Verification (Public publicInput)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store Call)
open NativeDirect (Row)
open CodeC10HostQueue (Input State Pricing)
open CodeC10Queue (Catalog)
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostFrame (Word)

variable {n : Nat}

open SigningFiles (Bytes)
open CanonicalRequest (Accepted)

variable {i : Invocation} {ctx : Context} {states : Capture} {codes : List Nat} {enc : Encoding}
  {chain : UInt16} {m : Layout n} {d : Domains} {w v : Store} {tr : View n}
  {limit : AssetKey → Nat} {protect : AccountId → Bool} {cs : List Call} {rs : List Row}
  {log : List LedgerEvent} {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {names : CodePublicFrame.Names n} {lit : Literals}
  {r : Run n Word} {xs ys : List (Input n)} {s : State n} {fees : Pricing n}
  {query : Option Catalog} {captures : List (List Site)}

variable {hist : History} {strict : Bool} {call : MultiSigner.Call n} {a : AssetPermit.Approval n}
  {req : Accepted}

open NativeC10Payment (Receipt configured verify)
open NativeC10ControllerPrivacy (Agree)

variable {other : History} {u : Run n Word} {network : Bytes} {attempts : Nat} {p : Public n}
  {data : Evidence}

theorem publisher (ok : CodeC10Registry.Verified files codes)
    (same : ∀ j store, Agree hist other ctx (states j store)) :
    verify files codes table ctx hist states i enc m protect limit strict d w network query fees s
      names lit attempts captures p data tr =
    verify files codes table ctx other states i enc m protect limit strict d w network query fees s
      names lit attempts captures p data tr := by
  unfold verify configured
  rw [NativeC10ControllerPrivacy.decision ok (fun j store => NativeC10EdPublisher.agree (same j store))]

theorem independent (ok : CodeC10Registry.Verified files codes)
    (keep : ∀ j store, Agree hist other ctx (states j store))
    (net : r.d.network = u.d.network) (same : CodeC10HostPrivacy.SamePublic r u xs ys)
    (targets : project enc chain r = project enc chain u) (tries : count r.xs = count u.xs) :
    verify files codes table ctx hist states i enc m protect limit strict d w r.d.network query fees
      s names lit (count r.xs) captures (publicInput r xs) (project enc chain r) tr =
    verify files codes table ctx other states i enc m protect limit strict d w u.d.network query fees
      s names lit (count u.xs) captures (publicInput u ys) (project enc chain u) tr ∧
    NativeC10Deposit.funded m i.caller (ops r) = NativeC10Deposit.funded m i.caller (ops u) := by
  have obs : publicInput r xs = publicInput u ys := by
    simp only [publicInput,same.1,same.2.1,same.2.2]
  rw [obs,targets,tries,net,publisher ok keep]
  exact ⟨rfl,congrArg (NativeC10Deposit.funded m i.caller) (congrArg Public.journal obs)⟩

def display (i : Invocation) (r : Run n Word) (a : AssetPermit.Approval n) :=
  reconstruct i (r.d.users a.ticket.key).account a.ticket.signature.root (r.calls.map method)

theorem recover (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (h : Checked files bundle names lit r) : project enc chain r = display i r a :=
  NativeC10Disclosure.fields receipt.browser h.capture.count

theorem onlyPublic (receipt : Receipt files codes bundle table ctx hist states i enc chain m protect
    limit strict d w v r xs tr captures cs rs log call a req)
    (h : Checked files bundle names lit r) :
    verify files codes table ctx hist states i enc m protect limit strict d w r.d.network query fees
      s names lit (count r.xs) captures (publicInput r xs) (project enc chain r) tr =
    verify files codes table ctx hist states i enc m protect limit strict d w r.d.network query fees
      s names lit 1 captures (publicInput r xs) (display i r a) tr := by
  rw [recover receipt h,count,receipt.browser.one]
  rfl

end SoraSwap.NativeC10PaymentPrivacy
