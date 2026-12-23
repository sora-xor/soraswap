/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CredentialReads

/-!
An alternate local input for the credential verdict. For a browser
delivery, compare public key bytes from the two reads. The correspondence
proof is indexed by the original event, so repeated calls and changes of
configuration are handled separately. No collision assumption is needed.
-/
namespace SoraSwap.CredentialReceipt

open CredentialReads (Config Reads Source)
open CredentialBinding (Derive accept binding)
open SigningBoundary (Seed)
open SignerTimeline (Population Event)
open CredentialGuard (Secure allUsers)

inductive Input where
  | browser (expected observed : Seed)
  | localCheck (ok : Bool)
  | exposure

def valid : Input → Bool
  | .browser expected observed => expected == observed
  | .localCheck ok => ok
  | .exposure => false

def check (xs : List Input) := xs.all valid

variable {p : Population} {derive : Derive} {e : Event p} {x : Input}
  {es fs : List (Event p)} {xs ys : List Input}

/-- The verifier sees only the public pair for browser calls. Other
    traffic keeps its existing private check. Neither modeled exposure
    can be represented by a successful check. -/
inductive Matches (derive : Derive) : Event p → Input → Prop
  | browser {k : Nat} {d : BrowserSubmission.Delivery (p.context k)} {chain other : UInt16}
      {a : Config} (read : Reads derive d chain other a) (stable : Source a (p.secret k)) :
      Matches derive (.send k (.browser d)) (.browser (p.verification k) a.publicKey)
  | other (k : Nat) (msg : SignedCalls.Event (p.context k)) :
      Matches derive (.send k (.other msg)) (.localCheck (binding derive (.send (p := p) k (.other msg))))
  | detached (k : Nat) (call : Protocol.Exchange (DetachedSigning.Projection.digest p.blake)) :
      Matches derive (.detached k call) (.localCheck (binding derive (.detached (p := p) k call)))
  | key (k : Nat) : Matches derive (.exposeKey k) .exposure
  | password (id : Nat) : Matches derive (.exposePassword id) .exposure

inductive Aligned (derive : Derive) : List (Event p) → List Input → Prop
  | nil : Aligned derive [] []
  | cons {e : Event p} {x : Input} {es : List (Event p)} {xs : List Input}
      (one : Matches derive e x) (rest : Aligned derive es xs) :
      Aligned derive (e :: es) (x :: xs)

theorem single (aligned : Matches derive e x) : valid x = accept derive [e] := by
  simp only [accept,CredentialGuard.passed,List.all_cons,List.all_nil,Bool.and_true]
  cases aligned with
  | browser read stable =>
    rw [valid,Bool.eq_iff_iff,beq_iff_eq]
    exact (CredentialReads.stable_iff read stable).symm
  | other | detached | key | password => rfl

theorem exact_check (aligned : Aligned derive es xs) : check xs = accept derive es := by
  induction aligned with
  | nil => rfl
  | @cons e x es xs one _ ih =>
    rw [show e :: es = [e] ++ es from rfl,CredentialBinding.append,← ih,← single one]
    rfl

theorem accepted (aligned : Aligned derive es xs) :
    check xs = true ↔ Secure allUsers es ∧ CredentialBinding.Bound derive es := by
  rw [exact_check aligned,CredentialBinding.accept_iff]

theorem sizes (aligned : Aligned derive es xs) : xs.length = es.length := by
  induction aligned with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

theorem append (first : Aligned derive es xs) (next : Aligned derive fs ys) :
    Aligned derive (es ++ fs) (xs ++ ys) := by
  induction first with
  | nil => exact next
  | cons one _ ih => exact .cons one ih

theorem prefix_eq (aligned : Aligned derive es xs) (i : Nat) :
    check (xs.take i) = accept derive (es.take i) := by
  apply exact_check
  induction aligned generalizing i with
  | nil => simp only [List.take_nil]; exact .nil
  | cons one _ ih =>
    cases i with
    | zero => exact .nil
    | succ i => exact .cons one (ih i)

theorem combine : check (xs ++ ys) = (check xs && check ys) :=
  List.all_append

theorem disclosure {q : Population} {other : Derive} {gs : List (Event q)}
    (left : Aligned derive es xs) (right : Aligned other gs ys) :
    check xs = check ys ↔
    ((Secure allUsers es ∧ CredentialBinding.Bound derive es) ↔
      (Secure allUsers gs ∧ CredentialBinding.Bound other gs)) := by
  rw [Bool.eq_iff_iff,accepted left,accepted right]

end SoraSwap.CredentialReceipt
