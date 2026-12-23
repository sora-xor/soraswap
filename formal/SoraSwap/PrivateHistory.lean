/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrivateSelection
import SoraSwap.PrivateRecordPrivacy

/-!
Check the selected material at every browser release, including repeated
releases from one profile. Only the local verdict accompanies the payment
packets. Authenticity of reads and completeness of the timeline are
external obligations. The verdict cannot establish either on its own.
-/
namespace SoraSwap.PrivateHistory

open CredentialBinding (Derive accept binding)
open CredentialReceipt (Input Aligned Matches)
open CredentialReads (Reads)
open PrivateSelection (Material Chosen agrees config)
open PrivateRecordPrivacy (Both)
open SignerTimeline (Population Event)
open SigningFiles (Bytes)
open BrowserSubmission (Delivery)
open SignedCalls (Context)

inductive Observation (p : Population) where
  | browser (k : Nat) (d : Delivery (p.context k)) (a : Material)
  | other (k : Nat) (msg : SignedCalls.Event (p.context k))
  | detached (k : Nat) (call : Protocol.Exchange (DetachedSigning.Projection.digest p.blake))
  | key (k : Nat)
  | password (id : Nat)

variable {p : Population} {derive : Derive} {x : Observation p}
  {xs ys : List (Observation p)}

def event : Observation p → Event p
  | .browser k d _ => .send k (.browser d)
  | .other k msg => .send k (.other msg)
  | .detached k call => .detached k call
  | .key k => .exposeKey k
  | .password id => .exposePassword id

def receipt (derive : Derive) : Observation p → Input
  | .browser k _ a => .browser (p.verification k) a.publicKey
  | .other k msg => .localCheck (binding derive (.send (p := p) k (.other msg)))
  | .detached k call => .localCheck (binding derive (.detached (p := p) k call))
  | .key _ | .password _ => .exposure

def actual (derive : Derive) : Observation p → Prop
  | .browser _ d a => ∃ chain other, Reads derive d chain other (config a)
  | _ => True

def Authentic (derive : Derive) (xs : List (Observation p)) : Prop :=
  ∀ x ∈ xs, actual derive x

def stable : Observation p → Bool
  | .browser _ d a => agrees a d.input.secret
  | _ => true

def Stable (xs : List (Observation p)) : Prop :=
  ∀ k d a, Observation.browser k d a ∈ xs → Chosen a (p.secret k)

def inspect (derive : Derive) (x : Observation p) : Bool :=
  stable x && CredentialReceipt.valid (receipt derive x)

def passed (derive : Derive) (xs : List (Observation p)) := xs.all (inspect derive)

theorem stable_iff : xs.all stable = true ↔ Stable xs := by
  rw [List.all_eq_true]
  constructor
  · intro ok k d a mem
    exact PrivateSelection.source_iff.mp (PrivateSelection.frozen.mp (ok _ mem))
  · intro good x mem
    cases x with
    | browser k d a =>
      exact (PrivateSelection.frozen (d := d)).mpr
        (PrivateSelection.source_iff.mpr (good k d a mem))
    | other | detached | key | password => rfl

theorem aligned (native : Authentic derive xs) (same : Stable xs) :
    Aligned derive (xs.map event) (xs.map (receipt derive)) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    apply Aligned.cons
    · cases x with
      | browser k d a =>
        obtain ⟨_,_,ok⟩ := native _ (List.mem_cons_self ..)
        exact Matches.browser (p := p) (k := k) (d := d) (a := config a) ok
          (PrivateSelection.source_iff.mpr (same k d a (List.mem_cons_self ..)))
      | other k msg => exact .other k msg
      | detached k call => exact .detached k call
      | key k => exact .key k
      | password id => exact .password id
    · exact ih (fun y mem => native y (List.mem_cons_of_mem _ mem))
        (fun k d a mem => same k d a (List.mem_cons_of_mem _ mem))

theorem split_check :
    passed derive xs = (xs.all stable && CredentialReceipt.check (xs.map (receipt derive))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (inspect derive x && passed derive xs) =
      ((stable x && xs.all stable) &&
        (CredentialReceipt.valid (receipt derive x) && CredentialReceipt.check (xs.map (receipt derive))))
    rw [ih,inspect]
    ac_rfl

theorem exact_check (native : Authentic derive xs) :
    passed derive xs = (xs.all stable && accept derive (xs.map event)) := by
  rw [split_check]
  cases eq : xs.all stable with
  | false => rfl
  | true => rw [CredentialReceipt.exact_check (aligned native (stable_iff.mp eq))]

theorem passed_iff (native : Authentic derive xs) :
    passed derive xs = true ↔ Stable xs ∧
      CredentialGuard.Secure CredentialGuard.allUsers (xs.map event) ∧
      CredentialBinding.Bound derive (xs.map event) := by
  rw [exact_check native,Bool.and_eq_true,stable_iff,CredentialBinding.accept_iff]

theorem append : passed derive (xs ++ ys) = (passed derive xs && passed derive ys) :=
  List.all_append

theorem stopped (bad : passed derive xs = false) : passed derive (xs ++ ys) = false := by
  rw [append,bad,Bool.false_and]

theorem before (native : Authentic derive xs) (i : Nat) :
    passed derive (xs.take i) =
      ((xs.take i).all stable && accept derive ((xs.map event).take i)) := by
  rw [exact_check (fun x mem => native x (List.mem_of_mem_take mem)),List.map_take]

def Changed (derive : Derive) (xs : List (Observation p)) : Prop :=
  ∃ k d a seed, Observation.browser k d a ∈ xs ∧ Chosen a seed ∧
    a.publicKey = derive seed ∧ seed ≠ p.secret k

theorem changed_iff (native : Authentic derive xs) :
    xs.all stable = false ↔ Changed derive xs := by
  rw [List.all_eq_false]
  constructor
  · rintro ⟨x,mem,bad⟩
    cases x with
    | browser k d a =>
      obtain ⟨_,_,ok⟩ := native _ mem
      obtain ⟨seed,chosen,verified,diff⟩ := (PrivateSelection.disagreement ok).mp (Bool.eq_false_iff.mpr bad)
      exact ⟨k,d,a,seed,mem,chosen,verified,diff⟩
    | other | detached | key | password => contradiction
  · rintro ⟨k,d,a,seed,mem,chosen,verified,diff⟩
    obtain ⟨_,_,ok⟩ := native _ mem
    exact ⟨_,mem,Bool.eq_false_iff.mp ((PrivateSelection.disagreement ok).mpr
      ⟨seed,chosen,verified,diff⟩)⟩

theorem additional_refusal (native : Authentic derive xs)
    (old : accept derive (xs.map event) = true) : passed derive xs = false ↔ Changed derive xs := by
  rw [exact_check native,old,Bool.and_true,changed_iff native]

/-- Given a protected stream for this browser seed, the corresponding
    native file cannot occur on either view, even across chunk boundaries. -/
theorem no_copy (native : Authentic derive xs) (accepted : passed derive xs = true)
    {k : Nat} {d : Delivery (p.context k)} {a : Material} {raw stream : Bytes}
    (mem : Observation.browser k d a ∈ xs) (file : a.file = some (some raw))
    (safe : Both (p.secret k) stream) :
    PrivateAdmission.read raw = some (p.secret k) ∧
    ¬ List.IsInfix raw stream ∧ ¬ List.IsInfix raw (OutputEscapes.decode stream) := by
  have chosen := (passed_iff native).mp accepted |>.1 k d a mem
  have read := PrivateSelection.file_read chosen file
  exact ⟨read,safe.1 _ read,safe.2 _ read⟩

end SoraSwap.PrivateHistory
