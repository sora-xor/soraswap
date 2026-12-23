/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DetachedSigning

/-!
Observable result of the two-signature projection. A failure emits no
wire record. A success includes the fields, serialized bytes and headers.
The observation omits local diagnostics, timing and intermediate traffic.
Signature contents and caller-supplied public fields are deliberately visible.
-/
namespace SoraSwap.WireDisclosure
open DetachedSigning DetachedSigning.Projection
open SigningFiles SigningResult.Projection

def replaced := ["transaction_payload_b64","fee_payment","public_key_hex","signature_b64"]

def retained (fields : Submission.Fields) : Submission.Fields :=
  fun name => if name ∈ replaced then none else fields name

def exposed (i : Call) : Visible := {visible i with original := retained i.original}

variable {blake sha blake' sha' : Bytes → Bytes} {json : Submission.Fields → Bytes}
  {tx http tx' http' : RunTool} {i j : Call} {w v : Wire}

/-- Scrubbing both subprocess transcripts preserves even rejection.
The only stdout data retained by the scrubber is a successful 64-byte
signing candidate. Exit status and the kind of failure are retained. -/
theorem scrub (i : Call) :
    submit blake sha json (SigningResult.sanitized tx) (SigningResult.sanitized http) i =
      submit blake sha json tx http i := by
  simp only [submit,RequestSigning.Projection.build,SigningKeys.Projection.sign,
    SigningResult.sign_scrub]

private theorem forget (p : Submission.Parts) :
    retained (Submission.assemble p) = retained p.original := by
  funext name
  unfold retained
  split
  · rfl
  · exact Submission.unchanged p name (by assumption)

private theorem overwrite (p : Submission.Parts) :
    Submission.assemble p = Submission.assemble {p with original := retained p.original} := by
  funext name
  by_cases key : name ∈ replaced
  · simp only [replaced,List.mem_cons,List.not_mem_nil,or_false] at key
    rcases key with rfl | rfl | rfl | rfl <;> rfl
  · rw [Submission.unchanged _ _ key, Submission.unchanged _ _ key]
    exact (ite_eq_right key).symm

/-- Drop all overwritten top-level values before reconstructing the wire.
Nested keys remain inside the corresponding original value. -/
theorem reconstruct (ok : submit blake sha json tx http i = some w) :
    w = publish json (exposed i) (signatures w) := by
  refine (DetachedSigning.reconstruct ok).trans ?_
  unfold publish
  dsimp only [exposed,visible]
  rw [overwrite ⟨i.original,i.payload64,i.fee,_,(signatures w).1⟩]

private theorem readback (ok : submit blake sha json tx http i = some w) :
    retained w.fields = retained i.original ∧
    w.fields "transaction_payload_b64" = some i.payload64 ∧
    w.fields "fee_payment" = some i.fee ∧
    w.fields "public_key_hex" = some (String.ofList (visible i).key) ∧
    w.headers.timestamp = CanonicalRequest.decimal i.timestamp ∧ w.headers.nonce = i.nonce := by
  rw [DetachedSigning.reconstruct ok]
  exact ⟨forget (parts i (signatures w).1),rfl,rfl,rfl,rfl,rfl⟩

/-- Every retained value is recoverable from the success record. -/
theorem successful (left : submit blake sha json tx http i = some w)
    (right : submit blake' sha' json tx' http' j = some v) :
    w = v ↔ exposed i = exposed j ∧ signatures w = signatures v := by
  constructor
  · rintro rfl
    obtain ⟨oi,pi,fi,ki,ti,ni⟩ := readback left
    obtain ⟨oj,pj,fj,kj,tj,nj⟩ := readback right
    have key := congrArg String.toList (Option.some.inj (ki.symm.trans kj))
    simp only [String.toList_ofList] at key
    refine ⟨?_,rfl⟩
    unfold exposed
    rw [Visible.mk.injEq]
    exact ⟨oi.symm.trans oj, Option.some.inj (pi.symm.trans pj),
      Option.some.inj (fi.symm.trans fj),key,
      CanonicalRequest.decimal_inj _ _ (ti.symm.trans tj),ni.symm.trans nj⟩
  · rintro ⟨same,releases⟩
    exact (reconstruct left).trans (by rw [same,releases]; exact (reconstruct right).symm)

/-- The only modeled observation of a rejected call is that no record
was sent. This statement is about the send boundary, not system logs. -/
def observation (i : Call) (result : Option Wire) :=
  result.map fun record => (exposed i, signatures record)

theorem outcome_iff (i j : Call) :
    let x := submit blake sha json tx http i
    let y := submit blake' sha' json tx' http' j
    x = y ↔ observation i x = observation j y := by
  dsimp only
  cases left : submit blake sha json tx http i <;>
    cases right : submit blake' sha' json tx' http' j <;> simp [observation]
  exact successful left right

/-- Across an arbitrary trace of attempts, equal public fields on sent
calls, signature pairs and failure positions are necessary and sufficient
for equal observed results. Each call can use its own tools and hashes. -/
structure Attempt where
  call : Call
  blake : Bytes → Bytes
  sha : Bytes → Bytes
  transaction : RunTool
  request : RunTool

def sent (json : Submission.Fields → Bytes) (x : Attempt) :=
  submit x.blake x.sha json x.transaction x.request x.call

def released (json : Submission.Fields → Bytes) (x : Attempt) :=
  observation x.call (sent json x)

theorem trace_iff (json : Submission.Fields → Bytes) (xs ys : List Attempt) :
    xs.map (sent json) = ys.map (sent json) ↔
      xs.map (released json) = ys.map (released json) := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      simp only [List.map_cons,List.cons.injEq]
      exact and_congr (outcome_iff a.call b.call) (ih ys)

end SoraSwap.WireDisclosure
