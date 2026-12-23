/- SPDX-License-Identifier: Apache-2.0 -/
import C10ExportPath
import SoraSwap.ExportProof

/-! Private reader composition. Reject the transport before consulting
the wallet. Then reuse the atomic consume-before-disclose operation.
Admission cannot override the operator's pin or the enrolled reader. -/
namespace ExportServer
open SoraSwap
open ExportRecord (Record)
open ExportProof (Witness install binding)
open ExportGate (Policy Envelope Accepted receive)
open GrantRecord (Env Tx)
open SignerTimeline (Population)
open PurposeRelease (Server)
open PurposeContract (Data)
open EventPrivacy (Amounts)
open StatementCommit (Store insert)
open StatementAuthority (Attempt)

structure Service (pop : Population) (n : Nat) where
  policy : Policy
  env : Env n
  data : Data pop n
  pages : Witness
  jobs : List (Tx n)
  server : Server n

variable {pop : Population} {n : Nat}

def context (a : Service pop n) (r : Record) := {a.env with clock := r.clock}

def inputs (a : Service pop n) (r : Record) := install a.data r a.pages

def valid (a : Service pop n) (r : Record) :=
  decide (a.data.pin = r.cut.pin) &&
  a.server.book.all (fun x => decide (x.reader.key ≠ a.policy.key)) &&
  decide (a.policy.key ∉ GrantOwner.signers a.data) &&
  ExportPath.check (context a r) a.jobs r.paths && binding r.events

def prepare (a : Service pop n) (e : Envelope) := (receive a.policy e).filter (valid a)

def serve (a : Service pop n) (e : Envelope) (s : Store) (request : Attempt) :=
  match prepare a e with
  | none => (s,none)
  | some r => GrantServer.atomic (context a r) (inputs a r) a.jobs a.server s request

structure Ready (a : Service pop n) (e : Envelope) (r : Record) : Prop where
  accepted : Accepted a.policy e r
  pin : a.data.pin = r.cut.pin
  separate : ∀ x ∈ a.server.book, x.reader.key ≠ a.policy.key
  transactions : a.policy.key ∉ GrantOwner.signers a.data
  paths : ExportPath.check (context a r) a.jobs r.paths = true
  events : binding r.events = true

variable {a : Service pop n} {e : Envelope} {s t : Store} {request : Attempt}
  {q : Amounts} {r : Record}

theorem prepared : prepare a e = some r ↔ Ready a e r := by
  simp only [prepare,Option.filter_eq_some_iff,ExportGate.accepted,valid,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true]
  exact ⟨fun ⟨h,⟨⟨⟨i,j⟩,k⟩,l⟩,m⟩ => ⟨h,i,j,k,l,m⟩,fun h =>
    ⟨h.accepted,⟨⟨⟨h.pin,h.separate⟩,h.transactions⟩,h.paths⟩,h.events⟩⟩

theorem denied (bad : ∀ x, ¬ Ready a e x) : serve a e s request = (s,none) := by
  unfold serve
  cases h : prepare a e with
  | none => rfl
  | some x => exact (bad x (prepared.mp h)).elim

theorem rejected (bad : receive a.policy e = none) : serve a e s request = (s,none) := by
  simp [serve,prepare,bad]

theorem result (h : Ready a e r) :
    serve a e s request = GrantServer.atomic (context a r) (inputs a r) a.jobs a.server s request := by
  simp only [serve,prepared.mpr h]

theorem selected (ok : (serve a e s request).2 = some q) :
    ∃ x, Ready a e x ∧
      (GrantServer.atomic (context a x) (inputs a x) a.jobs a.server s request).2 = some q := by
  unfold serve at ok
  cases h : prepare a e with
  | none => rw [h] at ok; contradiction
  | some x => rw [h] at ok; exact ⟨x,prepared.mp h,ok⟩

theorem retained : PurposeRevocation.Extends s (serve a e s request).1 := by
  unfold serve
  cases prepare a e with
  | none => exact fun _ h => h
  | some _ => exact GrantServer.retained

theorem blocked (spent : s request.request.nonce = true) : serve a e s request = (s,none) := by
  unfold serve
  cases prepare a e with
  | none => rfl
  | some _ => simp only [GrantServer.atomic,StatementCommit.blocked spent]; rfl

theorem reserved (ok : (serve a e s request).2 = some q) :
    s request.request.nonce = false ∧ (serve a e s request).1 = insert s request.request.nonce := by
  obtain ⟨x,h,reply⟩ := selected ok
  rw [result h]
  exact ⟨(GrantPrivacy.winner reply).1,(GrantPrivacy.winner reply).2.1⟩

theorem once {p : Population} {m : Nat} {b : Service p m} {other : Envelope} {next : Attempt}
    (ok : (serve a e s request).2 = some q)
    (later : PurposeRevocation.Extends (serve a e s request).1 t)
    (same : next.request.nonce = request.request.nonce) : serve b other t next = (t,none) := by
  apply blocked
  apply later
  rw [(reserved ok).2,same]
  simp [StatementCommit.insert]

theorem ignored (a : Service pop n) (old : QuantityCoverage.Evidence)
    (clock : LifeClock.Capture) (d : PurposeHost.Directory) :
    serve {a with env := {a.env with clock := clock}, data := {a.data with e := old, directory := d}} e s request = serve a e s request := by
  unfold serve
  change (match prepare a e with
    | none => (s,none)
    | some x => GrantServer.atomic (context a x) {(inputs a x) with directory := d}
        a.jobs a.server s request) = _
  cases prepare a e <;> rfl

end ExportServer

open Lean in
run_elab do
  for name in #[
      `ExportServer.prepared,
      `ExportServer.denied,
      `ExportServer.rejected,
      `ExportServer.result,
      `ExportServer.selected,
      `ExportServer.retained,
      `ExportServer.blocked,
      `ExportServer.reserved,
      `ExportServer.once,
      `ExportServer.ignored] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected axiom {ax} in {name}"
