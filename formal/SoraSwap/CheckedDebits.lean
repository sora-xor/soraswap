/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.FragmentJournal

/-! Reconcile debits against exact send records. A matching digest is
insufficient. A positive untagged debit or a missing record fails the
check for that account and asset. The test does not consume a permit. -/
namespace SoraSwap.CheckedDebits
open AssetAccess AssetTrace SignedHistory
open CanonicalRequest (Accepted Request)
open SignedCalls (Context Sent)
open SignerJournal (Inputs)
open FragmentJournal (fields Protected)
open CurlRelease.Projection (codecs)
open Ledger (State Asset)
open Privacy (Bytes)

variable {c : Context} {a : Inputs c} {ch : Channel c} {n : Nat}
  {r : Accepted} {row : Row n} {state : State n} {xs : List (Call n)}
  {entries : List Entry} {asset : Asset} {i : Fin n} {run : Sent c}

def same (r q : Request) :=
  decide (r.network = q.network ∧ r.method = q.method ∧ r.path = q.path ∧
    r.pairs = q.pairs ∧ r.body = q.body ∧ r.timestamp = q.timestamp ∧ r.nonce = q.nonce)

theorem same_iff (r q : Request) : same r q = true ↔ r = q := by
  cases r; cases q; simp [same]

def screened (a : Inputs c) (s : Sent c) :=
  (fields a s).all (FragmentGuard.check (codecs a.codecs) (SignerWire.credentials s.call.secret))

def matched (a : Inputs c) (ch : Channel c) (row : Row n) :=
  match row.tag with
  | none => false
  | some req => ch.events.any fun event => match event with
    | .call s => same req.val s.req && screened a s
    | .other _ => false

def accept (a : Inputs c) (ch : Channel c) (asset : Asset) (i : Fin n)
    (state : State n) (xs : List (Call n)) :=
  (log state xs).all fun item => movement true asset i item == 0 || matched a ch item

theorem witness : matched a ch row = true ↔
    ∃ req, row.tag = some req ∧ ∃ s : Sent c, SignedCalls.Event.call s ∈ ch.events ∧
      req.val = s.req ∧ screened a s = true := by
  cases h : row.tag with
  | none => simp [matched,h]
  | some req =>
    rw [matched,h]
    simp only [List.any_eq_true,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨e,m,ok⟩
      cases e with
      | other => contradiction
      | call s =>
        obtain ⟨eq,clean⟩ := Bool.and_eq_true_iff.mp ok
        exact ⟨s,m,(same_iff ..).mp eq,clean⟩
    · rintro ⟨s,m,eq,clean⟩
      exact ⟨_,m,Bool.and_eq_true_iff.mpr ⟨(same_iff ..).mpr eq,clean⟩⟩

theorem protectedSend (screen : screened a run = true) (eq : r.val = run.req) :
    SignerJournal.Private a run r ∧
    ∀ b ∈ fields a run, ∀ part, List.IsInfix part b →
      SignerWire.Safe a.codecs run.call.secret c.sk part := by
  have every := List.all_eq_true.mp screen
  have safe : ∀ b ∈ fields a run, ∀ part, List.IsInfix part b →
      SignerWire.Safe a.codecs run.call.secret c.sk part :=
    fun b m _ h => FragmentGuard.signer (SignerWire.direct run.secret) (every b m) h
  have full := fun b m => safe b m b (List.infix_refl b)
  obtain ⟨_,_,_,_,_,_,_,link⟩ := DetachedSigning.linked run.ok
  refine ⟨⟨eq,?_,full _ (by simp [fields]),full _ (by simp [fields]),?_,?_⟩,safe⟩
  · rw [eq]
    exact link.serialized
  · rw [eq]
    exact full run.wire.body (by simp [fields])
  · intro b m
    exact full b (by simp [fields,m])

theorem origin (found : matched a ch row = true)
    (route : ∀ req, row.tag = some req → Routed ch row.entry req) :
    ∃ req, row.tag = some req ∧ Protected a ch row.entry req := by
  obtain ⟨req,tag,s,m,eq,ok⟩ := witness.mp found
  obtain ⟨privateRun,fragments⟩ := protectedSend ok eq
  refine ⟨req,tag,?_,s,m,privateRun,fragments⟩
  obtain ⟨_,_,_,address,moduleName,method,_,actor,contract,entry,lookup,name⟩ := route req tag
  obtain ⟨sig,proof⟩ := s.evidence
  obtain ⟨_,_,_,_,_,_,_,link⟩ := DetachedSigning.linked s.ok
  rw [eq] at actor contract entry
  refine ⟨s,m,privateRun,Option.some.inj (proof.authority.symm.trans actor),?_,?_,
    sig,address,moduleName,method,proof,?_,?_,lookup,name⟩
  · rw [proof.body,link.original _ (by decide)] at actor
    exact actor
  · rw [eq,proof.body,link.original _ (by decide)]
  · rw [proof.body,link.original _ (by decide)] at contract
    exact contract
  · rw [proof.body,link.original _ (by decide)] at entry
    exact entry

theorem passes :
    accept a ch asset i state xs = true ↔
      ∀ r ∈ log state xs, 0 < movement true asset i r → matched a ch r = true := by
  simp only [accept,List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
  constructor
  · exact fun h r mem pos => (h r mem).resolve_left (Nat.ne_of_gt pos)
  · intro ok r mem
    by_cases zero : movement true asset i r = 0
    · exact .inl zero
    · exact .inr (ok r mem (Nat.pos_of_ne_zero zero))

theorem untagged {rows : List (Row n)} :
    amount false true asset i rows = 0 ↔
      ∀ row ∈ rows, 0 < movement true asset i row → row.tag.isSome = true := by
  induction rows with
  | nil => simp [amount]
  | cons x xs ih =>
    have eq : amount false true asset i (x :: xs) =
        (if x.tag.isSome = false then movement true asset i x else 0) +
        amount false true asset i xs := by simp [amount]
    rw [eq,Nat.add_eq_zero_iff,ih]
    simp only [List.mem_cons,or_imp,forall_and,forall_eq]
    cases x.tag.isSome <;> simp

theorem covered (ok : accept a ch asset i state xs = true) :
    amount false true asset i (log state xs) = 0 := by
  apply untagged.mpr
  intro item mem pos
  obtain ⟨req,tag,_⟩ := witness.mp (passes.mp ok item mem pos)
  simp [tag]

def Checked (entries : List Entry) : Prop :=
  ∀ {n c} (a : Inputs c) (ch : Channel c) (asset : Asset) (i : Fin n)
    (state : State n) (xs : List (Call n)),
    Mapped entries (xs.map Call.inv) → Tagged ch xs → accept a ch asset i state xs = true →
    amount false true asset i (log state xs) = 0 ∧
    (execute state (xs.map Call.inv)).balance asset i + amount true true asset i (log state xs) =
      state.balance asset i + amount true false asset i (log state xs) +
        amount false false asset i (log state xs) ∧
    ∀ before row after, log state xs = before ++ row :: after → 0 < movement true asset i row →
      Occurrence state xs before row after ∧ Attributed entries row.entry row.op ∧
      ∃ req, row.tag = some req ∧ Protected a ch row.entry req

theorem verified (pass : approved entries = true) : Checked entries := by
  intro n c a ch asset i s xs mapped tagged ok
  have none := covered ok
  refine ⟨none,?_,?_⟩
  · simpa only [none,Nat.add_zero] using balances s xs asset i
  intro before row after pos debit
  have seen : row ∈ log s xs := by simp [pos]
  have atRow := occurrence pos
  refine ⟨atRow,(recorded pass mapped tagged seen).1,origin (passes.mp ok row seen debit) ?_⟩
  intro req tag
  obtain ⟨prior,x,later,_,_,_,_,_,eq,t,e,_⟩ := atRow
  rw [e]
  exact tagged x (by simp [eq]) req (t.symm.trans tag)

theorem complete (pass : approved entries = true) (mapped : Mapped entries (xs.map Call.inv))
    (tagged : Tagged ch xs) (screen : FragmentJournal.audit a ch = true)
    (intact : ¬ ch.world.exposedKey ch.key)
    (distinct : ∀ row ∈ log state xs, ∀ req, row.tag = some req → ¬ Collision ch req) :
    accept a ch asset i state xs = true ↔ amount false true asset i (log state xs) = 0 := by
  refine ⟨covered,?_⟩
  intro zero
  apply passes.mpr
  intro item mem debit
  obtain ⟨req,tag⟩ := Option.isSome_iff_exists.mp (untagged.mp zero item mem debit)
  obtain ⟨before,after,eq⟩ := List.append_of_mem mem
  obtain ⟨_,_,why⟩ :=
    (FragmentJournal.verified pass a ch state xs mapped tagged screen).2.1 before item after eq
  obtain ⟨_,s,m,privateRun,_⟩ :=
    ((why req tag).resolve_left intact).resolve_left (distinct item mem req tag)
  exact witness.mpr ⟨req,tag,s,m,privateRun.1,
    List.all_eq_true.mpr (FragmentJournal.audited.mp screen s m)⟩

end SoraSwap.CheckedDebits
