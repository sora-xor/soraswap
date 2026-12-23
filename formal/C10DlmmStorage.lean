/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmCredentials
import SoraSwap.CodeC10DlmmWitness
import SoraSwap.CodeC10DlmmSlotChecks

/-! Require storage evidence for each LP edit in the very history whose
receipt bytes and user credentials were screened for publication. -/
namespace DlmmStorage
open SoraSwap
open NativeC10WriterHistory (Linked Published)
open NativeC10WriterStream (Secured)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step events ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open CodeC10ReturnAccess (Source)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open CodeC10IntervalOutput (Hidden)
open WriterCredentials (outputs Confidential)
open NativeC10DlmmRead (readAll)
open NativeC10DlmmReceipt (Settlement)
open LiquidityPosted (Manager State Ready)
open CodeC10DlmmWitness (Evidence Frame History trusted project replay screen privateBytes)
open DlmmCredentials (Private)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {sources : List Source} {c : Manager n} {s : State n} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)}

variable {raw : Bytes} {extra : List String} {db : StatePoint.Store} {fs : List Frame}
  {root : StateRoot.Word} {es : List Evidence}

def check (c : Manager n) (s : State n) (bs : List (Batch n)) (rows : List Row)
    (sources : List Source) (root : StateRoot.Word) (es : List Evidence) :=
  (readAll bs rows sources).any fun os =>
    replay c s root es (rows.map Row.codec) os

def release (enc : Encoding) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet)
    (c : Manager n) (s : State n) (bs : List (Batch n)) (rows : List Row) (sources : List Source)
    (order : List (Option Channel)) (extra : List String)
    (root : StateRoot.Word) (es : List Evidence) :=
  (DlmmCredentials.release enc steps forms secrets idle texts ps c s bs rows sources order extra).filter
    fun bytes => check c s bs rows sources root es && (outputs bytes ps order).all (screen es)

theorem accepted :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra root es = some raw ↔
    DlmmCredentials.release enc steps forms secrets idle texts ps c s bs rows sources order extra =
      some raw ∧
    check c s bs rows sources root es = true ∧
    ∀ b ∈ outputs raw ps order, screen es b = true := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true,List.all_eq_true]

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s.ledger w v steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs)
    (ok : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain m
      protect strict network p s.ledger w v steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    ∃ z rs os, NativeC10DlmmRead.replay c s bs rows sources = some (z,rs) ∧
      z.ledger = ledger s.ledger steps ∧ Settlement c s z bs rows sources rs raw ∧
      readAll bs rows sources = some os ∧ History c s db fs (rows.map Row.codec) os rs z ∧
      (∀ b ∈ outputs raw ps order,
        Confidential p (events steps) forms secrets idle texts rows b ∧ Private rows rs raw b extra ∧
        ∀ f ∈ fs, ∀ pair, f.2 = some pair →
          Hidden (privateBytes pair.prior) b ∧ Hidden (privateBytes pair.after) b) := by
  obtain ⟨creds,state,safe⟩ := accepted.mp ok
  obtain ⟨funded,printed,z,rs,run,closing,settled,privateOut⟩ :=
    DlmmCredentials.secured history ready creds
  simp only [check,Option.any_eq_true] at state
  obtain ⟨os,read,test⟩ := state
  have seen := run
  rw [NativeC10DlmmRead.replay,read,Option.bind_some] at seen
  have origin := CodeC10DlmmWitness.origins settled.amounts.actual
  rw [← (NativeC10DlmmRead.length read).2.2] at origin
  refine ⟨funded,printed,z,rs,os,run,closing,settled,read,
    CodeC10DlmmWitness.history ready trust origin seen test,?_⟩
  intro b hit
  exact ⟨(privateOut b hit).1,(privateOut b hit).2,fun f mem _ present =>
    CodeC10DlmmWitness.protectedBytes (safe b hit) (List.mem_map_of_mem mem) present⟩

/-- Restore the observation at this index from the aligned native inputs. -/
theorem observed {os : List (DlmmVerify.Observation n)} {i : Nat}
    {o : DlmmVerify.Observation n}
    (read : readAll bs rows sources = some os) (atIndex : os[i]? = some o) :
    ∃ b a src, bs[i]? = some b ∧ rows[i]? = some a ∧ sources[i]? = some src ∧
      NativeC10DlmmRead.readOne b a src = some o := by
  induction bs generalizing rows sources os i with
  | nil =>
    cases rows <;> cases sources <;> simp [readAll] at read
    subst os
    simp at atIndex
  | cons b bs ih =>
    cases rows with
    | nil => cases sources <;> contradiction
    | cons row rows =>
      cases sources with
      | nil => contradiction
      | cons src sources =>
        simp only [readAll,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at read
        obtain ⟨h,first,tail,more,rfl⟩ := read
        cases i with
        | zero =>
          cases Option.some.inj atIndex
          exact ⟨b,row,src,rfl,rfl,rfl,first⟩
        | succ i => exact ih more atIndex

theorem indexed {z : State n} {os : List (DlmmVerify.Observation n)}
    {rs : List (DlmmReturn.Notice n)} {r : DlmmReturn.Notice n} {i : Nat}
    (settled : Settlement c s z bs rows sources rs raw)
    (read : readAll bs rows sources = some os)
    (checked : History c s db fs (rows.map Row.codec) os rs z)
    (hit : rs[i]? = some r) :
    ∃ row src a b w f o x, rows[i]? = some row ∧ Secured row r.ticket raw ∧
      (db :: fs.map Prod.fst)[i]? = some w ∧ fs[i]? = some f ∧ os[i]? = some o ∧
      bs[i]? = some (PostedHistory.batch x) ∧ sources[i]? = some src ∧
      NativeC10DlmmRead.readOne (PostedHistory.batch x) row src = some o ∧
      NativeC10DlmmRead.policy n row = some o.policy ∧
      DlmmPayment.Paid o.policy c a b x r ∧
      CodeC10DlmmHolding.Linked row.codec o.policy c a b x r w f.1 f.2 := by
  obtain ⟨a,b,w,f,k,o,x,prev,frame,codec,obs,post,_,pay,tied⟩ :=
    CodeC10DlmmWitness.indexed checked hit
  obtain ⟨_,_,_,row,_,_,atRow,_,_,safe,_⟩ := settled.each i r hit
  rw [List.getElem?_map,atRow,Option.map_some] at codec
  cases Option.some.inj codec
  obtain ⟨batch,other,src,atBatch,atOther,atSource,restore⟩ := observed read obs
  cases Option.some.inj (atRow.symm.trans atOther)
  obtain ⟨policy,posted,_⟩ := NativeC10DlmmRead.observed restore
  rw [← posted,post] at atBatch restore
  exact ⟨row,src,a,b,w,f,o,x,atRow,safe,prev,frame,obs,atBatch,atSource,restore,policy,pay,tied⟩

theorem rejected
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s.ledger w v steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs) (wrong : fs.length ≠ rows.length) :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) = none := by
  cases h : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,_,_,_,_,_,_,run,_⟩ := secured history ready trust h
    obtain ⟨left,right,_⟩ := CodeC10DlmmWitness.shape run
    rw [List.length_map] at right
    exact (wrong (left.trans right.symm)).elim


theorem withheld {b bytes : Bytes} {e : Evidence} {pair : CodeC10DlmmHolding.Pair}
    (proposed : DlmmCredentials.release enc steps forms secrets idle texts ps c s bs rows sources
      order extra = some raw)
    (out : b ∈ outputs raw ps order) (frame : e ∈ es) (hit : e.2 = some pair)
    (sensitive : bytes ∈ privateBytes pair.prior ∨ bytes ∈ privateBytes pair.after)
    (echo : List.IsInfix bytes b) :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra root es = none := by
  cases h : release enc steps forms secrets idle texts ps c s bs rows sources order extra root es with
  | none => rfl
  | some data =>
    obtain ⟨seen,_,clean⟩ := accepted.mp h
    cases Option.some.inj (proposed.symm.trans seen)
    obtain ⟨left,right⟩ := CodeC10DlmmWitness.protectedBytes (clean b out) frame hit
    have same : List.IsInfix b b := ⟨[],[],by simp⟩
    rcases sensitive with old|next
    · exact (left bytes old b same b b .literal same echo).elim
    · exact (right bytes next b same b b .literal same echo).elim

open CodeC10DlmmSlotChecks (address name path db point good bad expected)
open LiquidityPostedExamples (manager start funded policy bin unit)
open StatePrincipals (codec custody)

/- Exercise the storage comparison separately from receipt acceptance.
Use distinct credits and debts on the two sides of the synthetic book. -/
set_option maxRecDepth 16384 in
set_option maxHeartbeats 3000000 in
theorem compareExample :
    let testManager := {manager with pool := {manager.pool with poolAddress := address}}
    let resolve := fun (i : Fin 3) => {policy.resolve with
      account := fun a => if a = custody then some i else none}
    let testPolicy := fun i => {policy with resolve := resolve i}
    let bins := fun (_ : Int) (base : Bool) =>
      if base then {bin 0 with positions := [⟨6 * unit,12,34⟩]}
      else {bin 0 with positions := [⟨6 * unit,56,78⟩]}
    let closing := {funded with now := {funded.now with inventory := bins}}
    let attempt := fun i data => CodeC10DlmmHolding.compare codec (testPolicy i) testManager start
      closing name (StatePoint.commitment none) (StatePoint.commitment (CodeC10DlmmSlotChecks.db data))
      ⟨StateOpening.prove path none,point data⟩
    attempt 0 good = true ∧ attempt 1 good = false ∧ attempt 0 bad = false := by
  simp only [CodeC10DlmmHolding.compare,CodeC10DlmmSlotChecks.empty,
    CodeC10DlmmSlotChecks.valid.2,CodeC10DlmmSlotChecks.wrongType.2,Option.any_some]
  decide +kernel

open Lean in
run_elab do
  for name in #[`DlmmStorage.accepted, `DlmmStorage.secured,
      `DlmmStorage.observed, `DlmmStorage.indexed, `DlmmStorage.rejected, `DlmmStorage.withheld,
      `DlmmStorage.compareExample] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmStorage
