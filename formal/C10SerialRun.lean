/- SPDX-License-Identifier: Apache-2.0 -/
import C10SerialGate

namespace SerialRun
open SoraSwap
open MultiSigner (Step events ledger)
open SignerTimeline (Population Event)
open TransactionJournal (Checkpoint advance)
open TransactionOnce (stamp reserve)
open PostedHistory (Batch posted)
open WireList (Capture)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open CodeC10Privacy (Packet Channel)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WireNetwork (taira)
set_option Elab.async false
open SerialGate (Entry Policy commit inspect)

variable {n : Nat} {p : Population} {cfg : Policy} {a b : Entry p n}
  {start mid last : Checkpoint n} {raw out : Bytes} {v u : Capture}
  {pages front rest : List (Entry p n)} {ys xs zs : List Bytes}

def steps (pages : List (Entry p n)) := pages.flatMap Entry.steps

def receipts (pages : List (Entry p n)) := pages.flatMap Entry.receipts

def run (cfg : Policy) (start : Checkpoint n) :
    List (Entry p n) → Option (Checkpoint n × List Bytes)
  | [] => if start.used.Nodup then some (start,[]) else none
  | a :: rest =>
    (commit cfg start a).bind fun (mid,raw) =>
    (run cfg mid rest).bind fun (last,ys) => some (last,raw :: ys)

theorem empty : run cfg start ([] : List (Entry p n)) = some (last,ys) ↔
    start.used.Nodup ∧ start = last ∧ ys = [] := by
  rw [run]
  split <;> simp_all [eq_comm]

theorem cons : run cfg start (a :: rest) = some (last,ys) ↔
    ∃ mid raw zs, commit cfg start a = some (mid,raw) ∧
      run cfg mid rest = some (last,zs) ∧ ys = raw :: zs := by
  rw [run]
  simp only [Option.bind_eq_some_iff,Option.some.injEq,
    Prod.exists,Prod.mk.injEq]
  constructor
  · rintro ⟨mid,x,one,fin,zs,two,rfl,rfl⟩
    exact ⟨mid,x,zs,one,two,rfl⟩
  · rintro ⟨mid,x,zs,one,two,rfl⟩
    exact ⟨mid,x,one,last,zs,two,rfl,rfl⟩

theorem journal (ok : run cfg start pages = some (last,ys)) :
    advance 369 taira start (steps pages) (receipts pages) = some last := by
  induction pages generalizing start ys with
  | nil =>
    obtain ⟨valid,rfl,_⟩ := empty.mp ok
    exact TransactionJournal.empty valid
  | cons a tail ih =>
    obtain ⟨mid,_,zs,one,two,_⟩ := cons.mp ok
    exact TransactionJournal.append (SerialGate.accepted.mp one).2 (ih two)

theorem valid (ok : run cfg start pages = some (last,ys)) : start.used.Nodup :=
  (TransactionOnce.seen (TransactionReceipt.accepted.mp
    (TransactionJournal.accepted.mp (journal ok)).2).2.2).1

theorem append : run cfg start (front ++ rest) = some (last,ys) ↔
    ∃ mid xs zs, run cfg start front = some (mid,xs) ∧ run cfg mid rest = some (last,zs) ∧
      ys = xs ++ zs := by
  induction front generalizing start ys with
  | nil =>
    rw [List.nil_append]
    constructor
    · intro ok
      exact ⟨start,[],ys,empty.mpr ⟨valid ok,rfl,rfl⟩,ok,rfl⟩
    · rintro ⟨mid,xs,zs,head,tail,rfl⟩
      obtain ⟨_,rfl,rfl⟩ := empty.mp head
      exact tail
  | cons a front ih =>
    rw [List.cons_append,cons]
    constructor
    · rintro ⟨mid,x,zs,head,tail,rfl⟩
      obtain ⟨cut,us,vs,left,right,rfl⟩ := ih.mp tail
      exact ⟨cut,x :: us,vs,cons.mpr ⟨mid,x,us,head,left,rfl⟩,right,rfl⟩
    · rintro ⟨cut,xs,zs,left,right,rfl⟩
      obtain ⟨mid,x,us,head,tail,rfl⟩ := cons.mp left
      exact ⟨mid,x,us ++ zs,head,ih.mpr ⟨cut,us,zs,tail,right,rfl⟩,rfl⟩

theorem locate (ok : run cfg start (front ++ a :: rest) = some (last,ys)) :
    ∃ before after xs raw zs, run cfg start front = some (before,xs) ∧
      commit cfg before a = some (after,raw) ∧ run cfg after rest = some (last,zs) ∧
      ys = xs ++ raw :: zs ∧ before.balances = ledger start.balances (steps front) ∧
      before.used = start.used ++ (receipts front).map (stamp PayloadHash.digest) := by
  obtain ⟨before,xs,us,first,left,rfl⟩ := append.mp ok
  obtain ⟨after,raw,zs,one,tail,rfl⟩ := cons.mp left
  have j := journal first
  exact ⟨_,_,_,_,_,first,one,tail,rfl,(TransactionJournal.accepted.mp j).1,
    (TransactionJournal.consumed j).1⟩

theorem length (ok : run cfg start pages = some (last,ys)) : ys.length = pages.length := by
  induction pages generalizing start ys with
  | nil => rw [(empty.mp ok).2.2]; rfl
  | cons a tail ih =>
    obtain ⟨_,_,_,_,pass,rfl⟩ := cons.mp ok
    rw [List.length_cons,List.length_cons,ih pass]

open Lean in
run_elab do
  for name in #[`SerialRun.empty,
      `SerialRun.cons,
      `SerialRun.journal,
      `SerialRun.valid,
      `SerialRun.append,
      `SerialRun.locate,
      `SerialRun.length] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end SerialRun
