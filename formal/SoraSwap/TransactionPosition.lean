/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TransactionJournal

namespace SoraSwap.TransactionPosition
open MultiSigner (Step events ledger)
open SignerTimeline (Population)
open PostedHistory (Batch posted)
open WireList (Capture project verify)
open TransactionOnce (Book stamp)
open TransactionReceipt (Sized admitReceipts)
open RequestSigning.Projection (Network)
open TransactionJournal (Checkpoint advance)
open CanonicalRequest (Request)
open SignatureEncoding (encode)
open DetachedSigning.Projection (digest)

variable {n : Nat} {p : Population} {chain : UInt16} {net : Network}
  {xs ys : List (Step p n)} {vs us : List Capture} {v u : Capture}
  {start mid last : Checkpoint n} {k l : Nat} {s : Ledger.State n}
variable {b a : Batch n} {i j : Nat} {q r : Request}

theorem index (pass : advance chain net start xs vs = some last)
    (hit : vs[k]? = some v) :
    last.used[start.used.length + k]? = some (stamp PayloadHash.digest v) := by
  rw [(TransactionJournal.consumed pass).1,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_map,hit]
  rfl

theorem exactKey (pass : advance chain net start xs vs = some last)
    (slot : (posted start.balances xs)[k]? = some b) (tag : b.tag = some (i,q))
    (hit : vs[k]? = some v) :
    stamp PayloadHash.digest v =
      (encode (p.verification i).val,digest p.blake v.frame.payload) := by
  have verified := (TransactionJournal.accepted.mp pass).2
  obtain ⟨c,j,r,_,whereAt,marked,_,eq,_⟩ := TransactionReceipt.verified verified hit
  cases Option.some.inj (whereAt.symm.trans slot)
  cases Prod.mk.inj (Option.some.inj (marked.symm.trans tag)) |>.1
  have agreed := TransactionReceipt.exactDigest.mp
    (TransactionReceipt.accepted.mp verified).2.1 v (List.mem_of_getElem? hit)
  exact eq.trans (Prod.ext rfl agreed.symm)

theorem atMostOnce (pass : advance chain net start xs vs = some last)
    (left : (posted start.balances xs)[k]? = some b) (first : b.tag = some (i,q))
    (right : (posted start.balances xs)[l]? = some a) (second : a.tag = some (j,r))
    (one : vs[k]? = some v) (two : vs[l]? = some u)
    (aliasKey : p.verification i = p.verification j)
    (same : digest p.blake v.frame.payload = digest p.blake u.frame.payload) : k = l := by
  refine TransactionBatch.unique (TransactionJournal.accepted.mp pass).2
    (TransactionJournal.checked pass) one two ?_
  rw [exactKey pass left first one,exactKey pass right second two,aliasKey,same]

theorem separate (before : advance chain net start xs vs = some mid)
    (after : advance chain net mid ys us = some last)
    (left : (posted start.balances xs)[k]? = some b) (first : b.tag = some (i,q))
    (right : (posted mid.balances ys)[l]? = some a) (second : a.tag = some (j,r))
    (one : vs[k]? = some v) (two : us[l]? = some u)
    (aliasKey : p.verification i = p.verification j) :
    digest p.blake v.frame.payload ≠ digest p.blake u.frame.payload := by
  intro same
  apply (TransactionJournal.paidOnce before after
    (List.mem_of_getElem? one) (List.mem_of_getElem? two)).1
  rw [exactKey before left first one,exactKey after right second two,aliasKey,same]

theorem payment (pass : advance chain net start xs vs = some last)
    (slot : (posted start.balances xs)[k]? = some b) :
    ∃ v i q, vs[k]? = some v ∧ b.tag = some (i,q) ∧
      last.used[start.used.length + k]? =
        some (encode (p.verification i).val,digest p.blake v.frame.payload) ∧
      (encode (p.verification i).val,digest p.blake v.frame.payload) ∉ start.used := by
  obtain ⟨v,hit,ok⟩ := WireList.atIndex (TransactionJournal.checked pass) slot
  obtain ⟨i,q,tag,_⟩ := WireList.item_iff.mp ok
  refine ⟨v,i,q,hit,tag,?_⟩
  rw [← exactKey pass slot tag hit]
  exact ⟨index pass hit,(TransactionJournal.fresh pass (List.mem_of_getElem? hit)).1⟩

end SoraSwap.TransactionPosition
