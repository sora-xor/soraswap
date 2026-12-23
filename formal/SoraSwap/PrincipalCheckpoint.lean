/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PrincipalTotals
import SoraSwap.TransactionPosition

/-! Advance the ledger, used transaction stamps and unspent request
tickets together. Both checks see precisely the same committed batches.
The caller must retain the whole checkpoint between intervals. -/
namespace SoraSwap.PrincipalCheckpoint
open MultiSigner (Call Step ledger invocations)
open SignerTimeline (Population)
open PostedHistory (Batch batch posted)
open PrincipalLimits (Ticket identity cost limit)
open WireList (Capture)
open RequestSigning.Projection (Network)
open CanonicalRequest (Request)
open DetachedSigning.Projection (digest)
open SignatureEncoding (encode)

structure Checkpoint (n : Nat) where
  native : TransactionJournal.Checkpoint n
  tickets : List (Ticket n)

variable {n : Nat} {p : Population} {chain : UInt16} {net : Network}
  {start mid last : Checkpoint n} {xs ys front back : List (Step p n)}
  {vs us : List Capture} {v u : Capture} {x : Call n} {s : Ledger.State n}
  {i j k l : Nat} {b a : Batch n} {q r : Request}

def advance (chain : UInt16) (net : Network) (start : Checkpoint n)
    (xs : List (Step p n)) (vs : List Capture) :=
  (TransactionJournal.advance chain net start.native xs vs).bind fun next =>
    (PrincipalLimits.run p.verification start.tickets (posted start.native.balances xs)).map
      (Checkpoint.mk next)

theorem accepted : advance chain net start xs vs = some last ↔
    TransactionJournal.advance chain net start.native xs vs = some last.native ∧
    PrincipalLimits.run p.verification start.tickets (posted start.native.balances xs) =
      some last.tickets := by
  simp only [advance,Option.bind_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨next,ok,unused,pass,rfl⟩
    exact ⟨ok,pass⟩
  · rintro ⟨ok,pass⟩
    exact ⟨_,ok,_,pass,rfl⟩

theorem balances (pass : advance chain net start xs vs = some last) :
    last.native.balances = ledger start.native.balances xs :=
  (TransactionJournal.accepted.mp (accepted.mp pass).1).1

theorem totals (pass : advance chain net start xs vs = some last) :
    PrincipalTotals.Totals start.tickets last.tickets start.native.balances xs :=
  PrincipalTotals.exactTotals (accepted.mp pass).2

theorem accounts (pass : advance chain net start xs vs = some last) :
    (Ledger.Backed start.native.balances → Ledger.Backed last.native.balances) ∧
    (∀ asset, AssetHistory.Reconciled asset start.native.balances last.native.balances
      (AssetHistory.journal start.native.balances (invocations xs))) ∧
    last.tickets = start.tickets.filter
      (TicketLedger.available p.verification (posted start.native.balances xs)) ∧
    PrincipalTotals.Totals start.tickets last.tickets start.native.balances xs := by
  rw [balances pass]
  exact ⟨fun h => AssetTrace.backed h _,AssetHistory.history _ _,
    TicketLedger.stable (accepted.mp pass).2,totals pass⟩

theorem count (pass : advance chain net start xs vs = some last) :
    last.native.used.length = start.native.used.length + (posted start.native.balances xs).length ∧
    start.tickets.length = (posted start.native.balances xs).length + last.tickets.length := by
  obtain ⟨lines,ok,_⟩ := totals pass
  refine ⟨TransactionJournal.count (accepted.mp pass).1,?_⟩
  rw [ok.2.1.length_eq,List.length_append,← ok.1,List.length_map,List.length_map]

theorem append (first : advance chain net start xs vs = some mid)
    (second : advance chain net mid ys us = some last) :
    advance chain net start (xs ++ ys) (vs ++ us) = some last := by
  refine accepted.mpr ⟨TransactionJournal.append (accepted.mp first).1 (accepted.mp second).1,?_⟩
  rw [PostedHistory.append,← balances first,TicketLedger.split]
  exact ⟨_,(accepted.mp first).2,(accepted.mp second).2⟩

/-- A split of the observations must use the number of successful
nonempty batches in the prefix, including when some attempts failed. -/
theorem joined (len : (posted start.native.balances xs).length = vs.length) :
    advance chain net start (xs ++ ys) (vs ++ us) = some last ↔
      ∃ mid, advance chain net start xs vs = some mid ∧ advance chain net mid ys us = some last := by
  refine ⟨?_,fun ⟨_,one,two⟩ => append one two⟩
  intro pass
  obtain ⟨native,book⟩ := accepted.mp pass
  obtain ⟨eq,ok⟩ := TransactionJournal.accepted.mp native
  rw [SharedSeries.ledger_append] at eq
  rw [PostedHistory.append,TransactionBatch.joined len,Option.bind_eq_some_iff] at ok
  rw [PostedHistory.append,TicketLedger.split] at book
  obtain ⟨used,head,tail⟩ := ok
  obtain ⟨unused,first,second⟩ := book
  exact ⟨⟨⟨ledger start.native.balances xs,used⟩,unused⟩,
    accepted.mpr ⟨TransactionJournal.accepted.mpr ⟨rfl,head⟩,first⟩,
    accepted.mpr ⟨TransactionJournal.accepted.mpr ⟨eq,tail⟩,second⟩⟩

theorem cut (pass : advance chain net start (xs ++ ys) vs = some last) :
    let k := (posted start.native.balances xs).length
    ∃ mid, advance chain net start xs (vs.take k) = some mid ∧
      advance chain net mid ys (vs.drop k) = some last := by
  have len := WireList.length (TransactionJournal.checked (accepted.mp pass).1)
  rw [PostedHistory.append,List.length_append] at len
  apply (joined (by rw [List.length_take,Nat.min_eq_left (by omega)])).mp
  rw [List.take_append_drop]
  exact pass

theorem stale (hit : v ∈ vs)
    (old : TransactionOnce.stamp PayloadHash.digest v ∈ start.native.used) :
    advance chain net start xs vs = none := by
  rw [advance,TransactionJournal.refuse hit old]
  rfl

theorem ticket (pass : advance chain net start xs vs = some last)
    (hit : b ∈ posted start.native.balances xs) :
    ∃ t ∈ start.tickets, SharedCheck.request p.verification b = some (identity t) ∧
      (∀ bucket, cost bucket b.ops ≤ limit t bucket) ∧
      ∀ other ∈ last.tickets, identity other ≠ identity t := by
  obtain ⟨lines,account,_⟩ := totals pass
  have found := hit
  rw [← account.1] at found
  obtain ⟨⟨t,op⟩,mem,rfl⟩ := List.mem_map.mp found
  obtain ⟨matched,bound⟩ := account.2.2 _ mem
  refine ⟨t,account.2.1.mem_iff.mpr (List.mem_append_left _
    (List.mem_map_of_mem (f := Prod.fst) mem)),matched,bound,?_⟩
  intro other left same
  apply ((TicketLedger.remaining (accepted.mp pass).2).mp left).2 _ hit
  rw [same]
  exact matched

theorem missing (hit : b ∈ posted start.native.balances xs)
    (absent : ∀ t ∈ start.tickets, SharedCheck.request p.verification b ≠ some (identity t)) :
    advance chain net start xs vs = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro next pass
  obtain ⟨t,mem,tag,_⟩ := ticket pass hit
  exact absent _ mem tag

/-- Even with different captures and profile numbers, the next interval
cannot reuse the same verification key and request. -/
theorem replay (first : advance chain net start xs vs = some mid)
    (hit : b ∈ posted start.native.balances xs) (again : a ∈ posted mid.native.balances ys)
    (same : SharedCheck.request p.verification b = SharedCheck.request p.verification a) :
    advance chain net mid ys us = none := by
  apply missing again
  intro t left tag
  exact ((TicketLedger.remaining (accepted.mp first).2).mp left).2 b hit (same.trans tag)

structure Payment (chain : UInt16) (net : Network) (p : Population)
    (start last : Checkpoint n) (vs : List Capture) (k : Nat) (b : Batch n)
    (i : Nat) (v : Capture) (t : Ticket n) : Prop where
  capture : vs[k]? = some v
  tag : b.tag = some (i,t.request)
  signer : t.key = p.verification i
  body : t.request.body = v.body
  checked : WireCheck.check chain net p.blake (p.sha i) t.key t.request v.frame = true
  saved : last.native.used[start.native.used.length + k]? =
    some (encode t.key.val,digest p.blake v.frame.payload)
  fresh : (encode t.key.val,digest p.blake v.frame.payload) ∉ start.native.used
  initial : t ∈ start.tickets
  covered : ∀ bucket, cost bucket b.ops ≤ limit t bucket
  consumed : ∀ other ∈ last.tickets, identity other ≠ identity t

theorem payment (pass : advance chain net start xs vs = some last)
    (slot : (posted start.native.balances xs)[k]? = some b) :
    ∃ i v t, Payment chain net p start last vs k b i v t := by
  have ok := (accepted.mp pass).1
  obtain ⟨v,i,q,pos,tag,saved,fresh⟩ := TransactionPosition.payment ok slot
  obtain ⟨t,mem,matched,le,consumed⟩ := ticket pass (List.mem_of_getElem? slot)
  rw [SharedCheck.request,tag,Option.map_some] at matched
  obtain ⟨key,request⟩ := Prod.mk.inj (Option.some.inj matched)
  change p.verification i = t.key at key
  change q = t.request at request
  subst q
  obtain ⟨_,same,auth⟩ := WireList.atIndex (TransactionJournal.checked ok) slot
  cases Option.some.inj (same.symm.trans pos)
  obtain ⟨body,wire⟩ := (WireList.tagged tag).mp auth
  refine ⟨i,_,t,pos,tag,key.symm,body,?_,?_,?_,mem,le,consumed⟩
  · rw [← key]
    exact wire
  · rw [← key]
    exact saved
  · rw [← key]
    exact fresh

theorem atCall (pass : advance chain net start xs vs = some last)
    (split : xs = front ++ .invoke x :: back)
    (ran : Ledger.run x.inv.auth (ledger start.native.balances front) x.inv.ops = some s)
    (active : x.inv.ops ≠ []) :
    ∃ i v t, Payment chain net p start last vs (posted start.native.balances front).length
      (batch x) i v t := by
  apply payment pass
  rw [PostedHistory.occurrence split ran active,List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self,List.getElem?_cons_zero]

theorem atMostOnce (pass : advance chain net start xs vs = some last)
    (left : (posted start.native.balances xs)[k]? = some b) (first : b.tag = some (i,q))
    (right : (posted start.native.balances xs)[l]? = some a) (second : a.tag = some (j,r))
    (one : vs[k]? = some v) (two : vs[l]? = some u)
    (aliasKey : p.verification i = p.verification j)
    (same : q = r ∨ digest p.blake v.frame.payload = digest p.blake u.frame.payload) : k = l := by
  rcases same with eq|eq
  · have nodup := TicketLedger.unique (accepted.mp pass).2
    have size := (List.getElem?_eq_some_iff.mp left).choose
    apply (List.Nodup.getElem?_inj (by simpa only [List.length_map] using size) nodup).mp
    rw [List.getElem?_map,left,List.getElem?_map,right]
    simp [SharedCheck.request,first,second,aliasKey,eq]
  · exact TransactionPosition.atMostOnce (accepted.mp pass).1 left first right second one two
      aliasKey eq

theorem separate (before : advance chain net start xs vs = some mid)
    (after : advance chain net mid ys us = some last)
    (left : (posted start.native.balances xs)[k]? = some b) (first : b.tag = some (i,q))
    (right : (posted mid.native.balances ys)[l]? = some a) (second : a.tag = some (j,r))
    (one : vs[k]? = some v) (two : us[l]? = some u)
    (aliasKey : p.verification i = p.verification j) :
    q ≠ r ∧ digest p.blake v.frame.payload ≠ digest p.blake u.frame.payload ∧ v.body ≠ u.body := by
  have h := (accepted.mp before).1
  have g := (accepted.mp after).1
  refine ⟨?_,TransactionPosition.separate h g left first right second one two aliasKey,
    (TransactionJournal.paidOnce h g (List.mem_of_getElem? one) (List.mem_of_getElem? two)).2⟩
  intro eq
  have bad : advance chain net mid ys us = none :=
    replay before (List.mem_of_getElem? left) (List.mem_of_getElem? right)
      (by simp [SharedCheck.request,first,second,aliasKey,eq])
  rw [after] at bad
  contradiction

end SoraSwap.PrincipalCheckpoint
