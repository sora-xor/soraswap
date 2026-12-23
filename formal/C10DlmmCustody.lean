/- SPDX-License-Identifier: Apache-2.0 -/
import C10NativeScope
import C10DlmmBooks

/-!
Native backing at the closing DLMM directory. Reconcile both supplies
and both vault balances against the physical journal. Authenticated bin
and position records at the last receipt cover all tracked slots, even
when a retired position still has accrued fees.
-/
namespace DlmmNativeCustody
open SoraSwap
open NativeC10WriterHistory (Linked paired)
open NativeC10Stream (Row)
open NativeC10Consent (Users)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativePosting (Tagged)
open MultiSigner (Step ledger)
open PostedHistory (Batch)
open CodeC10Privacy (Packet Channel)
open CodeC10ReturnAccess (Source)
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open NativeC10DlmmRead (readAll)
open NativeC10DlmmReceipt (Settlement)
open LiquidityPosted (Manager State Ready)
open CodeC10DlmmWitness (Frame trusted project History)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmSequence (Bundle Audited assumeRoots Entry verify opened)
open DlmmReturn (Notice)
open DlmmVerify (Observation)
open DlmmSlots (indices payout shares accrued)
open DlmmCustody (view reserves pots)
open NativeScope (Scope agrees Exact)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {sources : List Source} {c : Manager n} {s z : State n} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)}
  {raw : Bytes} {extra : List String} {db : StatePoint.Store} {fs : List Frame}
  {names : Names} {books : List Bundle} {ks : List StateCell.Codec}
  {os : List (Observation n)} {rs : List (Notice n)} {l : Iroha.Ledger}

def scope (c : Manager n) : Scope n :=
  let market := c.pool.market
  ⟨[market.asset true,market.asset false],
   [(market.asset true,market.vault),(market.asset false,market.vault)]⟩

structure Coverage (m : Layout n) (c : Manager n) (z : State n) (l : Iroha.Ledger) : Prop where
  exact : Exact m (scope c) z.ledger l
  backed : DlmmCustody.Backed c z (z.market.keys.map (view z))
  supply : ∀ side, let a := c.pool.market.asset side
    l.supply (m.id a) = c.pool.market.initial.supply a
  vault : ∀ side, let market := c.pool.market
    let a := market.asset side
    let bins := z.market.keys.map (view z)
    let initial := market.initial.balance a market.vault
    let held := l.amount (m.key a market.vault)
    held = initial + reserves bins side + pots bins side ∧
    ((indices z).map (accrued z side)).sum ≤ pots bins side * BinFees.scale ∧
    initial * BinFees.scale + (reserves bins side * BinFees.scale +
      ((indices z).map (accrued z side)).sum) ≤ held * BinFees.scale ∧
    ∀ tick, 0 < tick →
      ((indices z).map (payout z side tick)).sum ≤ pots bins side ∧
      initial + reserves bins side + ((indices z).map (payout z side tick)).sum ≤ held
  shares : ∀ k ∈ z.market.keys, ∀ side,
    ((DlmmSlots.slots z k).map (DlmmSlots.shares z side)).sum = (view z k).total

theorem covered (ready : Ready c z) (native : Exact m (scope c) z.ledger l) :
    Coverage m c z l := by
  have book := DlmmCustody.custody ready ((DlmmCustody.aligned_iff ready).mpr rfl)
  refine ⟨native,book,?_,?_,fun _ key side => DlmmSlots.supply ready key side⟩
  · intro side
    dsimp only
    rw [native.supply _ (by cases side <;> simp [scope]),book.supply]
  · intro side
    dsimp only
    rw [native.balance _ _ (by cases side <;> simp [scope]),DlmmSlots.fees ready]
    exact ⟨(book.vault side).1,(book.funding side).1,(book.vault side).2,
      fun _ pos => ⟨(DlmmSlots.funded ready side pos).1,(DlmmSlots.funded ready side pos).2.1⟩⟩

/-- Endpoint agreement is necessary and sufficient for this coverage
certificate. It allows offsetting auxiliary movements on the vault. -/
theorem agreed (ready : Ready c z) (close : NativeC10Conservation.Closing m w v ts z.ledger)
    (allowed : NativeScope.Allowed ts) :
    agrees m (scope c) ts = true ↔ Coverage m c z v.numeric.ledger := by
  rw [NativeScope.endpoints close allowed]
  exact ⟨covered ready,fun result => result.exact⟩

/-- The closing state is the actual output of the last paid step. Keep
the matching observation, frame, codec and book at that same position. -/
def Last (names : Names) (c : Manager n) (z : State n) (fs : List Frame) (books : List Bundle)
    (ks : List StateCell.Codec) (os : List (Observation n)) (rs : List (Notice n)) : Prop :=
  ∃ a prior f b k o x r, fs.getLast? = some f ∧ books.getLast? = some b ∧
    ks.getLast? = some k ∧ os.getLast? = some o ∧ rs.getLast? = some r ∧
    Entry names c a z prior f b k o x r

theorem last (history : History c s db fs ks os rs z) (active : rs ≠ [])
    (roots : assumeRoots db fs books)
    (ok : verify names c s (StatePoint.commitment db) (fs.map project) books ks os = true) :
    Last names c z fs books ks os rs := by
  induction history generalizing books with
  | nil => contradiction
  | @cons s t z prior f fs k ks o os r rs x head source paid link tail ih =>
    cases books with
    | nil => contradiction
    | cons b books =>
      simp only [List.map_cons,verify,head,Option.any_some,Bool.and_eq_true,project] at ok
      obtain ⟨⟨before,after⟩,more⟩ := ok
      by_cases stop : rs = []
      · subst rs
        cases tail
        cases books with
        | cons => contradiction
        | nil =>
          have first := opened (o := o) paid.prior roots.1 before
          have final := opened (o := o) paid.after roots.2.1 after
          exact ⟨s,prior,f,b,k,o,x,r,rfl,rfl,rfl,rfl,rfl,source,head,paid,first,final,link,
            CodeC10DlmmFills.filled paid first.1 final.1⟩
      · obtain ⟨a,w,u,pack,codec,obs,call,notice,frame,book,format,seen,hit,entry⟩ :=
          ih stop roots.2.2 more
        refine ⟨a,w,u,pack,codec,obs,call,notice,?_,?_,?_,?_,?_,entry⟩ <;>
          simp only [List.getLast?_cons,frame,book,format,seen,hit,Option.getD_some]

/-- Each listed position has its own stored owner and share/fee record.
Even after preserving the initial funds and all current bin reserves, the
native balance covers the sum of payouts, including this position's. -/
theorem entitlement {j i : Nat} {bin : Int}
    (closing : Last names c z fs books ks os rs) (coverage : Coverage m c z l)
    (hit : (indices z)[j]? = some (bin,i)) (side : Bool) {tick : Nat} (positive : 0 < tick) :
    let market := c.pool.market
    let a := market.asset side
    let initial := market.initial.balance a market.vault
    let reserved := reserves (z.market.keys.map (view z)) side
    ∃ f b k o point owner base quote,
      fs.getLast? = some f ∧ books.getLast? = some b ∧ ks.getLast? = some k ∧
      os.getLast? = some o ∧ b.later[j]? = some point ∧
      CodeC10DlmmBook.Stored k c.pool.poolAddress f.1 bin (view z bin) ∧
      CodeC10DlmmRoster.Stored k o.policy c z f.1 bin i point ∧
      o.policy.resolve.account owner = some (c.cfg.owner bin i) ∧
      CodeC10DlmmSlot.decode k (StatePoint.read f.1 point.path) =
        some (some (DlmmPosition.values owner bin base quote)) ∧
      LiquidityHistory.lookup z.now bin true i = some base ∧
      LiquidityHistory.lookup z.now bin false i = some quote ∧
      base.shares = quote.shares ∧ shares z side (bin,i) = base.shares ∧
      payout z side tick (bin,i) =
        BinFees.payout ((view z bin).growth side) tick (if side then base else quote) ∧
      payout z side tick (bin,i) ≤ ((indices z).map (payout z side tick)).sum ∧
      initial + reserved + ((indices z).map (payout z side tick)).sum ≤ l.amount (m.key a market.vault) := by
  obtain ⟨_,_,f,b,k,o,_,_,frame,book,format,seen,_,entry⟩ := closing
  obtain ⟨point,place,stored⟩ := entry.after.2.1.indexed j bin i hit
  obtain ⟨owner,base,quote,data,who,leftSlot,rightSlot,pairedShares,leaf,_,decode⟩ := stored.2.2.2
  have member := List.mem_of_getElem? hit
  have key := (DlmmSlots.listed.mp member).1
  refine ⟨f,b,k,o,point,owner,base,quote,frame,book,format,seen,place,
    entry.after.1.each bin key,stored,who,?_,leftSlot,rightSlot,pairedShares,?_,?_,?_,
    ((coverage.vault side).2.2.2 tick positive).2⟩
  · rw [leaf]; exact decode
  · cases side
    · exact (DlmmSlots.amounts rightSlot tick).1.trans pairedShares.symm
    · exact (DlmmSlots.amounts leftSlot tick).1
  · cases side
    · exact (DlmmSlots.amounts rightSlot tick).2.1
    · exact (DlmmSlots.amounts leftSlot tick).2.1
  · obtain ⟨left,right,eq⟩ := List.mem_iff_append.mp member
    rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    omega

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s.ledger w v steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs) (roots : assumeRoots db fs books)
    (ok : DlmmBooks.release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) names books = some raw)
    (active : bs ≠ []) (checked : agrees m (scope c) ts = true) :
    ∃ z rs os, NativeC10DlmmRead.replay c s bs rows sources = some (z,rs) ∧
      z.ledger = ledger s.ledger steps ∧ Settlement c s z bs rows sources rs raw ∧
      readAll bs rows sources = some os ∧ Audited names c s z db fs books (rows.map Row.codec) os rs ∧
      Last names c z fs books (rows.map Row.codec) os rs ∧
      NativeC10Conservation.Closing m w v ts z.ledger ∧ Coverage m c z v.numeric.ledger := by
  obtain ⟨funded,_,z,rs,os,run,eq,settled,read,audit,_⟩ :=
    DlmmBooks.secured history ready trust roots ok
  obtain ⟨_,current,size,_⟩ := DlmmSeries.endpoints settled.amounts.actual
  have notEmpty : rs ≠ [] := by
    intro none
    rw [none,List.length_nil] at size
    exact active (List.length_eq_zero_iff.mp size)
  have valid := (DlmmBooks.accepted.mp ok).2.1
  simp only [DlmmBooks.check,read,Option.any_some] at valid
  have close : NativeC10Conservation.Closing m w v ts z.ledger := by
    rw [eq]
    exact funded.closing active
  have allowed := NativeC10Conservation.extra (paired history).1
  exact ⟨z,rs,os,run,eq,settled,read,audit,last audit.chain notEmpty roots valid,
    close,(agreed current close allowed).mp checked⟩

open Lean in
run_elab do
  for name in #[`DlmmNativeCustody.covered, `DlmmNativeCustody.agreed,
      `DlmmNativeCustody.last, `DlmmNativeCustody.entitlement, `DlmmNativeCustody.secured] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmNativeCustody
