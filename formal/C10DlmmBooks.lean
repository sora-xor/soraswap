/- SPDX-License-Identifier: Apache-2.0 -/
import C10DlmmStorage
import SoraSwap.CodeC10DlmmChanges
import SoraSwap.CodeC10CellsChecks

/-! Check the same market, funds, positions and protected outputs for
every row of a native DLMM publication. The caller supplies trusted roots. -/
namespace DlmmBooks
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
open CodeC10DlmmWitness (Evidence Frame trusted project privateBytes)
open DlmmCredentials (Private)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmSequence (Bundle Audited assumeRoots)
set_option Elab.async false

variable {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {sources : List Source} {c : Manager n} {s : State n} {forms : Codecs} {secrets : Credentials}
  {idle : List Nat} {texts : List String} {order : List (Option Channel)}

variable {raw : Bytes} {extra : List String} {db : StatePoint.Store} {fs : List Frame}
  {root : StateRoot.Word} {es : List Evidence}

variable {names : Names} {books : List Bundle}

def initialNames (c : Manager n) (s : State n) :=
  ((DlmmSlots.indices s).filter fun (k,i) => decide (c.name k i ≠ LiquidityPosted.reserved)).map
    fun (k,i) => ClientEcho.utf8 (c.name k i)

def mask (c : Manager n) (s : State n) (books : List Bundle) (out : Bytes) :=
  CodeC10DlmmSequence.screen books out &&
    CodeC10Intervals.starts (CodeC10ArgumentOutput.clear (initialNames c s)) out

def check (c : Manager n) (s : State n) (bs : List (Batch n)) (rows : List Row)
    (sources : List Source) (root : StateRoot.Word) (es : List Evidence)
    (names : Names) (books : List Bundle) :=
  (readAll bs rows sources).any fun os =>
    CodeC10DlmmSequence.verify names c s root es books (rows.map Row.codec) os

def release (enc : Encoding) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet)
    (c : Manager n) (s : State n) (bs : List (Batch n)) (rows : List Row) (sources : List Source)
    (order : List (Option Channel)) (extra : List String)
    (root : StateRoot.Word) (es : List Evidence)
    (names : Names) (books : List Bundle) :=
  (DlmmStorage.release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es).filter
    fun bytes => check c s bs rows sources root es names books &&
      (outputs bytes ps order).all (mask c s books)

theorem accepted :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra root es names books = some raw ↔
    DlmmStorage.release enc steps forms secrets idle texts ps c s bs rows sources order extra root es =
      some raw ∧
    check c s bs rows sources root es names books = true ∧
    ∀ b ∈ outputs raw ps order, CodeC10DlmmSequence.screen books b = true ∧
      Hidden (initialNames c s) b := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true,List.all_eq_true,mask,CodeC10IntervalOutput.hidden]

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s.ledger w v steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs) (roots : assumeRoots db fs books)
    (ok : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) names books = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain m
      protect strict network p s.ledger w v steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    ∃ z rs os, NativeC10DlmmRead.replay c s bs rows sources = some (z,rs) ∧
      z.ledger = ledger s.ledger steps ∧ Settlement c s z bs rows sources rs raw ∧
      readAll bs rows sources = some os ∧ Audited names c s z db fs books (rows.map Row.codec) os rs ∧
      (∀ b ∈ outputs raw ps order,
        CodeC10DlmmSequence.Private books b ∧ Hidden (initialNames c s) b ∧
        Confidential p (events steps) forms secrets idle texts rows b ∧ Private rows rs raw b extra ∧
        ∀ f ∈ fs, ∀ pair, f.2 = some pair →
          Hidden (privateBytes pair.prior) b ∧ Hidden (privateBytes pair.after) b) := by
  obtain ⟨creds,state,safe⟩ := accepted.mp ok
  obtain ⟨funded,printed,z,rs,os,run,closing,settled,read,hist,privateOut⟩ :=
    DlmmStorage.secured history ready trust creds
  simp only [check,read,Option.any_some] at state
  exact ⟨funded,printed,z,rs,os,run,closing,settled,read,
    CodeC10DlmmSequence.audited hist roots state,fun b hit =>
      ⟨CodeC10DlmmSequence.screened.mp (safe b hit).1,(safe b hit).2,privateOut b hit⟩⟩

theorem indexed {z : State n} {os : List (DlmmVerify.Observation n)}
    {rs : List (DlmmReturn.Notice n)} {r : DlmmReturn.Notice n} {i : Nat}
    (settled : Settlement c s z bs rows sources rs raw)
    (read : readAll bs rows sources = some os)
    (checked : Audited names c s z db fs books (rows.map Row.codec) os rs)
    (hit : rs[i]? = some r) :
    ∃ row src a t w f pack o x, rows[i]? = some row ∧ Secured row r.ticket raw ∧
      (db :: fs.map Prod.fst)[i]? = some w ∧ fs[i]? = some f ∧ books[i]? = some pack ∧
      os[i]? = some o ∧
      bs[i]? = some (PostedHistory.batch x) ∧ sources[i]? = some src ∧
      NativeC10DlmmRead.readOne (PostedHistory.batch x) row src = some o ∧
      NativeC10DlmmRead.policy n row = some o.policy ∧
      CodeC10DlmmSequence.Entry names c a t w f pack row.codec o x r := by
  obtain ⟨a,t,w,f,pack,k,o,x,prev,frame,opened,codec,obs,entry⟩ := checked.indexed i r hit
  have post := entry.source
  obtain ⟨_,_,_,row,_,_,atRow,_,_,safe,_⟩ := settled.each i r hit
  rw [List.getElem?_map,atRow,Option.map_some] at codec
  cases Option.some.inj codec
  obtain ⟨batch,other,src,atBatch,atOther,atSource,restore⟩ := DlmmStorage.observed read obs
  cases Option.some.inj (atRow.symm.trans atOther)
  obtain ⟨policy,posted,_⟩ := NativeC10DlmmRead.observed restore
  rw [← posted,post] at atBatch restore
  exact ⟨row,src,a,t,w,f,pack,o,x,atRow,safe,prev,frame,opened,obs,atBatch,atSource,restore,policy,entry⟩

theorem rejected (wrong : es.length ≠ books.length) :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books = none := by
  cases h : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books with
  | none => rfl
  | some _ =>
    obtain ⟨_,run,_⟩ := accepted.mp h
    simp only [check,Option.any_eq_true] at run
    obtain ⟨_,_,acceptedRun⟩ := run
    exact (wrong (CodeC10DlmmSequence.counts acceptedRun).1).elim

theorem withheld {b bytes : Bytes} {pack : Bundle} {point : StatePoint.Proof}
    (proposed : DlmmStorage.release enc steps forms secrets idle texts ps c s bs rows sources
      order extra root es = some raw)
    (out : b ∈ outputs raw ps order) (step : pack ∈ books)
    (opened : point ∈ pack.proofs) (sensitive : bytes ∈ privateBytes point)
    (echo : List.IsInfix bytes b) :
    release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books = none := by
  cases h : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      root es names books with
  | none => rfl
  | some data =>
    obtain ⟨seen,_,clean⟩ := accepted.mp h
    cases Option.some.inj (proposed.symm.trans seen)
    have hidden := CodeC10DlmmSequence.screened.mp (clean b out).1 pack step point opened
    have same : List.IsInfix b b := ⟨[],[],by simp⟩
    exact (hidden bytes sensitive b same b b .literal same echo).elim

open DlmmSlots (indices)
open LiquidityPosted (reserved)
open DlmmSeries (Chain)
open DlmmReturn (Notice)

variable {k : Int} {i : Nat} {rs : List (Notice n)} {z : State n}

theorem signedName {ticket : AssetIntent.Ticket} {route : LiquidityPosted.Route}
    {name : String} {kind : LiquidityPosted.Change}
    (hit : LiquidityPosted.read c ticket route = some (name,kind)) :
    name = reserved ∨ ("position_id",name) ∈ ticket.args := by
  have checked := LiquidityPosted.fields hit
  suffices name = reserved ∨ ticket.args.lookup "position_id" = some name by
    rcases this with eq | seen
    · exact .inl eq
    · obtain ⟨l,r,found,_⟩ := List.lookup_eq_some_iff.mp seen
      exact .inr (by simp [found])
  cases kind with
  | add bin base quote minimum launch =>
    cases route <;> cases launch <;> simp [LiquidityPosted.Fields] at checked <;> grind
  | remove => cases route <;> simp [LiquidityPosted.Fields] at checked <;> grind
  | collect => cases route <;> simp [LiquidityPosted.Fields] at checked <;> grind

theorem provenance {x : MultiSigner.Call n} {d : PostedHistory.Policy n} {r : Notice n}
    (pay : DlmmPayment.Paid d c s z x r) (slot : (k,i) ∈ indices z)
    (fresh : (k,i) ∉ indices s) :
    c.name k i = reserved ∨ ("position_id",c.name k i) ∈ r.ticket.args := by
  obtain ⟨key,pos,seen⟩ := (DlmmSlots.mem pay.after true).mp slot
  have prior : k ∈ s.market.keys := by
    rw [(LiquidityHistory.preserved pay.prior.2).keys,
      ← (LiquidityHistory.preserved pay.after.2).keys]
    exact key
  have changed : LiquidityHistory.lookup z.now k true i ≠
      LiquidityHistory.lookup s.now k true i :=
    fun eq => fresh ((DlmmSlots.mem pay.prior true).mpr ⟨prior,pos,eq.symm.trans seen⟩)
  cases pay.basis with
  | @edit _ a _ who name kind _ p order _ =>
    have action := DlmmEdit.changes pay.prior order.effect
    have same : k = p.key := by
      apply Classical.byContradiction
      intro ne
      exact changed (by rw [LiquidityHistory.lookup,LiquidityHistory.lookup,action.inventory k ne])
    subst k
    have index : i = p.slot := by
      apply Classical.byContradiction
      intro ne
      exact changed (action.positions i ne true)
    rw [index,c.inverse _ _ _ p.located]
    exact signedName order.parsed
  | @swap u a route q _ _ price =>
    let v := c.pool.snapshot a.ticket
    have write : u.inventory = SwapHistory.updated v.pool q.amount s.now.inventory :=
      congrArg SwapHistory.State.inventory price.update
    have book := CodeC10DlmmFills.linked (c := c) (s := s) (v := v) pay.prior price.fresh
    have same := SwapHistory.positions book price.effects k true
    rw [← write] at same
    apply False.elim
    apply changed
    change (u.inventory k true).positions.reverse[i]? = _
    rw [same.2]
    rfl

theorem historyNames (run : Chain c s bs rs z) (slot : (k,i) ∈ indices z)
    (fresh : (k,i) ∉ indices s) (user : c.name k i ≠ reserved) :
    ∃ r ∈ rs, ("position_id",c.name k i) ∈ r.ticket.args := by
  induction run with
  | nil => exact (fresh slot).elim
  | @cons s t z bs rs r d x pay _ _ ih =>
    by_cases present : (k,i) ∈ indices t
    · exact ⟨r,List.mem_cons_self,(provenance pay present fresh).resolve_left user⟩
    obtain ⟨a,mem,hit⟩ := ih slot present
    exact ⟨a,List.mem_cons_of_mem _ mem,hit⟩

/-- For every prefix, a new non-reserved slot has a signed position
identifier. The disclosure check covers that identifier separately
from the full path and payload, including after later retirement. -/
theorem protectedName {j : Nat} {out : Bytes} {u : State n}
    (part : Chain c s (bs.take j) (rs.take j) u)
    (screened : Private rows rs raw out extra)
    (slot : (k,i) ∈ indices u) (fresh : (k,i) ∉ indices s) (user : c.name k i ≠ reserved) :
    Hidden [ClientEcho.utf8 (c.name k i)] out ∧
    ∃ a ∈ rows, ∃ r ∈ rs.take j, ("position_id",c.name k i) ∈ r.ticket.args ∧
      DlmmCredentials.Covered a r.ticket raw out "position_id" (c.name k i) := by
  obtain ⟨r,mem,arg⟩ := historyNames part slot fresh user
  obtain ⟨index,atNotice⟩ := List.getElem?_of_mem (List.mem_of_mem_take mem)
  obtain ⟨a,atRow,_,fields⟩ := screened index r atNotice
  have protectedId := fields "position_id" List.mem_cons_self _ arg
  exact ⟨protectedId.1,a,List.mem_of_getElem? atRow,r,mem,arg,protectedId⟩

theorem everyPrefix {out : Bytes}
    (settled : Settlement c s z bs rows sources rs raw)
    (screened : Private rows rs raw out extra) (j : Nat) :
    ∃ u, Chain c s (bs.take j) (rs.take j) u ∧ Chain c u (bs.drop j) (rs.drop j) z ∧
      ∀ k i, (k,i) ∈ indices u → (k,i) ∉ indices s → c.name k i ≠ reserved →
        Hidden [ClientEcho.utf8 (c.name k i)] out := by
  obtain ⟨u,part,rest⟩ := DlmmSeries.cut settled.amounts.actual j
  exact ⟨u,part,rest,fun _ _ slot fresh user => (protectedName part screened slot fresh user).1⟩

/-- The same outputs protect active and listed idle signing keys, plus all
non-reserved position names, including those predating the first row. -/
theorem protectedUsers
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain m protect
      strict network p s.ledger w v steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs) (roots : assumeRoots db fs books)
    (ok : release enc steps forms secrets idle texts ps c s bs rows sources order extra
      (StatePoint.commitment db) (fs.map project) names books = some raw) :
    ∃ z rs, Settlement c s z bs rows sources rs raw ∧ WriterCredentials.Closed (events steps) ∧
    ∀ out ∈ outputs raw ps order,
      (∀ signer, CredentialBinding.Uses (events steps) signer ∨ signer ∈ idle ∨
        (∃ a ∈ rows, signer ∈ a.policy.idle) → WriterCredentials.Protected p signer out) ∧
      ∀ j, ∃ u, Chain c s (bs.take j) (rs.take j) u ∧ Chain c u (bs.drop j) (rs.drop j) z ∧
        ∀ k i, (k,i) ∈ indices u → c.name k i ≠ reserved →
          Hidden [ClientEcho.utf8 (c.name k i)] out := by
  obtain ⟨_,_,z,rs,_,_,_,settled,_,_,checks⟩ := secured history ready trust roots ok
  refine ⟨z,rs,settled,(checks raw List.mem_cons_self).2.2.1.closed,?_⟩
  intro out seen
  obtain ⟨_,initial,confidentiality,fields,_⟩ := checks out seen
  refine ⟨confidentiality.keys,?_⟩
  intro j
  obtain ⟨u,part,rest,changed⟩ := everyPrefix settled fields j
  refine ⟨u,part,rest,?_⟩
  intro k i hit user
  by_cases old : (k,i) ∈ indices s
  · apply CodeC10IntervalOutput.subset initial
    intro bytes same
    cases List.mem_singleton.mp same
    exact List.mem_map.mpr ⟨(k,i),List.mem_filter.mpr ⟨old,by simpa using user⟩,rfl⟩
  · exact changed k i hit old user

open LiquidityPostedExamples (manager funded paid start)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem nameChecks :
    initialNames manager start = [] ∧
    initialNames manager funded = [ClientEcho.utf8 "position"] ∧
    initialNames manager paid = [ClientEcho.utf8 "position"] ∧
    mask manager paid [] [] = true ∧
    mask manager paid [] (ClientEcho.utf8 "position") = false := by
  decide +kernel

open Lean in
run_elab do
  for name in #[`DlmmBooks.accepted, `DlmmBooks.secured, `DlmmBooks.indexed,
      `DlmmBooks.rejected, `DlmmBooks.withheld, `DlmmBooks.signedName,
      `DlmmBooks.provenance, `DlmmBooks.historyNames, `DlmmBooks.protectedName,
      `DlmmBooks.everyPrefix, `DlmmBooks.protectedUsers, `DlmmBooks.nameChecks] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end DlmmBooks
