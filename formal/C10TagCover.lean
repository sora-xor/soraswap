/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10TagWords
import SoraSwap.NumericFrame
import C10TagReceipts
import C10ScrubTransfer

/-! Start with no private labels or tagged registers, take the effects
of an accepted synthetic host allocation and spill its opaque pointer.
Read the entire spill before public writes replace all but the first
byte. Cleanup then precedes the compiled reserve payment. -/
namespace TagCover
open SoraSwap
open CodeC10BytePC (Word)
open CodeC10Region (Store Memory inside memory)
open CodeC10WordMemory (applyStore store)
open CodeC10ScrubState (Image)
open CodeC10TagMachine (Event)
open CodeC10TagBoundary (Past restore)
open CodeC10TagTree (Batch capture)
open ScrubCover (old plan loaded guest event visit actual)
open GuestCover (seed ctx payment)
open OwnerCover (policy cfg)
set_option maxHeartbeats 6000000
set_option maxRecDepth 65536
set_option Elab.async false

def before (m : Memory) (rows : Nat) : Image :=
  ⟨⟨0x100000,0x50000,0x700000⟩,0x700000,m,[],
    ⟨fun i => if i = 31 then 0x300000 else 0,fun _ => false,false⟩,true,⟨[],[],[]⟩,some ⟨true,rows,1,3,[]⟩⟩

def envelope (bytes : Memory) : Store := ⟨⟨0x110000,0x110054⟩,bytes⟩
def heap (m : Memory) : Store := ⟨⟨0x110002,0x110054⟩,fun i => m (0x110002+i)⟩
def stack (m : Memory) : Store := ⟨⟨0x300001,0x300008⟩,fun i => m (0x300001+i)⟩

def route (m bytes : Memory) (rows : Nat) : Past :=
  ⟨before m rows,[.receive (envelope bytes) 1,
    .store 10 31 0 2,.load 30 31 0,.publish (heap m) 2,.publish (stack m) 2,
    .immediate .add 31 0 0,.immediate .add 10 0 0]⟩

def batch (bytes : Memory) (rows : Nat) : Batch := ⟨⟨route seed.mem bytes rows,seed,true⟩,[]⟩

def edited (m bytes : Memory) :=
  applyStore (applyStore (applyStore (applyStore m (envelope bytes))
    (store 0x300000 0x110000)) (heap m)) (stack m)

open CodeC10TagRegisters (write)
def afterSpill (m bytes : Memory) :=
  applyStore (applyStore m (envelope bytes)) (store 0x300000 0x110000)

def cleared (value : Word) :=
  let initial : CodeC10ScrubRegisters.File := ⟨fun i => if i = 31 then 0x300000 else 0,fun _ => false,false⟩
  let base := write initial 10 0x110000 true
  write (write (write base 30 value true) 31 0 false) 10 0 false

def finalVM (m bytes : Memory) (rows : Nat) : Image :=
  {before m rows with
    mem := edited m bytes
    labels := [⟨0x110000,0x110002⟩,⟨0x300000,0x300001⟩]
    regs := cleared (CodeC10WordMemory.load (afterSpill m bytes) 0x300000)}

private theorem replacement (m base : Memory) (a b i : Nat) :
    applyStore base ⟨⟨a,b⟩,fun j => m (a+j)⟩ i =
      if a ≤ i ∧ i < b then m i else base i := by
  simp [applyStore,memory,inside]
  split
  · rename_i h
    rw [Nat.add_sub_of_le h.1]
  · rfl

private theorem baseValue (m : Memory) (w : Store) (i : Nat) (free : ¬(w.range.start ≤ i ∧ i < w.range.stop)) :
    applyStore m w i = m i :=
  CodeC10WordMemory.untouched w (by simpa [inside] using free)

theorem outside (m bytes : Memory) (i : Nat)
    (free : ¬(i = 0x110000 ∨ i = 0x110001 ∨ i = 0x300000)) : edited m bytes i = m i := by
  unfold edited stack heap
  rw [replacement,replacement]
  split
  · rfl
  · split
    · rfl
    · rw [baseValue _ (store 0x300000 0x110000) i (by dsimp [store,CodeC10WordMemory.window]; omega),
        baseValue _ (envelope bytes) i (by dsimp [envelope]; omega)]
open CodeC10TagMachine (ready replay run step receive save fetch address)
open CodeC10TagStage (start change push)

private theorem payloadFree (xs : List CodeC10Region.Region) (r : CodeC10Region.Region)
    (data : Memory) (tag : Bool) (slots : Nat) :
    CodeC10ScrubHistory.edit xs ⟨⟨r,data⟩,tag,slots⟩ =
      CodeC10ScrubHistory.edit xs ⟨⟨r,fun _ => 0⟩,tag,slots⟩ := by rfl

open CodeC10ScrubHistory (edit)

theorem computed (m bytes : Memory) (rows : Nat) :
    restore (route m bytes rows) = some (finalVM m bytes rows) := by
  have init : ready (before m rows) = true := by rfl
  have mode : (before m rows).zk = true := rfl
  have e0 (data : Memory) :
      edit [] ⟨⟨⟨0x110000,0x110054⟩,data⟩,true,1⟩ =
        some [⟨0x110000,0x110054⟩] := by
    rw [payloadFree]
    decide +kernel
  have e1 (data : Memory) :
      edit [⟨0x110000,0x110054⟩] ⟨⟨⟨0x300000,0x300008⟩,data⟩,true,2⟩ =
        some [⟨0x110000,0x110054⟩,⟨0x300000,0x300008⟩] := by
    rw [payloadFree]
    decide +kernel
  have e2 (data : Memory) :
      edit [⟨0x110000,0x110054⟩,⟨0x300000,0x300008⟩] ⟨⟨⟨0x110002,0x110054⟩,data⟩,false,2⟩ =
        some [⟨0x110000,0x110002⟩,⟨0x300000,0x300008⟩] := by
    rw [payloadFree]
    decide +kernel
  have e3 (data : Memory) :
      edit [⟨0x110000,0x110002⟩,⟨0x300000,0x300008⟩] ⟨⟨⟨0x300001,0x300008⟩,data⟩,false,2⟩ =
        some [⟨0x110000,0x110002⟩,⟨0x300000,0x300001⟩] := by
    rw [payloadFree]
    decide +kernel
  have loaded : CodeC10TagMemory.load true [⟨0x110000,0x110054⟩,⟨0x300000,0x300008⟩]
      0x700000 0x300000 8 = some true := by decide +kernel
  simp only [route,restore,CodeC10TagBoundary.finish,mode,ite_true,replay,init]
  have addr : ((0x300000 : Word) + BitVec.ofInt 64 0).toNat = 0x300000 := by decide +kernel
  simp (config := {decide := true}) only [before,run,step,Option.bind_some,Option.map_some,
    ite_true,ite_false,receive,start,change,push,bind,pure,guard,envelope,heap,stack,
    CodeC10TagMemory.permit,save,fetch,CodeC10TagRegisters.immediate,write,CodeC10TagRegisters.mark,
    CodeC10WordMemory.put,CodeC10WordMemory.deposit,CodeC10WordMemory.effective,
    address,CodeC10ControlStep.read,store,CodeC10WordMemory.window,addr,Nat.reduceAdd,e0,e1,e2,e3,loaded]
  rfl

open CodeC10TagWords (Record events History)
open CodeC10Word (decode)

def records (m bytes : Memory) : List Record :=
  [.input 0x600000fd (envelope bytes) 1,.data 0x3157c000 2,.data 0x30f7c000 0,
   .hostWrite (heap m) 2,.hostWrite (stack m) 2,.data 0x20f80000 0,.data 0x20500000 0]

theorem decoded (f : CodeC10Image.File) (m bytes : Memory) (rows : Nat) :
    events f (records m bytes) = some (route m bytes rows).events := by
  have a : decode 0x600000fd = some (.syscall 0xfd) := by decide +kernel
  have b : decode 0x3157c000 = some (.store 10 31 0) := by decide +kernel
  have c : decode 0x30f7c000 = some (.immediate 0x30 30 31 0) := by decide +kernel
  have d : decode 0x20f80000 = some (.immediate 0x20 31 0 0) := by decide +kernel
  have e : decode 0x20500000 = some (.immediate 0x20 10 0 0) := by decide +kernel
  simp only [records,events,CodeC10TagWords.translate,a,b,c,d,e,ite_true,Option.bind_some]
  rfl

theorem recovered (f : CodeC10Image.File) (m bytes : Memory) (rows : Nat) :
    ∃ p, History f (CodeC10TagStage.start (before m rows)) (records m bytes) p ∧
      p.vm = finalVM m bytes rows ∧ CodeC10TagStage.Sound (before m rows) p := by
  obtain ⟨p,finished,eq,proof,_⟩ := CodeC10TagBoundary.restored.mp (computed m bytes rows)
  refine ⟨p,?_,eq,proof⟩
  have init : ready (before m rows) = true := by rfl
  have mode : (before m rows).zk = true := rfl
  simp only [CodeC10TagBoundary.finish,route,mode,ite_true,replay,init] at finished
  exact CodeC10TagWords.history (decoded f m bytes rows) finished

theorem sameTags (v : Word) : (cleared v).tags = fun i => i == 30 := by
  funext i
  by_cases h : i = 30
  · subst i
    rfl
  · apply Bool.eq_iff_iff.mpr
    by_cases r : i = 10 <;> simp [cleared,write,CodeC10TagRegisters.mark,h,r]

theorem sameWords (v : Word) {i : Nat} (h : i ≠ 30) : (cleared v).words i = 0 := by
  by_cases a : i = 10
  · subst i; rfl
  by_cases b : i = 31
  · subst i; rfl
  simp [cleared,write,CodeC10WordMemory.put,h,a,b]

theorem equivalent (bytes : Memory) (rows : Nat) :
    CodeC10ScrubIsolation.Same (finalVM seed.mem bytes rows) (old 0 rows) := by
  refine ⟨rfl,rfl,rfl,sameTags _,?_,?_,rfl⟩
  · intro i miss
    have free : ¬(i = 0x110000 ∨ i = 0x110001 ∨ i = 0x300000) := by
      intro hit
      rcases hit with rfl | rfl | rfl
      · exact miss ⟨_,List.mem_cons_self,by decide⟩
      · exact miss ⟨_,List.mem_cons_self,by decide⟩
      · exact miss ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by decide⟩
    exact (outside seed.mem bytes i free).trans (ite_eq_right free).symm
  · intro i miss
    have away : i ≠ 30 := by rintro rfl; exact miss ⟨by decide,by decide,rfl⟩
    exact (sameWords _ away).trans (ite_eq_right away).symm

def derived (bytes : Memory) (rows : Nat) : CodeC10ScrubTree.Plan :=
  ⟨⟨finalVM seed.mem bytes rows,seed,true⟩,[]⟩

theorem captured (bytes : Memory) (rows : Nat) :
    capture (batch bytes rows) = some (derived bytes rows) := by
  simp only [capture,batch,CodeC10TagTree.request,computed,bind,pure,Option.bind_some,
    CodeC10TagTree.branches]
  rfl

theorem reused (bytes : Memory) (rows : Nat) :
    (capture (batch bytes rows)).bind (CodeC10ScrubTree.prepare policy) =
      CodeC10ScrubTree.prepare policy (plan 0 rows) := by
  rw [captured,Option.bind_some]
  exact CodeC10ScrubTree.isolated ⟨⟨equivalent bytes rows,rfl,rfl⟩,.nil⟩

theorem loadedAgain (bytes : Memory) :
    (capture (batch bytes 3)).bind (CodeC10ScrubTree.prepare policy) = some (loaded,[]) ∧
    CodeC10TagTree.Explained (batch bytes 3) loaded [] := by
  have go := (reused bytes 3).trans (ScrubCover.prepared 0)
  refine ⟨go,?_⟩
  rw [captured,Option.bind_some] at go
  exact CodeC10TagTree.explained (CodeC10TagTree.captured.mp (captured bytes 3))
    (CodeC10ScrubTree.prepared.mp go)

theorem refused (bytes : Memory) :
    (capture (batch bytes 2)).bind (CodeC10ScrubTree.prepare policy) = none :=
  (reused bytes 2).trans (ScrubCover.denied 0)

theorem accepted : CodeC10TagOrdinary.accepted guest := by decide +kernel

open CoverPayment (directory chain steps)
open IdentifierSamples (profile)
open CodeC10ArgumentSelection (start)

def select (a : Batch) (s : Ledger.State 2) (allow : Ledger.Admit 2) := do
  let (e,_) ← (capture a).bind (CodeC10ScrubTree.prepare policy)
  start profile chain directory (CodeC10OwnerTree.seed policy e) s (steps allow)

theorem paymentSelected (bytes : Memory) {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    (ok : Ledger.run allow s [payment.op] = some t) :
    select (batch bytes 3) s allow = some guest ∧
    CodeC10TagOrdinary.History guest ∧
    CodeC10OwnerJournal.At cfg guest visit ∧
    CodeC10PrincipalFrame.issue ctx actual event.window = some payment := by
  refine ⟨?_,CodeC10TagOrdinary.history accepted,(ScrubTransfer.paymentStep ok).1,ScrubTransfer.paid⟩
  simp only [select,(loadedAgain bytes).1,bind,Option.bind_some]
  exact ScrubTransfer.submitted ok

/- The private input host reads public index and kind registers. We start
after decoding the outer records and paying the gas quote. Unlike a
public argument, a private input always uses the heap, even if INPUT has
space. Only the envelope bytes are written and marked private. -/
open NumericScalar (Kind Scalar Valid)
open NoritoChecksum (Bytes)
open CodeC10ArgumentHeap (align)

def kind : Nat → Option Kind
  | 0 => some .integer
  | 1 => some .decimal
  | 2 => some .quantity
  | _ => none

def payload (x : Scalar) : Memory :=
  fun i => ((NumericFrame.envelope x)[i]?.getD 0).toBitVec

def install (rs : List (Kind × Bytes)) (index tag used limit : Nat) : Option (Store × Nat) := do
  let k ← kind tag
  let (t,bs) ← rs[index]?
  guard (k = t)
  let x ← NumericFrame.parseFrame t bs
  let n := (NumericFrame.envelope x).length
  let base := 0x100000 + used
  let after := used + align n
  guard (after ≤ limit ∧ limit ≤ 0x100000)
  return (⟨⟨base,base+n⟩,payload x⟩,after)

theorem installed {rs : List (Kind × Bytes)} {i t u limit v : Nat} {w : Store} :
    install rs i t u limit = some (w,v) ↔
    ∃ x : Scalar, Valid x ∧ kind t = some x.kind ∧
      rs[i]? = some (x.kind,NumericFrame.frame x) ∧
      v = u + align (NumericFrame.envelope x).length ∧ v ≤ limit ∧ limit ≤ 0x100000 ∧
      w = ⟨⟨0x100000 + u,0x100000 + u + (NumericFrame.envelope x).length⟩,payload x⟩ := by
  have test {p : Prop} [Decidable p] {a : Unit} : (guard p : Option Unit) = some a ↔ p := by
    cases a
    by_cases h : p <;> simp [guard,h]
  simp only [install,Option.bind_eq_bind,Option.bind_eq_some_iff,test,Option.pure_def,
    Option.some.injEq,Prod.mk.injEq]
  constructor
  · rintro ⟨k,tag,⟨z,bs⟩,row,_,eq,x,read,_,⟨size,bound⟩,rfl,rfl⟩
    obtain ⟨ok,rfl,rfl⟩ := NumericFrame.exact_frame.mp read
    exact ⟨x,ok,tag.trans (congrArg some eq),row,rfl,size,bound,rfl⟩
  · rintro ⟨x,ok,tag,row,rfl,size,bound,rfl⟩
    exact ⟨x.kind,tag,_,row,(),rfl,x,NumericFrame.exact_frame.mpr ⟨ok,rfl,rfl⟩,
      (),⟨size,bound⟩,rfl,rfl⟩

def Small (x : Scalar) := Valid x ∧ x.kind = .integer ∧ Mantissa.width x.m = 1

theorem bytes84 {x : Scalar} (ok : Small x) : (NumericFrame.envelope x).length = 84 := by
  rw [NumericFrame.length,NumericFrame.body_size,Mantissa.size,ok.2.1,ok.2.2]
  rfl

theorem reserved {x : Scalar} (ok : Small x) (rows : Nat) :
    let s := before seed.mem rows
    install [(x.kind,NumericFrame.frame x)] (s.regs.words 10).toNat (s.regs.words 11).toNat
      0x10000 s.layout.heap = some (envelope (payload x),0x10058) := by
  apply installed.mpr
  refine ⟨x,ok.1,?_,rfl,?_,?_,?_,?_⟩
  · rw [ok.2.1]
    rfl
  · rw [bytes84 ok]
    rfl
  · change 0x10058 ≤ (0x50000 : Nat)
    decide
  · change 0x50000 ≤ (0x100000 : Nat)
    decide
  · rw [bytes84 ok]
    rfl

theorem shortHeap {x : Scalar} (ok : Small x) {limit : Nat} (short : limit < 0x10058) :
    install [(x.kind,NumericFrame.frame x)] 0 0 0x10000 limit = none := by
  cases go : install [(x.kind,NumericFrame.frame x)] 0 0 0x10000 limit with
  | none => rfl
  | some pair =>
    obtain ⟨w,v⟩ := pair
    obtain ⟨y,valid,_,row,rfl,size,_⟩ := installed.mp go
    simp only [List.getElem?_cons_zero,Option.some.injEq,Prod.mk.injEq] at row
    have same : y = x := Option.some.inj
      ((NumericFrame.exact_frame.mpr ⟨valid,row.1.symm,row.2.symm⟩ :
         NumericFrame.parseFrame x.kind (NumericFrame.frame x) = some y).symm.trans
        (NumericFrame.exact_frame.mpr ⟨ok.1,rfl,rfl⟩))
    rw [same,bytes84 ok] at size
    exact False.elim (Nat.not_le_of_lt short size)

theorem distinct {x y : Scalar} (a : Small x) (b : Small y) (ne : x ≠ y) :
    ∃ i < 84, payload x i ≠ payload y i := by
  apply Classical.byContradiction
  intro h
  apply ne
  apply (NumericFrame.unique a.1 b.1).mp
  apply List.ext_getElem ((bytes84 a).trans (bytes84 b).symm)
  intro i ix iy
  have eq : payload x i = payload y i := by
    apply Classical.byContradiction
    intro no
    exact h ⟨i,by simpa only [bytes84 a] using ix,no⟩
  simpa only [payload,List.getElem?_eq_getElem ix,List.getElem?_eq_getElem iy,
    Option.getD_some,UInt8.toBitVec_inj] using eq

theorem integers : Small ⟨.integer,1,0⟩ ∧ Small ⟨.integer,-1,0⟩ ∧
    ∃ i < 84, payload ⟨.integer,1,0⟩ i ≠ payload ⟨.integer,-1,0⟩ i := by
  have a : Small ⟨.integer,1,0⟩ := by
    unfold Small
    decide +kernel
  have b : Small ⟨.integer,-1,0⟩ := by
    unfold Small
    decide +kernel
  exact ⟨a,b,distinct a b (by decide +kernel)⟩

theorem integerPayment {x : Scalar} (a : Small x) {s t : Ledger.State 2} {allow : Ledger.Admit 2}
    (ok : Ledger.run allow s [payment.op] = some t) :
    NumericFrame.parse (NumericFrame.envelope x) = some x ∧
    (do
      let (w,_) ← install [(x.kind,NumericFrame.frame x)] 0 0 0x10000 0x50000
      select (batch w.byteAt 3) s allow) = some guest ∧
    CodeC10OwnerJournal.At cfg guest visit ∧
    CodeC10PrincipalFrame.issue ctx actual event.window = some payment := by
  have go := paymentSelected (payload x) ok
  refine ⟨NumericFrame.exact.mpr ⟨a.1,rfl⟩,?_,go.2.2⟩
  have host : install [(x.kind,NumericFrame.frame x)] 0 0 0x10000 0x50000 =
      some (envelope (payload x),0x10058) := reserved a 3
  rw [host]
  exact go.1

/- Connect guest selection to the posted balances, including rejection.
This is the local two-account ledger, with the specific signed fixture. -/
open CoverPayment (authorize opening closing short)
open MultiSigner (ledger)

theorem noPayment {s : Ledger.State 2} {allow : Ledger.Admit 2}
    (bad : Ledger.run allow s [payment.op] = none) (bytes : Memory) :
    select (batch bytes 3) s allow = none ∧ ledger s (steps allow) = s := by
  refine ⟨?_,(CoverPayment.declined bad).2⟩
  simp only [select,(loadedAgain bytes).1,bind,Option.bind_some]
  rw [CodeC10ArgumentSelection.start,CoverPayment.history,bad]
  rfl

theorem settlement {s t : Ledger.State 2} {allow : Ledger.Admit 2} (bytes : Memory) :
    (select (batch bytes 3) s allow = some guest ∧ ledger s (steps allow) = t) ↔
      CoverPayment.Ensures allow s t := by
  rw [← CoverPayment.exact]
  constructor
  · rintro ⟨selected,rfl⟩
    cases e : Ledger.run allow s [payment.op] with
    | none =>
      rw [(noPayment e bytes).1] at selected
      contradiction
    | some u => rw [CoverPayment.postedLedger e]
  · intro paid
    exact ⟨(paymentSelected bytes paid).1,CoverPayment.postedLedger paid⟩

theorem funded {x : Scalar} (ok : Small x) :
    NumericFrame.parse (NumericFrame.envelope x) = some x ∧
    select (batch (payload x) 3) opening authorize = some guest ∧
    ledger opening (steps authorize) = closing ∧
    closing.balance 7 0 = 0 ∧ closing.balance 7 1 = 25 * 10^26 ∧
    closing.supply 7 = opening.supply 7 ∧ Ledger.Backed closing ∧
    CodeC10PrincipalFrame.issue ctx actual event.window = some payment := by
  have hit := integerPayment ok CoverPayment.paid
  have paid := CoverPayment.ensures CoverPayment.paid
  have result := (settlement (payload x)).mpr paid
  exact ⟨hit.1,result.1,result.2,rfl,rfl,paid.supply 7,CoverPayment.closingBacked,hit.2.2.2⟩

theorem failures (bytes : Memory) :
    (select (batch bytes 3) short authorize = none ∧ ledger short (steps authorize) = short) ∧
    (select (batch bytes 3) opening (fun _ _ => false) = none ∧
      ledger opening (steps (fun _ _ => false)) = opening) ∧
    (select (batch bytes 3) closing authorize = none ∧ ledger closing (steps authorize) = closing) ∧
    select (batch bytes 2) opening authorize = none := by
  have spent : Ledger.run authorize closing [payment.op] = none :=
    CoverPayment.failure.mpr (.inr (.inr (by decide)))
  refine ⟨noPayment CoverPayment.shortfall bytes,noPayment CoverPayment.refused bytes,
    noPayment spent bytes,?_⟩
  rw [select,refused]
  rfl

open Lean in
run_elab do
  for name in #[`TagCover.outside,
      `TagCover.computed,
      `TagCover.decoded,
      `TagCover.recovered,
      `TagCover.sameTags,
      `TagCover.sameWords,
      `TagCover.equivalent,
      `TagCover.captured,
      `TagCover.reused,
      `TagCover.loadedAgain,
      `TagCover.refused,
      `TagCover.accepted,
      `TagCover.paymentSelected,
      `TagCover.installed,
      `TagCover.bytes84,
      `TagCover.reserved,
      `TagCover.shortHeap,
      `TagCover.distinct,
      `TagCover.integers,
      `TagCover.integerPayment,
      `TagCover.noPayment,
      `TagCover.settlement,
      `TagCover.funded,
      `TagCover.failures] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end TagCover
