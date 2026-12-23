/- SPDX-License-Identifier: Apache-2.0 -/
import C10VaultHistory
import SoraSwap.VaultBatchExamples

/-! Require the original native history and channel checks together
with exact postings, directory verification and vault disclosure policy. -/
namespace VaultReleaseCheck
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
open SignerTimeline (Population)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open WriterCredentials (outputs Confidential)
set_option Elab.async false
open VaultBatch (Registry Notice Ready)
open CodeC10VaultBook (Names)
open CodeC10VaultAudit (Frame Evidence Entry trusted)
open CodeVaultDirectory (Directory Later)
open VaultHistory (Audit replay)
open CodeC10VaultPrivacy (Private screen)

variable {n : Nat} {enc : Encoding} {chain : UInt16} {layout : Layout n} {protect : Users}
  {strict : Bool} {network : Bytes} {p : Population} {w endStore : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet} {rows : List Row}
  {forms : Codecs} {secrets : Credentials} {raw : Bytes} {idle : List Nat}
  {texts : List String} {order : List (Option Channel)}
variable {m v : Nat} {names : Names n v} {c : Registry n m v}
    {s t z : Directory n m v} {db : StatePoint.Store} {fs : List Frame}
    {rs : List (Notice n m v)} {r : Notice n m v}
    {root : StateRoot.Word} {es : List Evidence}

def release (enc : Encoding) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet)
    (names : Names n v) (c : Registry n m v) (s : Directory n m v) (bs : List (Batch n))
    (rows : List Row) (order : List (Option Channel)) (root : StateRoot.Word)
    (es : List Evidence) :=
  (WriterChannels.release enc s.ledger steps forms secrets idle texts ps rows order).filter fun bytes =>
    (replay names c s root bs rows es).isSome &&
      (outputs bytes ps order).all (screen forms names c es)

theorem accepted :
    release enc steps forms secrets idle texts ps names c s bs rows order root es = some raw ↔
    WriterChannels.release enc s.ledger steps forms secrets idle texts ps rows order = some raw ∧
    (∃ z rs, replay names c s root bs rows es = some (z,rs)) ∧
    ∀ out ∈ outputs raw ps order, Private forms names c es out := by
  simp only [release,Option.filter_eq_some_iff,Bool.and_eq_true,Option.isSome_iff_exists,
    Prod.exists,List.all_eq_true,CodeC10VaultPrivacy.screened]

theorem secured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs)
    (pass : release enc steps forms secrets idle texts ps names c s bs rows order
      (StatePoint.commitment db) (fs.map Frame.data) = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s.ledger w endStore steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    ∃ z rs, replay names c s (StatePoint.commitment db) bs rows (fs.map Frame.data) = some (z,rs) ∧
      Audit names c s db bs rows fs rs z ∧ z.ledger = ledger s.ledger steps ∧
      Ready c z ∧ Later c.cfg s z ∧ FundingJournal.Journal s.ledger z.ledger (bs.flatMap Batch.ops) ∧
      (∀ out ∈ outputs raw ps order, WriterChannels.Protected p steps forms secrets idle texts rows out ∧
        Private forms names c (fs.map Frame.data) out) := by
  obtain ⟨channel,⟨z,rs,run⟩,hidden⟩ := accepted.mp pass
  obtain ⟨funded,pub,all⟩ := WriterChannels.secured history channel
  obtain ⟨checked,closed⟩ := VaultHistory.audited history ready rfl trust run
  obtain ⟨_,valid,later,journal⟩ := VaultHistory.later checked
  exact ⟨funded,pub,z,rs,run,checked,closed,valid,later,journal,
    fun out mem => ⟨all out mem,hidden out mem⟩⟩

/-- Amounts may be public in the ledger frames. Require credential protection
on every selected channel, and the full argument and vault disclosure checks
on the captured response. The stricter release policy above remains separate. -/
def receipt (enc : Encoding) (steps : List (Step p n)) (forms : Codecs)
    (secrets : Credentials) (idle : List Nat) (texts : List String) (ps : List Packet)
    (names : Names n v) (c : Registry n m v) (s : Directory n m v) (bs : List (Batch n))
    (rows : List Row) (order : List (Option Channel)) (root : StateRoot.Word)
    (es : List Evidence) :=
  (WriterCredentials.release enc s.ledger steps forms secrets idle texts ps rows order).filter
    fun bytes => (replay names c s root bs rows es).isSome && screen forms names c es bytes

theorem admitted :
    receipt enc steps forms secrets idle texts ps names c s bs rows order root es = some raw ↔
    WriterCredentials.release enc s.ledger steps forms secrets idle texts ps rows order = some raw ∧
    (∃ z rs, replay names c s root bs rows es = some (z,rs)) ∧
    Private forms names c es raw := by
  simp only [receipt,Option.filter_eq_some_iff,Bool.and_eq_true,Option.isSome_iff_exists,
    Prod.exists,CodeC10VaultPrivacy.screened]

theorem stricter
    (pass : release enc steps forms secrets idle texts ps names c s bs rows order root es = some raw) :
    receipt enc steps forms secrets idle texts ps names c s bs rows order root es = some raw := by
  obtain ⟨selected,ok,all⟩ := accepted.mp pass
  exact admitted.mpr ⟨(WriterChannels.accepted.mp selected).1,ok,all _ List.mem_cons_self⟩

theorem captured
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (ready : Ready c s) (trust : trusted db fs)
    (pass : receipt enc steps forms secrets idle texts ps names c s bs rows order
      (StatePoint.commitment db) (fs.map Frame.data) = some raw) :
    NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes enc chain layout
      protect strict network p s.ledger w endStore steps ts bs ps forms secrets ∧
    Published chain bs rows raw ∧
    (∀ out ∈ outputs raw ps order, Confidential p (events steps) forms secrets idle texts rows out) ∧
    WriterChannels.Protected p steps forms secrets idle texts rows raw ∧
    Private forms names c (fs.map Frame.data) raw ∧
    ∃ z rs, replay names c s (StatePoint.commitment db) bs rows (fs.map Frame.data) = some (z,rs) ∧
      Audit names c s db bs rows fs rs z ∧ z.ledger = ledger s.ledger steps ∧
      Ready c z ∧ Later c.cfg s z ∧ FundingJournal.Journal s.ledger z.ledger (bs.flatMap Batch.ops) := by
  obtain ⟨channel,⟨z,rs,run⟩,hidden⟩ := admitted.mp pass
  obtain ⟨funded,pub,_⟩ := WriterCredentials.audited history channel
  obtain ⟨checked,closed⟩ := VaultHistory.audited history ready rfl trust run
  obtain ⟨_,valid,later,journal⟩ := VaultHistory.later checked
  have all : ∀ out ∈ outputs raw ps order,
      Confidential p (events steps) forms secrets idle texts rows out :=
    fun _ h => WriterCredentials.confidential history channel h
  have each := (NativeC10WriterStream.sound abiChecked (WriterCredentials.accepted.mp channel).1).2.2
  exact ⟨funded,pub,all,⟨all _ List.mem_cons_self,each⟩,hidden,
    z,rs,run,checked,closed,valid,later,journal⟩

/-- The signed quantity of a deposit or redemption request already
occurs in the ledger frame. An all-channel secrecy policy must refuse. -/
theorem publicQuantity {j : Nat}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (audit : Audit names c s db bs rows fs rs z)
    (hit : rs[j]? = some r)
    (paid : (∃ q, r.op = .deposit q) ∨ (∃ i q, r.op = .request i q)) :
    WriterChannels.release enc s.ledger steps forms secrets idle texts ps rows order = none := by
  obtain ⟨_,_,_,b,a,_,batchAt,rowAt,_,_,_,step,_⟩ := VaultHistory.indexed audit hit
  obtain ⟨tr,observed⟩ := step.receipt
  have exposure : ∃ k q, r.ticket.args.lookup k = some (AssetNumber.magnitude q) ∧
      ∃ op ∈ b.ops, op.action = .mint r.actor q ∨ op.action = .burn r.actor q := by
    obtain ⟨_,call,_,rfl,entry⟩ := step.settled
    simp only [PostedHistory.batch,entry.principal]
    have fields := entry.paid.approved.2.2.2.2
    rcases paid with ⟨q,op⟩ | ⟨i,q,op⟩
    · rw [op] at fields ⊢
      cases path : r.route <;> simp only [path,VaultPosted.Fields] at fields <;> try contradiction
      exact ⟨"amount",q,fields.2,_,List.mem_cons_of_mem _ List.mem_cons_self,.inl rfl⟩
    · rw [op] at fields ⊢
      cases path : r.route <;> simp only [path,VaultPosted.Fields] at fields <;> try contradiction
      exact ⟨"shares",q,fields.2.2,_,List.mem_cons_self,.inr rfl⟩
  obtain ⟨key,q,field,op,mem,leg⟩ := exposure
  have arg : (key,AssetNumber.magnitude q) ∈ r.ticket.args := by
    obtain ⟨_,_,eq,_⟩ := List.lookup_eq_some_iff.mp field
    rw [eq]
    exact List.mem_append_right _ List.mem_cons_self
  have echoed := WriterChannels.frameAmount history (List.mem_of_getElem? batchAt) mem leg
  cases ans : WriterChannels.release enc s.ledger steps forms secrets idle texts ps rows order with
  | none => rfl
  | some value =>
    have secure := (WriterChannels.secured history ans).2.2
      (CodeC10Privacy.stream .frame ps) (WriterCredentials.included (some .frame))
    have all := secure.each a (List.mem_of_getElem? rowAt) tr r.ticket observed
    have full : List.IsInfix (CodeC10Privacy.stream .frame ps) (CodeC10Privacy.stream .frame ps) :=
      ⟨[],[],by simp⟩
    exact (all.full.arguments.text arg full .literal full echoed).elim

theorem unavailable {j : Nat}
    (history : Linked compiled registryCodes bundle targetCalls signingBytes enc chain layout protect
      strict network p s.ledger w endStore steps ts bs ps rows)
    (audit : Audit names c s db bs rows fs rs z) (hit : rs[j]? = some r)
    (paid : (∃ q, r.op = .deposit q) ∨ (∃ i q, r.op = .request i q)) :
    release enc steps forms secrets idle texts ps names c s bs rows order root es = none := by
  rw [release,publicQuantity history audit hit paid]
  rfl

theorem indexed {j : Nat} {selected : List Bytes}
    (audit : Audit names c s db bs rows fs rs z)
    (privacy : ∀ out ∈ selected, WriterChannels.Protected p steps forms secrets idle texts rows out ∧
      Private forms names c (fs.map Frame.data) out) (hit : rs[j]? = some r) :
    ∃ t u w b a f d x, bs[j]? = some b ∧ rows[j]? = some a ∧ fs[j]? = some f ∧
      (db :: fs.map Frame.db)[j]? = some w ∧
      NativeC10DlmmRead.policy n a = some d ∧ b = PostedHistory.batch x ∧
      Entry names c t u w f a.codec d x r ∧
      Later c.cfg s t ∧ Later c.cfg u z ∧
      ∀ out ∈ selected, Secured a r.ticket out ∧
        (∀ point ∈ f.prior ++ f.after, CodeC10IntervalOutput.Hidden [point.path] out ∧
          ∀ bytes, point.answer.result = some bytes → CodeC10IntervalOutput.Hidden [bytes] out) := by
  obtain ⟨t,u,w,b,a,f,batch,row,frame,root,pre,head,post⟩ := VaultHistory.indexed audit hit
  obtain ⟨d,x,policy,eq,checked⟩ := head.settled
  obtain ⟨tr,receipt⟩ := head.receipt
  refine ⟨t,u,w,b,a,f,d,x,batch,row,frame,root,policy,eq,checked,
    (VaultHistory.later pre).2.2.1,(VaultHistory.later post).2.2.1,?_⟩
  intro out mem
  obtain ⟨all,secret⟩ := privacy out mem
  exact ⟨all.each a (List.mem_of_getElem? row) tr _ receipt,fun _ seen =>
    CodeC10VaultPrivacy.opening secret (List.mem_of_getElem? frame) seen⟩

theorem rejected (bad : bs.length ≠ es.length ∨ rows.length ≠ es.length) :
    release enc steps forms secrets idle texts ps names c s bs rows order root es = none := by
  cases h : release enc steps forms secrets idle texts ps names c s bs rows order root es with
  | none => rfl
  | some _ =>
    obtain ⟨_,⟨_,_,ok⟩,_⟩ := accepted.mp h
    obtain ⟨one,two,three⟩ := VaultHistory.counts ok
    exact (bad.elim (· (one.trans three.symm)) (· (two.trans three.symm))).elim

theorem withheld {out part : Bytes}
    (pass : WriterChannels.release enc s.ledger steps forms secrets idle texts ps rows order = some raw)
    (sensitive : part ∈ CodeC10VaultPrivacy.needles forms names c es)
    (selected : out ∈ outputs raw ps order) (echo : List.IsInfix part out) :
    release enc steps forms secrets idle texts ps names c s bs rows order root es = none := by
  cases h : release enc steps forms secrets idle texts ps names c s bs rows order root es with
  | none => rfl
  | some _ =>
    obtain ⟨same,_,proof⟩ := accepted.mp h
    cases Option.some.inj (pass.symm.trans same)
    exact Bool.noConfusion ((CodeC10VaultPrivacy.denied sensitive echo).symm.trans
      (CodeC10VaultPrivacy.screened.mpr (proof out selected)))


/-- A vault name split over two selected streams may become visible
only after decoding the concatenation. -/
def sample (first last : String) (order : List (Option Channel)) :=
  let names : Names 3 2 := ⟨fun _ => "alice",fun _ => "asset",fun _ => 0⟩
  let views := outputs (ClientEcho.utf8 first) [(.transfer,some ([last],[]))] order
  views.all (screen CodeC10IntervalChecks.codecs names VaultBatchExamples.registry [])

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem boundaries :
    sample "po" "ol" [] = true ∧
    sample "po" "ol" [some .publication,none] = true ∧
    sample "po" "ol" [none,some .publication] = false ∧
    sample "po\\u00" "6fl" [none,some .combined] = false ∧
    sample "ali" "ce" [none,some .combined] = false := by
  decide +kernel


def payments (c : Registry n m v) (r : Notice n m v) :=
  VaultJournal.postings (c.cfg r.vault) r.event

theorem principal (audit : Audit names c s db bs rows fs rs z) :
    NativeC10Funding.principal bs = rs.flatMap (payments c) := by
  induction audit with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨_,_,_,rfl,entry⟩ := head.settled
    rw [NativeC10Funding.principal,List.flatMap_cons,List.flatMap_cons]
    exact congr (congrArg List.append entry.paid.exactOps) ih

theorem localIndex {j offset : Nat} {op : Ledger.Op n}
    (hit : rs[j]? = some r) (localHit : (payments c r)[offset]? = some op) :
    (rs.flatMap (payments c))[((rs.take j).flatMap (payments c)).length + offset]? = some op := by
  induction rs generalizing j with
  | nil => simp at hit
  | cons a rs ih =>
    cases j with
    | zero =>
      cases Option.some.inj hit
      simpa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp localHit).choose] using localHit
    | succ j =>
      rw [List.take_succ_cons,List.flatMap_cons,List.flatMap_cons,List.length_append,Nat.add_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
      exact ih hit

theorem occurrence {j offset : Nat} {op : Ledger.Op n}
    (funded : NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes
      enc chain layout protect strict network p s.ledger w endStore steps ts bs ps forms secrets)
    (audit : Audit names c s db bs rows fs rs z)
    (closing : z.ledger = ledger s.ledger steps)
    (hit : rs[j]? = some r) (localHit : (payments c r)[offset]? = some op) :
    let i := ((rs.take j).flatMap (payments c)).length + offset
    (NativePosting.selected ts)[i]? = some (layout.event op) ∧
    FundingReport.Effect s.ledger z.ledger (rs.flatMap (payments c)) i op ∧
    NativeC10Operations.Explained compiled registryCodes bundle targetCalls signingBytes enc chain
      layout protect strict network p s.ledger steps bs ps forms secrets
      ((NativePosting.selected ts).take i) (layout.event op) ((NativePosting.selected ts).drop (i+1)) := by
  have atOp := localIndex hit localHit
  rw [← principal audit] at atOp
  obtain ⟨native,cash,source⟩ := funded.position _ _ atOp
  rw [principal audit,← closing] at cash
  exact ⟨native,cash,source⟩

/-- Include operations for the specified vault only. A claim counts as
a retired obligation even when custody is itself the claimant. -/
def gross (k : Fin v) (measure : Vault.Event n m → Nat) (rs : List (Notice n m v)) :=
  (rs.map fun a => if a.vault = k then measure a.event else 0).sum

def inflow : Vault.Event n m → Nat
  | .deposit _ q => q
  | _ => 0

def burned : Vault.Event n m → Nat
  | .request _ _ q => q
  | _ => 0

def retiredAmount : Vault.Event n m → Nat
  | .claim _ _ q => q
  | _ => 0

def Changes (s z : Directory n m v) (k : Fin v) (rs : List (Notice n m v)) :=
  (z.totals k).assets + gross k burned rs = (s.totals k).assets + gross k inflow rs ∧
  (z.totals k).pending + gross k retiredAmount rs = (s.totals k).pending + gross k burned rs

theorem changesOne {a : Row} {f : Frame} {b : Batch n}
    (row : VaultHistory.Match names c s t db b a f r) (k : Fin v) : Changes s t k [r] := by
  obtain ⟨_,_,_,_,entry⟩ := row.settled
  by_cases h : r.vault = k
  · subst k
    have e := entry.economics.payment
    have effect := entry.economics.effect
    cases action : r.op <;>
      simp only [action,VaultAmounts.Effect] at effect <;>
      simp only [Changes,gross,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        ite_true,e,action,VaultAmounts.event,inflow,burned,retiredAmount,Nat.add_zero] <;>
      simp only [CodeVaultDirectory.project] at effect ⊢ <;>
      obtain ⟨_,_,_,_,_,_,_,_,_⟩ := effect <;> omega
  · have frame := entry.paid.other k (Ne.symm h)
    have a := congrArg Vault.State.assets frame
    have p := congrArg Vault.State.pending frame
    simp only [CodeVaultDirectory.project] at a p
    simp [Changes,gross,h,a,p]

theorem changes (audit : Audit names c s db bs rows fs rs z) (k : Fin v) :
    Changes s z k rs := by
  induction audit with
  | nil => simp [Changes,gross]
  | cons head _ ih =>
    have step := changesOne head k
    simp only [Changes,gross,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
      at step ih ⊢
    omega

structure Reconciled (c : Registry n m v) (s z : Directory n m v) (k : Fin v)
    (rs : List (Notice n m v)) : Prop where
  amounts : Changes s z k rs
  supply : z.ledger.supply (c.cfg k).share + gross k burned rs =
    s.ledger.supply (c.cfg k).share + gross k inflow rs
  budget : (z.totals k).assets + (z.totals k).pending + gross k retiredAmount rs =
    (s.totals k).assets + (s.totals k).pending + gross k inflow rs
  backed : (z.totals k).assets + (z.totals k).pending ≤
    z.ledger.balance (c.cfg k).underlying (c.cfg k).custody

theorem reconciled (audit : Audit names c s db bs rows fs rs z) (k : Fin v) :
    Reconciled c s z k rs := by
  have pre := ((VaultHistory.later audit).1.2 k).sound
  have post := ((VaultHistory.later audit).2.1.2 k).sound
  have opening : s.ledger.supply (c.cfg k).share = (s.totals k).assets :=
    pre.supply.trans pre.oneToOne.symm
  have closing : z.ledger.supply (c.cfg k).share = (z.totals k).assets :=
    post.supply.trans post.oneToOne.symm
  obtain ⟨assets,pending⟩ := changes audit k
  exact ⟨⟨assets,pending⟩,by rw [opening,closing,assets],by omega,post.custody⟩

theorem prefixBudget (audit : Audit names c s db bs rows fs rs z) (k : Fin v) (i : Nat) :
    ∃ t, Audit names c s db (bs.take i) (rows.take i) (fs.take i) (rs.take i) t ∧
      Reconciled c s t k (rs.take i) ∧
      gross k retiredAmount (rs.take i) ≤ (s.totals k).pending + gross k burned (rs.take i) := by
  suffices existsPrefix : ∃ t, Audit names c s db (bs.take i) (rows.take i) (fs.take i)
      (rs.take i) t by
    obtain ⟨t,pre⟩ := existsPrefix
    exact ⟨t,pre,reconciled pre k,by have h := (changes pre k).2; omega⟩
  induction audit generalizing i with
  | nil ready => simp only [List.take_nil]; exact ⟨_,.nil ready⟩
  | cons head tail ih =>
    cases i with
    | zero => exact ⟨_,.nil (VaultHistory.later (.cons head tail)).1⟩
    | succ j =>
      obtain ⟨t,pre⟩ := ih j
      exact ⟨t,.cons head pre⟩


def startAt (c : Registry n m v) (rs : List (Notice n m v)) (j : Nat) :=
  ((rs.take j).flatMap (payments c)).length

def Posted (layout : Layout n) (s z : Directory n m v) (c : Registry n m v)
    (rs : List (Notice n m v)) (ts : List Tagged) (i : Nat) (op : Ledger.Op n) :=
  (NativePosting.selected ts)[i]? = some (layout.event op) ∧
  FundingReport.Effect s.ledger z.ledger (rs.flatMap (payments c)) i op

theorem postingOrder {k j offset : Nat} {op : Ledger.Op n}
    (early : k < j) (hit : rs[k]? = some r) (leg : (payments c r)[offset]? = some op) :
    startAt c rs k + offset < startAt c rs j := by
  have take : (rs.take j)[k]? = some r := by rwa [List.getElem?_take_of_lt early]
  have found := localIndex take leg
  rw [List.take_take,Nat.min_eq_left (Nat.le_of_lt early)] at found
  exact (List.getElem?_eq_some_iff.mp found).choose

theorem paymentsAt {b : Batch n} {j : Nat} (audit : Audit names c s db bs rows fs rs z)
    (hit : rs[j]? = some r) (atBatch : bs[j]? = some b) :
    payments c r = b.ops := by
  obtain ⟨_,_,_,_,_,_,same,_,_,_,_,head,_⟩ := VaultHistory.indexed audit hit
  cases Option.some.inj (same.symm.trans atBatch)
  obtain ⟨_,_,_,rfl,entry⟩ := head.settled
  exact entry.paid.exactOps.symm

variable (funded : NativeC10Funding.Audited compiled registryCodes bundle targetCalls signingBytes
    enc chain layout protect strict network p s.ledger w endStore steps ts bs ps forms secrets)
  (audit : Audit names c s db bs rows fs rs z)
  (closing : z.ledger = ledger s.ledger steps)

include funded audit closing in
theorem depositOrder {j q : Nat} (hit : rs[j]? = some r) (op : r.op = .deposit q) :
    let cfg := c.cfg r.vault
    Posted layout s z c rs ts (startAt c rs j) ⟨cfg.underlying,.transfer r.actor cfg.custody q⟩ ∧
    Posted layout s z c rs ts (startAt c rs j + 1) ⟨cfg.share,.mint r.actor q⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,head,_⟩ := VaultHistory.indexed audit hit
  obtain ⟨_,_,_,_,entry⟩ := head.settled
  have eq := entry.economics.payment
  rw [op,VaultAmounts.event] at eq
  have left := occurrence (offset := 0)
    (op := ⟨(c.cfg r.vault).underlying,.transfer r.actor (c.cfg r.vault).custody q⟩)
    funded audit closing hit (by rw [payments,eq]; rfl)
  have right := occurrence (offset := 1) (op := ⟨(c.cfg r.vault).share,.mint r.actor q⟩)
    funded audit closing hit (by rw [payments,eq]; rfl)
  exact ⟨⟨left.1,left.2.1⟩,right.1,right.2.1⟩

include funded audit closing in
theorem redemptionOrder {i : Fin m} {j : Nat} (vacant : s.rows i = none)
    (hit : rs[j]? = some r) (op : r.op = .claim i) :
    let cfg := c.cfg r.vault
    ∃ k q due, 0 < q ∧ due ≤ r.height ∧ k < j ∧
      VaultHistory.Burn c s bs rs i r.vault r.actor q due k ∧
      startAt c rs k < startAt c rs j ∧
      Posted layout s z c rs ts (startAt c rs k) ⟨cfg.share,.burn r.actor q⟩ ∧
      Posted layout s z c rs ts (startAt c rs j) ⟨cfg.underlying,.transfer cfg.custody r.actor q⟩ := by
  obtain ⟨q,due,b,pos,time,_,claimAt,payout,k,lt,burn⟩ :=
    VaultHistory.fundedClaim audit vacant hit op
  refine ⟨k,q,due,pos,time,lt,burn,?_⟩
  obtain ⟨a,d,notice,request,_,_,_,_,_,debit,_⟩ := burn
  have first : (payments c a)[0]? = some ⟨(c.cfg r.vault).share,.burn r.actor q⟩ := by
    rw [paymentsAt audit notice request,debit]; rfl
  have second : (payments c r)[0]? =
      some ⟨(c.cfg r.vault).underlying,.transfer (c.cfg r.vault).custody r.actor q⟩ := by
    rw [paymentsAt audit hit claimAt,payout]; rfl
  have left := occurrence funded audit closing notice first
  have right := occurrence funded audit closing hit second
  exact ⟨postingOrder lt notice first,⟨left.1,left.2.1⟩,right.1,right.2.1⟩


open Lean in
run_elab do
  for name in #[`VaultReleaseCheck.accepted,
      `VaultReleaseCheck.secured,
      `VaultReleaseCheck.indexed,
      `VaultReleaseCheck.rejected,
      `VaultReleaseCheck.withheld,
      `VaultReleaseCheck.boundaries,
      `VaultReleaseCheck.principal,
      `VaultReleaseCheck.localIndex,
      `VaultReleaseCheck.occurrence,
      `VaultReleaseCheck.changesOne,
      `VaultReleaseCheck.changes,
      `VaultReleaseCheck.reconciled,
      `VaultReleaseCheck.prefixBudget,
      `VaultReleaseCheck.postingOrder,
      `VaultReleaseCheck.paymentsAt,
      `VaultReleaseCheck.depositOrder,
      `VaultReleaseCheck.redemptionOrder,
      `VaultReleaseCheck.admitted,
      `VaultReleaseCheck.stricter,
      `VaultReleaseCheck.captured,
      `VaultReleaseCheck.publicQuantity,
      `VaultReleaseCheck.unavailable] do
    unless (← getConstInfo name).isTheorem do throwError "expected theorem {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end VaultReleaseCheck
