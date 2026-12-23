/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalNames
import SoraSwap.CodeC10DlmmOrigin

/-!
Offline review of a complete principal trace, including nested writes.
Use the signer events and resolution of the reviewed journal. Reconstruct
the operation list and replay its host queue before screening every byte
interval of the joined operand records and adjacent reads.
-/
namespace SoraSwap.CodeC10PrincipalDisclosure
open CodeC10PrincipalPackets (read Captured captured)
open CodeC10PrincipalTree (Visit collect)
open CodeC10PrincipalValue (context)
open CodeC10PrincipalBatch (Policy prepare)
open CodeC10PrincipalLedger (verify Certified certified)
open CodeC10HostFrame (Request Word)
open CodeC10HostQueue (Input State Pricing change)
open CodeC10HostBatch (prepared)
open CodeC10GuestQueue (Settings replay reads requests Aligned)
open CodeC10GuestTree (Tree Principal Closed)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestJournal (windows Effects Corresponds)
open CodeC10GuestLedger (Exact Sound Receipt)
open CodeC10GuestDisclosure (Reads stream)
open CodeC10Exposure (Run Literals ops)
open CodeC10Queue (Valid Catalog)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodePublicFrame (Names)
open CodeC10DlmmOrigin (Guarded)
open MultiSigner (events ledger)
open StateCell (Codec)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

variable {n : Nat}

def joined (left right : Reads) (rows : List (List Bytes)) :=
  stream left ++ rows.flatten.flatten ++ stream right

def screen {p : SignerTimeline.Population} (es : List (SignerTimeline.Event p))
    (c : Codecs) (keys : Credentials) (idle : List Nat)
    (texts : List String) (left right : Reads) (rows : List (List Bytes)) : Option Bytes := do
  let raw := joined left right rows
  guard (left.all Prod.fst && right.all Prod.fst &&
    CodeC10Intervals.check c keys es idle texts raw)
  return raw

def check (names : Names n) (codec : Codec) (r : Run n Word) (fuel : Nat) (j : Invocation)
    (xs : List Tree) (ms : List Policy) (items : List (Input n)) (ps : List Principal)
    (s : State n) (query : Option Catalog) (fees : Pricing n)
    (c : Codecs) (keys : Credentials) (idle : List Nat)
    (texts : List String) (left right : Reads) : Option Bytes := do
  let us ← collect fuel j xs
  let ds ← prepare (context codec.profile codec.network r.d.resolve) us ms (items.map Input.origin)
  let rs ← reads (windows ps) ds
  guard (rs = requests items (ops r))
  let _ ← replay query fees s (windows ps) ds
  let rows ← us.mapM read
  guard (CodeC10PrincipalNames.canonical (context codec.profile codec.network r.d.resolve) names rows)
  screen (events r.xs) c keys idle texts left right rows

variable {r : Run n Word} {codec : Codec} {c : Codecs} {keys : Credentials}
    {idle : List Nat} {texts : List String} {left right : Reads}
    {rows : List (List Bytes)} {raw : Bytes} {us : List Visit} {ms : List Policy}
    {ds : List (Settings n)} {rs : List (Request n)}
    {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
    {names : Names n} {lit : Literals} {s : State n} {query : Option Catalog}
    {fees : Pricing n} {j : Invocation} {xs : List Tree} {ps : List Principal}
    {fuel : Nat} {items : List (Input n)}

structure Private (r : Run n Word) (c : Codecs) (keys : Credentials)
    (idle : List Nat) (texts : List String) (left right : Reads)
    (rows : List (List Bytes)) (raw : Bytes) : Prop where
  complete : ∀ f ∈ left ++ right, f.1 = true
  exact : raw = joined left right rows
  coverage : PrivateCoverage.Complete c keys (events r.xs) idle texts
  signers : Guarded r.d r.s r.xs c keys raw
  intervals : ∀ part, List.IsInfix part raw →
    CodeC10Slices.Safe c (events r.xs) idle texts part

theorem screened (source : CodeC10Exposure.Checked files bundle names lit r)
    (pass : screen (events r.xs) c keys idle texts left right rows = some raw) :
    Private r c keys idle texts left right rows raw := by
  simp only [screen,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at pass
  obtain ⟨_,ok,rfl⟩ := pass
  unfold guard at ok
  split at ok <;> rename_i allowed <;> try contradiction
  simp only [Bool.and_eq_true,List.all_eq_true] at allowed
  obtain ⟨⟨prior,after⟩,safe⟩ := allowed
  have coverage := (PrivateCoverage.scan_iff.mp
    (CodeC10Intervals.accepted.mp safe (joined left right rows) (by simp))).1
  have parts := fun part hit => CodeC10Intervals.safe safe (bs := part) hit
  refine ⟨?_,rfl,coverage,?_,parts⟩
  · intro f mem
    exact (List.mem_append.mp mem).elim (prior f) (after f)
  · intro batch hit
    obtain ⟨a,approval,signed⟩ := CodeC10DlmmOrigin.signed source.audit hit
    exact ⟨a,approval,signed,PrivateCoverage.includes_iff.mpr
      (coverage.2.1 _ (.inl signed.1)),fun part sub => ((parts part sub).1 _ (.inl signed.1)).1⟩

theorem global {ctx : CodeC10PrincipalValue.Context n} (data : Captured ctx us ms rs rows) :
    CodeC10GuestDirect.global rs = true := by
  apply List.all_eq_true.mpr
  intro req mem
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,fields,_⟩ := data.indexed i req hit
  exact Option.isNone_iff_eq_none.mpr fields.1

structure Accepted (names : Names n) (codec : Codec) (r : Run n Word) (fuel : Nat) (j : Invocation)
    (xs : List Tree) (ms : List Policy) (items : List (Input n)) (ps : List Principal)
    (s : State n) (query : Option Catalog) (fees : Pricing n) (c : Codecs)
    (keys : Credentials) (idle : List Nat) (texts : List String) (left right : Reads)
    (raw : Bytes) (us : List Visit) (ds : List (Settings n)) (rows : List (List Bytes))
    (t : State n) (charges : List Nat) : Prop where
  ordered : collect fuel j xs = some us
  windowsAt : us.map Visit.window = windows ps
  verified : Certified (context codec.profile codec.network r.d.resolve) fuel j xs ms
    items ps r s query fees ds
  capture : Captured (context codec.profile codec.network r.d.resolve) us ms
    (requests items (ops r)) rows
  identities : CodeC10PrincipalNames.Named (context codec.profile codec.network r.d.resolve)
    names (requests items (ops r)) rows
  privateBytes : Private r c keys idle texts left right rows raw
  opsAt : (requests items (ops r)).map Request.op = ops r
  count : rows.length = (ops r).length
  queued : replay query fees s (windows ps) ds = some (t,charges)
  receipt : Sound s r.s fees (windows ps) ds
    ⟨t,charges,requests items (ops r),ledger r.s r.xs⟩
  accounting : Exact r.s (ledger r.s r.xs) (ops r)
  admission : ∀ (auth : Ledger.Admit n),
    CodeC10GuestLedger.settle query fees auth s r.s (windows ps) ds =
      (Ledger.run auth r.s (ops r)).map fun bank =>
        Receipt.mk t charges (requests items (ops r)) bank

theorem refused {rows : List (List Bytes)} {t : State n} {charges : List Nat}
    (ok : Accepted names codec r fuel j xs ms items ps s query fees c keys idle texts left right raw
      us ds rows t charges)
    {auth : Ledger.Admit n} (denied : Ledger.run auth r.s (ops r) = none) :
    CodeC10GuestLedger.commit s r.s
      (CodeC10GuestLedger.settle query fees auth s r.s (windows ps) ds) = (s,r.s) := by
  rw [ok.admission,denied]
  rfl

theorem checked (journal : CodeC10GuestJournal.Verified files bundle table)
    (closed : Closed files bundle table j xs ps)
    (paired : Aligned Corresponds ps (items.map Input.event))
    (source : CodeC10Exposure.Checked files bundle names lit r)
    (order : items.map Input.event = r.calls) (ready : prepared r.d.resolve items)
    (valid : Valid change s.queued)
    (pass : check names codec r fuel j xs ms items ps s query fees c keys idle texts left right = some raw) :
    ∃ us ds rows t charges,
      Accepted names codec r fuel j xs ms items ps s query fees c keys idle texts left right raw
        us ds rows t charges := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
  obtain ⟨us,ordered,ds,init,rs,seen,u,eq,⟨t,charges⟩,paid,rows,data,_,spelling,safe⟩ := pass
  have effects := journal.ordered closed paired source order ready valid query fees
  have decoded : verify (context codec.profile codec.network r.d.resolve) fuel j xs ms items ps
      (ops r) = some ds := by
    simp only [verify,CodeC10PrincipalBatch.scan,ordered,Option.bind_eq_bind,
      Option.bind_some,init,seen]
    exact Option.bind_eq_some_iff.mpr ⟨u,eq,rfl⟩
  have proof := certified closed effects decoded
  obtain ⟨vs,visited,wins,checkedVisits⟩ := proof.visits
  cases Option.some.inj (visited.symm.trans ordered)
  have capture := captured checkedVisits data
  simp [guard] at spelling
  have named := CodeC10PrincipalNames.named capture spelling
  have scope := global capture
  have history : CodePublicLog.replay r.s (ops r) = some (ledger r.s r.xs) :=
    CodePublicLog.posted r.s r.xs
  have settled : CodeC10GuestLedger.settle query fees (fun _ _ => true) s r.s (windows ps) ds =
      some ⟨t,charges,requests items (ops r),ledger r.s r.xs⟩ :=
    CodeC10GuestLedger.accepted.mpr ⟨proof.decoded,scope,paid,by
      change Ledger.run _ _ ((requests items (ops r)).map Request.op) = _
      rw [effects.operations]
      exact history⟩
  have count := congrArg List.length effects.operations
  rw [List.length_map] at count
  refine ⟨us,ds,rows,t,charges,ordered,wins,proof,capture,named,screened source safe,effects.operations,
    capture.requests.trans count,paid,CodeC10GuestLedger.sound valid settled,
    CodeC10GuestLedger.exact history,?_⟩
  intro auth
  simp only [CodeC10GuestLedger.settle,proof.decoded,scope,guard,↓reduceIte,
    Option.bind_eq_bind,Option.bind_some,paid,effects.operations,Option.pure_def]
  cases Ledger.run auth r.s (ops r) <;> rfl

/-- Once the concrete reader and queue succeed, every record can be
    read back. The remaining decisions are exactly the name and
    disclosure checks. -/
theorem complete (closed : Closed files bundle table j xs ps)
    (effects : Effects r items ps s query fees)
    (verified : verify (context codec.profile codec.network r.d.resolve)
      fuel j xs ms items ps (ops r) = some ds)
    {t : State n} {charges : List Nat}
    (paid : replay query fees s (windows ps) ds = some (t,charges)) :
    ∃ us rows, collect fuel j xs = some us ∧
      Captured (context codec.profile codec.network r.d.resolve) us ms
        (requests items (ops r)) rows ∧
      check names codec r fuel j xs ms items ps s query fees c keys idle texts left right =
        if CodeC10PrincipalNames.canonical (context codec.profile codec.network r.d.resolve) names rows
        then screen (events r.xs) c keys idle texts left right rows else none := by
  have proof := certified closed effects verified
  obtain ⟨us,ordered,_,typed⟩ := proof.visits
  obtain ⟨rows,capture⟩ := CodeC10PrincipalPackets.complete typed
  refine ⟨us,rows,ordered,capture,?_⟩
  simp only [verify,CodeC10PrincipalBatch.scan,ordered,Option.bind_eq_bind,Option.bind_some,
    Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at verified
  obtain ⟨_,init,_,_,_,_,rfl⟩ := verified
  cases accepted : CodeC10PrincipalNames.canonical
      (context codec.profile codec.network r.d.resolve) names rows <;>
    simp [check,ordered,init,proof.decoded,paid,capture.all,guard,accepted,failure]

end SoraSwap.CodeC10PrincipalDisclosure
