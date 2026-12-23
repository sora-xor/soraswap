/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.SignerProcess

/-!
Temporary signing descriptors across calls. A table slot contains a file
origin and the bytes actually written. The origin records the argument
position at acquisition. Equal byte strings can have different origins.

Assume a stable parent table, fresh distinct temporary descriptors within
each stage, faithful writes, close operations and child descriptor filtering.
The stage ends after stack unwinding, including an exception from the child.
There is no claim about failed closes, process termination before unwinding,
concurrent rebinding, external file accesses, or memory erasure.
-/
namespace SoraSwap.SigningCustody

open SigningFiles (Bytes Attempt Chunk Sample stage)
open SigningBoundary (Seed der contents)
open SigningResult.Projection (publicDer RunTool)
open SignerProcess (Parent Child Ready stageChild launch args Realized Log)

inductive Origin where
  | ambient | privateDer | signingMessage | publicKey | verifyingMessage | signature | extra
  deriving DecidableEq

inductive Phase where
  | sign | verify

def origin : Phase → Nat → Origin
  | .sign,0 => .privateDer
  | .sign,1 => .signingMessage
  | .verify,0 => .publicKey
  | .verify,1 => .verifyingMessage
  | .verify,2 => .signature
  | _,_ => .extra

structure File where
  source : Origin
  bytes : Bytes

abbrev Binding := Nat × File
abbrev Table := Nat → Option File

def put (t : Table) (fd : Nat) (value : Option File) : Table :=
  fun k => if k = fd then value else t k

def install (t : Table) : List Binding → Table
  | [] => t
  | (fd,f) :: rest => install (put t fd (some f)) rest

def closeAll (t : Table) : List Nat → Table
  | [] => t
  | fd :: rest => closeAll (put t fd none) rest

/-- A missing slot prevents handoff. No inherited parent file is selected
    outside the explicit descriptor list. -/
def select (t : Table) : List Nat → Option (List Binding)
  | [] => some []
  | fd :: rest => do
    let f ← t fd
    let tail ← select t rest
    return (fd,f) :: tail

variable {uid : Nat} {xs ys : List (Attempt uid)} {t : Table} {ds : List Nat}
  {bindings : List Binding} {data : List Bytes} {φ : Phase}

def opened (φ : Phase) (i : Nat) : List (Attempt uid) → List Binding
  | [] | .unavailable :: _ => []
  | .opened fd _ chunks out _ :: tail =>
    (fd,⟨origin φ i,chunks.flatMap Chunk.bytes⟩) ::
      match out with
      | none => []
      | some _ => opened φ (i+1) tail

def files (φ : Phase) (i : Nat) : List Bytes → List File
  | [] => []
  | bytes :: tail => ⟨origin φ i,bytes⟩ :: files φ (i+1) tail

def vacant (t : Table) (xs : List (Attempt uid)) :=
  ∀ fd ∈ (stage xs).acquired, t fd = none

def mounted (t : Table) (φ : Phase) (xs : List (Attempt uid)) :=
  install t (opened φ 0 xs)

def after (t : Table) (φ : Phase) (xs : List (Attempt uid)) :=
  closeAll (mounted t φ xs) (stage xs).closed

def pass (t : Table) (φ : Phase) (xs : List (Attempt uid)) :=
  (stage xs).passed.bind (select (mounted t φ xs))

def descriptor (b : Binding) := (b.1,b.2.bytes)

def child (t : Table) (φ : Phase) (xs : List (Attempt uid)) (p : Parent) (tool : String) :=
  (pass t φ xs).map fun bs =>
    launch p .openssl (args tool (bs.map Prod.fst)) [] (bs.map descriptor)

theorem acquired (φ : Phase) (i : Nat) (xs : List (Attempt uid)) :
    (opened φ i xs).map Prod.fst = (stage xs).acquired := by
  induction xs generalizing i with
  | nil => rfl
  | cons a rest ih =>
    cases a with
    | unavailable => rfl
    | opened fd bytes chunks out writes => cases out <;> simp [opened,stage,ih]

theorem untouched (t : Table) (bs : List Binding) {k : Nat} (absent : k ∉ bs.map Prod.fst) :
    install t bs k = t k := by
  induction bs generalizing t with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨fd,f⟩ := b
    simp only [List.map_cons,List.mem_cons,not_or] at absent
    rw [install,ih _ absent.2]
    exact ite_eq_right absent.1

theorem installed (t : Table) (distinct : (bindings.map Prod.fst).Nodup) :
    ∀ b ∈ bindings, install t bindings b.1 = some b.2 := by
  induction bindings generalizing t with
  | nil => simp
  | cons b rest ih =>
    obtain ⟨fd,f⟩ := b
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    intro b seen
    rcases List.mem_cons.mp seen with rfl | later
    · rw [install,untouched _ _ absent]
      exact ite_eq_left rfl
    · exact ih _ tail _ later

theorem unwind (distinct : (bindings.map Prod.fst).Nodup)
    (fresh : ∀ k ∈ bindings.map Prod.fst, t k = none) :
    closeAll (install t bindings) (bindings.map Prod.fst).reverse = t := by
  induction bindings generalizing t with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨fd,f⟩ := b
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp distinct
    have next : ∀ k ∈ rest.map Prod.fst, put t fd (some f) k = none := by
      intro k seen
      have diff : k ≠ fd := fun eq => absent (eq ▸ seen)
      rw [put,ite_eq_right diff]
      exact fresh _ (List.mem_cons_of_mem _ seen)
    have append (u : Table) (ds : List Nat) :
        closeAll u (ds ++ [fd]) = put (closeAll u ds) fd none := by
      induction ds generalizing u with
      | nil => rfl
      | cons k ds more => exact more _
    rw [install,List.map_cons,List.reverse_cons,append,ih tail next]
    funext k
    by_cases eq : k = fd
    · subst k
      simpa [put] using (fresh fd (.head _)).symm
    · simp [put,eq]

/-- The recorded close order restores the entire table even when
    acquisition stopped at an interrupted write or unavailable input. -/
theorem restored (φ : Phase) (distinct : (stage xs).acquired.Nodup) (fresh : vacant t xs) :
    after t φ xs = t := by
  unfold after mounted
  rw [SigningFiles.cleanup,← acquired φ 0]
  exact unwind (by rwa [acquired]) (by rw [acquired]; exact fresh)

theorem written (φ : Phase) (i : Nat) (xs : List (Attempt uid)) :
    ∀ b ∈ opened φ i xs, ∃ payload chunks out writes rest,
      Attempt.opened b.1 payload chunks out writes ∈ xs ∧
      b.2.bytes = chunks.flatMap Chunk.bytes ∧ b.2.bytes ++ rest = payload := by
  induction xs generalizing i with
  | nil => simp [opened]
  | cons a tail ih =>
    cases a with
    | unavailable => simp [opened]
    | opened fd payload chunks out writes =>
      intro b mem
      rw [opened.eq_def] at mem
      rcases List.mem_cons.mp mem with rfl | later
      · obtain ⟨rest,eq⟩ := (SigningFiles.checked_prefix writes).1
        exact ⟨_,_,_,writes,rest,.head _,rfl,eq⟩
      · cases out with
        | none => contradiction
        | some _ =>
          obtain ⟨_,_,_,w,rest,hit,bytes,eq⟩ := ih _ b later
          exact ⟨_,_,_,w,rest,List.mem_cons_of_mem _ hit,bytes,eq⟩

theorem selected (hit : ∀ b ∈ bindings, t b.1 = some b.2) :
    select t (bindings.map Prod.fst) = some bindings := by
  induction bindings with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨fd,f⟩ := b
    have head : t fd = some f := hit _ (.head _)
    rw [List.map_cons,select,head,ih (fun _ mem => hit _ (List.mem_cons_of_mem _ mem))]
    rfl

theorem passed (t : Table) (φ : Phase) (distinct : (stage xs).acquired.Nodup)
    (sent : (stage xs).passed = some ds) : pass t φ xs = some (opened φ 0 xs) := by
  have ids := (SigningFiles.handoff _ sent).1
  rw [pass,sent,Option.bind_some,ids,← acquired φ 0]
  exact selected (installed t (by rwa [acquired]))

theorem transferred (φ : Phase) (i : Nat) (sent : (stage xs).passed = some ds) :
    (opened φ i xs).map Prod.snd = files φ i (xs.map contents) ∧
    (opened φ i xs).map descriptor = ds.zip (xs.map contents) := by
  induction xs generalizing i ds with
  | nil => simp [stage] at sent; simp [opened,files,sent]
  | cons a tail ih =>
    cases a with
    | unavailable => simp [stage] at sent
    | opened fd payload chunks out writes =>
      cases out with
      | none => simp [stage] at sent
      | some _ =>
        obtain ⟨rest,ok,rfl⟩ := Option.map_eq_some_iff.mp sent
        obtain ⟨one,two⟩ := ih (i+1) ok
        simp only [opened,files,List.map_cons,one,two,List.zip_cons_cons]
        exact ⟨rfl,rfl⟩

/-- Compare the child derived from explicit table lookups with the
    existing process model, including the absence of a partial launch. -/
theorem child_eq (t : Table) (φ : Phase) (p : Parent) (tool : String)
    (distinct : (stage xs).acquired.Nodup) : child t φ xs p tool = stageChild p tool xs := by
  cases sent : (stage xs).passed with
  | none => simp [child,pass,stageChild,sent]
  | some ds =>
    rw [child,passed t φ distinct sent,stageChild,sent,Option.map_some,Option.map_some,
      acquired,← (SigningFiles.handoff _ sent).1,(transferred φ 0 sent).2]

theorem interrupted (φ : Phase) (p : Parent) (tool : String) (distinct : (stage xs).acquired.Nodup)
    (fresh : vacant t xs) (failed : (stage xs).passed = none) :
    pass t φ xs = none ∧ child t φ xs p tool = none ∧ after t φ xs = t := by
  exact ⟨by simp [pass,failed],by simp [child,pass,failed],restored φ distinct fresh⟩

theorem admitted (ready : Ready data xs) (got : pass t φ xs = some bindings) :
    bindings.map Prod.snd = files φ 0 data ∧ (bindings.map Prod.fst).Nodup ∧
    (∀ b ∈ bindings, 2 < b.1 ∧ mounted t φ xs b.1 = some b.2) ∧
    ∀ p tool, stageChild p tool xs =
      some ⟨args tool (bindings.map Prod.fst),[],none,.pipe,.discard,bindings.map descriptor⟩ := by
  obtain ⟨ds,sent,_⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨exactData,above⟩ := SignerProcess.prepared ready.1 sent
  have eq := Option.some.inj (got.symm.trans (passed t φ ready.2 sent))
  subst bindings
  have distinct : ((opened φ 0 xs).map Prod.fst).Nodup := by rw [acquired]; exact ready.2
  refine ⟨by rw [← exactData]; exact (transferred φ 0 sent).1,distinct,?_,?_⟩
  · intro b mem
    refine ⟨above _ ?_,installed t distinct _ mem⟩
    rw [(SigningFiles.handoff _ sent).1,← acquired φ 0]
    exact List.mem_map_of_mem mem
  · intro p tool
    rw [← child_eq t φ p tool ready.2,child,got,Option.map_some,SignerProcess.channels]
    rfl

variable {sk pk : Seed} {msg raw : Bytes} {sig : String}

/-- The verifier can use the same numbers as the signer. Its descriptors
    refer to its own installations, including when bytes happen to match. -/
structure Separated (t : Table) (sk pk : Seed) (msg raw : Bytes) (xs ys : List (Attempt uid)) : Prop where
  first : after t .sign xs = t
  cleared : ∀ k ∈ (stage xs).acquired, after t .sign xs k = none
  final : after (after t .sign xs) .verify ys = t
  signing : ∀ bs, pass t .sign xs = some bs →
    bs.map Prod.snd = [⟨.privateDer,der sk⟩,⟨.signingMessage,msg⟩] ∧
      ∀ b ∈ bs, 2 < b.1 ∧ mounted t .sign xs b.1 = some b.2
  checking : ∀ bs, pass (after t .sign xs) .verify ys = some bs →
    bs.map Prod.snd = [⟨.publicKey,publicDer pk⟩,⟨.verifyingMessage,msg⟩,⟨.signature,raw⟩] ∧
      ∀ b ∈ bs, 2 < b.1 ∧ mounted (after t .sign xs) .verify ys b.1 = some b.2 ∧
        b.2.source ≠ .privateDer
  process : ∀ p q tool checker,
    child t .sign xs p tool = stageChild p tool xs ∧
    child (after t .sign xs) .verify ys q checker = stageChild q checker ys

theorem separated (signing : Ready [der sk,msg] xs) (checking : Ready [publicDer pk,msg,raw] ys)
    (fresh : vacant t xs) (again : vacant (after t .sign xs) ys) :
    Separated t sk pk msg raw xs ys := by
  have first := restored .sign signing.2 fresh
  refine ⟨first,by rw [first]; exact fresh,(restored .verify checking.2 again).trans first,?_,?_,?_⟩
  · intro bs sent
    obtain ⟨exactFiles,_,slots,_⟩ := admitted signing sent
    exact ⟨exactFiles,slots⟩
  · intro bs sent
    obtain ⟨exactFiles,_,slots,_⟩ := admitted checking sent
    refine ⟨exactFiles,fun b mem => ⟨(slots b mem).1,(slots b mem).2,?_⟩⟩
    have seen : b.2 ∈ bs.map Prod.snd := List.mem_map_of_mem mem
    rw [exactFiles] at seen
    simp only [files,origin,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with h | h | h <;> simp [h]
  · intro p q tool checker
    exact ⟨child_eq _ _ _ _ signing.2,child_eq _ _ _ _ checking.2⟩

/-- Every descriptor actually visible in the verification subprocess
    resolves to a newly staged file. Reused slots were empty between calls. -/
theorem Separated.verifier {q : Parent} {checker : String} {c : Child} {fd : Nat} {bytes : Bytes}
    (h : Separated t sk pk msg raw xs ys) (ran : stageChild q checker ys = some c)
    (seen : (fd,bytes) ∈ c.files) :
    ((fd ∈ (stage xs).acquired) → after t .sign xs fd = none) ∧
    ∃ f, mounted (after t .sign xs) .verify ys fd = some f ∧
      f.bytes = bytes ∧ f.source ≠ .privateDer ∧
      f ∈ [⟨.publicKey,publicDer pk⟩,⟨.verifyingMessage,msg⟩,⟨.signature,raw⟩] := by
  have ok := (h.process q q checker checker).2.trans ran
  obtain ⟨bs,got,rfl⟩ := Option.map_eq_some_iff.mp ok
  simp only [launch,SignerProcess.Source.policy,ite_true,List.append_nil] at seen
  obtain ⟨⟨k,f⟩,hit,eq⟩ := List.mem_map.mp seen
  change (k,f.bytes) = (fd,bytes) at eq
  cases eq
  obtain ⟨values,slots⟩ := h.checking bs got
  obtain ⟨_,installed,safe⟩ := slots _ hit
  exact ⟨h.cleared fd,f,installed,rfl,safe,by rw [← values]; exact List.mem_map_of_mem hit⟩

/-- Fresh allocation is an OS premise separate from successful completion.
    Each call may independently reuse slots vacant at the stage boundary. -/
def Fresh (t : Table) (log : Log uid) (run : RunTool) :=
  ∀ buffers out err, run buffers = .exited 0 out err → vacant t (log buffers)

def Released (t : Table) (log : Log uid) (sk pk : Seed) (msg : Bytes) (sig : String) :=
  ∃ raw, raw.length = 64 ∧ sig = SignatureEncoding.encode raw ∧
    let xs := log [der sk,msg]
    let ys := log [publicDer pk,msg,raw]
    Separated t sk pk msg raw xs ys ∧
      (pass t .sign xs).isSome ∧ (pass (after t .sign xs) .verify ys).isSome

theorem released {run : RunTool} {log : Log uid} (realized : Realized log run)
    (fresh : Fresh t log run) (ok : DetachedSigning.Attested run sk pk msg sig) :
    Released t log sk pk msg sig := by
  obtain ⟨raw,err,out,status,signed,candidate,verified⟩ := ok
  obtain ⟨width,text⟩ := SignatureEncoding.candidate_iff.mp candidate
  obtain ⟨signing,sent⟩ := realized _ _ _ signed
  obtain ⟨checking,checked⟩ := realized _ _ _ verified
  have first := fresh _ _ _ signed
  have both := separated signing checking first (by
    rw [restored .sign signing.2 first]
    exact fresh _ _ _ verified)
  refine ⟨raw,width,text,both,?_,?_⟩
  · rw [passed _ _ signing.2 (Option.some_get sent).symm]
    rfl
  · rw [passed _ _ checking.2 (Option.some_get checked).symm]
    rfl

/-- Both detached payload signing and the enclosing HTTP signature
    restore the common table before the next use. -/
theorem submitted {c : SignedCalls.Context} (s : SignedCalls.Sent c) {inner outer : Log uid}
    (tx : Realized inner s.tx) (http : Realized outer s.http)
    (inside : Fresh t inner s.tx) (outside : Fresh t outer s.http) :
    ∃ signature, c.fields s.req.body "signature_b64" = some signature ∧
      Released t inner c.sk c.pk (DetachedSigning.Projection.digest c.blake s.exchange.draft.payload) signature ∧
      Released t outer c.sk c.pk (CanonicalRequest.signed c.sha s.req) s.wire.headers.signature := by
  obtain ⟨signature,ok⟩ := s.evidence
  rw [← ok.matchPayload]
  exact ⟨signature,ok.signature,released tx inside ok.inner,released http outside ok.outer⟩

end SoraSwap.SigningCustody
