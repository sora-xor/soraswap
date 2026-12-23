/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Privacy
import SoraSwap.CodeC10Intervals

/-! Offline release for a rejected native transaction. Host observations
and the error status remain available. No committed event is selectable.
The release check consumes the actual reads in observation order. -/
namespace SoraSwap.NativeC10FailureOutput
open NativeC10Privacy (View Codec Slice source select observe)
open NativeC10Routing (Domains)
open NativeScale (Layout)
open NativeProgram (Store)
open CodeC10HostQueue (Input State Pricing)
open CodeC10HostBatch (run)
open CodeC10HostLimits (suffix)
open CodeC10Queue (Catalog)
open CodeC10Events (observed)
open CodeC10Slices (captured Safe safeOfScan)
open SigningFiles (Bytes)
open SignerTimeline (Population Event)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)

variable {n : Nat} {p : Population}

def failed (tr : View n) :=
  match tr.outcome with
  | some ⟨some _, []⟩ => true
  | _ => false

def release (c : Codecs) (k : Credentials) {p : Population} (es : List (Event p))
    (idle : List Nat) (texts : List String) (enc : Codec n) (receipt : Option (View n))
    (order : List Slice) (reads : List (Bool × Bytes)) : Option Bytes :=
  receipt.bind fun tr =>
    let raw := captured reads
    if failed tr && reads.all Prod.fst && decide (select enc tr order = some raw) &&
        CodeC10Intervals.check c k es idle texts raw then some raw
    else none

variable {c : Codecs} {k : Credentials} {es : List (Event p)} {idle : List Nat}
  {texts : List String} {enc : Codec n} {receipt : Option (View n)} {tr : View n}
  {order : List Slice} {reads : List (Bool × Bytes)} {raw : Bytes}

theorem failed_iff : failed tr = true ↔ ∃ err, tr.outcome = some ⟨some err,[]⟩ := by
  cases h : tr.outcome with
  | none => simp [failed,h]
  | some result =>
    rcases result with ⟨_ | err, _ | ev⟩ <;> simp [failed,h]

theorem accepted :
    release c k es idle texts enc receipt order reads = some raw ↔
    ∃ tr err, receipt = some tr ∧ tr.outcome = some ⟨some err,[]⟩ ∧
      (∀ f ∈ reads, f.1 = true) ∧ raw = captured reads ∧ select enc tr order = some raw ∧
      ∀ bs, List.IsInfix bs raw → PrivateCoverage.scan c k es idle texts [(true,bs)] = true := by
  simp only [release,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨v,seen,ok⟩
    split at ok
    case isFalse => contradiction
    rename_i pass
    simp only [Bool.and_eq_true,failed_iff,List.all_eq_true,decide_eq_true_eq,
      CodeC10Intervals.accepted] at pass
    obtain ⟨⟨⟨⟨err,failure⟩,done⟩,bytes⟩,scanned⟩ := pass
    cases Option.some.inj ok
    exact ⟨v,err,seen,failure,done,rfl,bytes,scanned⟩
  · rintro ⟨v,err,seen,failure,done,rfl,bytes,scanned⟩
    refine ⟨v,seen,?_⟩
    simp [failed_iff.mpr ⟨err,failure⟩,List.all_eq_true.mpr done,bytes,
      CodeC10Intervals.accepted.mpr scanned]

theorem protectedReads (ok : release c k es idle texts enc receipt order reads = some raw) :
    PrivateCoverage.Complete c k es idle texts ∧ raw.length = (order.map Slice.count).sum ∧
    ∀ bs, List.IsInfix bs raw → Safe c es idle texts bs := by
  obtain ⟨_,_,_,_,_,_,hit,all⟩ := accepted.mp ok
  exact ⟨(PrivateCoverage.scan_iff.mp (all [] ⟨[],raw,rfl⟩)).1,
    (NativeC10Privacy.lengths hit).1,fun bs cut => safeOfScan (all bs cut)⟩

theorem unavailable :
    release c k es idle texts enc none order reads = none :=
  rfl

theorem noResult (absent : tr.outcome = none) :
    release c k es idle texts enc (some tr) order reads = none := by
  simp [release,failed,absent]

theorem successful {log} (ok : tr.outcome = some ⟨none,log⟩) :
    release c k es idle texts enc (some tr) order reads = none := by
  simp [release,failed,ok]

theorem failedRead {bs} (hit : (false,bs) ∈ reads) :
    release c k es idle texts enc receipt order reads = none := by
  cases ok : release c k es idle texts enc receipt order reads with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,_,done,_⟩ := accepted.mp ok
    cases Bool.false_ne_true (done _ hit)

theorem mismatch (bad : select enc tr order ≠ some (captured reads)) :
    release c k es idle texts enc (some tr) order reads = none := by
  cases ok : release c k es idle texts enc (some tr) order reads with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,same,_,_,rfl,selected,_⟩ := accepted.mp ok
    cases Option.some.inj same
    exact False.elim (bad selected)

theorem noEvent {index offset count}
    (hit : (⟨.event index,offset,count⟩ : Slice) ∈ order) :
    release c k es idle texts enc receipt order reads = none := by
  cases ok : release c k es idle texts enc receipt order reads with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,_,failure,_,_,selected,_⟩ := accepted.mp ok
    obtain ⟨_,found,_⟩ := (NativeC10Privacy.lengths selected).2 _ hit
    simp [source,failure] at found

theorem missingStatus {offset count}
    (hit : (⟨.status,offset,count⟩ : Slice) ∈ order)
    (absent : source enc tr .status = none) :
    release c k es idle texts enc (some tr) order reads = none := by
  cases ok : release c k es idle texts enc (some tr) order reads with
  | none => rfl
  | some _ =>
    obtain ⟨_,_,same,_,_,_,selected,_⟩ := accepted.mp ok
    cases Option.some.inj same
    obtain ⟨_,found,_⟩ := (NativeC10Privacy.lengths selected).2 _ hit
    cases absent.symm.trans found

theorem missingSigner {i : Nat} (use : CredentialBinding.Uses es i ∨ i ∈ idle)
    (absent : PrivateCoverage.includes c k (p.secret i) = false) :
    release c k es idle texts enc receipt order reads = none := by
  cases ok : release c k es idle texts enc receipt order reads with
  | none => rfl
  | some _ =>
    have supplied := (protectedReads ok).1.2.1 i use
    cases Bool.false_ne_true (absent.symm.trans (PrivateCoverage.includes_iff.mpr supplied))

variable {m : Layout n} {d : Domains} {w : Store} {query : Option Catalog}
    {fees : Pricing n} {s : State n} {xs : List (Input n)}

/-- The only eligible observed receipts are handler failures after host
staging and successful translation. The native store rolls back. -/
theorem rejected :
    release c k es idle texts enc (observe m d w query fees s xs) order reads = some raw ↔
    ∃ t gs cs err, run query fees s xs = some (t,gs) ∧
      NativeC10Handlers.calls m d (suffix s t) = some cs ∧ NativeProgram.run w cs = .error err ∧
      NativeC10Transaction.settle m d w (suffix s t) = some (w,⟨some err,[]⟩) ∧
      (∀ f ∈ reads, f.1 = true) ∧ raw = captured reads ∧
      select enc ⟨⟨(xs.map Input.event).map observed,suffix s t,gs⟩,some ⟨some err,[]⟩⟩ order =
        some raw ∧
      ∀ bs, List.IsInfix bs raw → PrivateCoverage.scan c k es idle texts [(true,bs)] = true := by
  rw [accepted]
  constructor
  · rintro ⟨v,e,seen,failure,done,exactRead,selected,all⟩
    cases sent : run query fees s xs with
    | none => simp [observe,CodeC10HostCapture.actual,sent] at seen
    | some result =>
      obtain ⟨next,gas⟩ := result
      have observedView := seen
      simp only [observe,CodeC10HostCapture.actual,sent,Option.map_some,Option.some.injEq] at seen
      rw [← seen] at failure
      cases input : NativeC10Handlers.calls m d (suffix s next) with
      | none =>
        simp [NativeC10Privacy.attach,NativeC10Transaction.settle,input] at failure
      | some calls =>
        cases paid : NativeProgram.run w calls with
        | ok _ =>
          simp [NativeC10Privacy.attach,NativeC10Transaction.settle,input,NativeProgram.commit,
            paid] at failure
        | error cause =>
          have capture := NativeC10Privacy.rejected sent input paid
          rw [← Option.some.inj (capture.symm.trans observedView)] at selected
          exact ⟨next,gas,calls,cause,rfl,input,paid,(NativeC10Transaction.rejected input paid).1,
            done,exactRead,selected,all⟩
  · rintro ⟨next,gas,calls,cause,sent,input,fail,_,done,exactRead,selected,all⟩
    exact ⟨_,cause,NativeC10Privacy.rejected sent input fail,rfl,done,exactRead,selected,all⟩

/- Synthetic quote and policy status, each contributing one byte.
The combined private token crosses both a read and a channel boundary. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem splitStatus :
    let people : Population :=
      ⟨id,fun _ => ⟨List.replicate 32 0,by simp⟩,fun _ => ⟨List.replicate 32 0,by simp⟩,
        fun _ => id,fun _ _ => [],fun _ _ _ => none⟩
    let wire : Codec 2 :=
      ⟨⟨fun _ => none,fun q => some (ClientEcho.utf8 (toString q))⟩,fun _ => none,
        fun _ => some (ClientEcho.utf8 "policy")⟩
    let result : View 2 := ⟨⟨[],[],[180]⟩,some ⟨some .policy,[]⟩⟩
    let parts : List Slice := [⟨.host (.price 0),2,1⟩,⟨.status,0,1⟩]
    let files := [(true,ClientEcho.utf8 "0"),(true,ClientEcho.utf8 "p")]
    let send := fun t => release ⟨id,id,id⟩ ⟨none,none,[t]⟩ (p := people) [] [] [t]
      wire (some result) parts files
    send "1p" = some (ClientEcho.utf8 "0p") ∧ send "0p" = none := by
  decide +kernel

end SoraSwap.NativeC10FailureOutput
