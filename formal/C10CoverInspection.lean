/- SPDX-License-Identifier: Apache-2.0 -/
import C10CoverOutput
import NativeC10PrincipalOutput

/-!
Check the disclosure stage on a compiled cover transfer with synthetic host
replies. The application and ledger use the existing cover fixture. This
exercise supplies a local receipt to inspect. The separate registry and
native admission gates remain premises of full publication.
-/
namespace InspectFixture
open SoraSwap
open CoverPayment
open GuestCover (guest event senderId observation)
open GuestPrices (fees queue)
open IdentifierSamples (profile)
open NativeC10PrincipalOutput (scan inspect Audit)
open CodeC10PrincipalChecks (user coin amount)
open IdentifierFrame (envelope)
open SigningFiles (Bytes)
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
set_option exponentiation.threshold 512

def tr : NativeC10Privacy.View 2 := ⟨⟨[],[stamped],[180]⟩,some ⟨none,[]⟩⟩
def tx := trace opening authorize inventory
def rows : List Bytes := [envelope senderId,envelope (user 18),envelope coin,amount]
def joined : Bytes := rows.flatten ++ shown
def audit : Audit := ⟨[],[],[(true,rows.flatten),(true,shown)]⟩

def captured (a : Audit) := scan profile chain names 1 [reading] tx queue catalog fees
  auditPlan a outputReceipt.1 outputReceipt.2

def result (a : Audit) := inspect profile chain names 1 [reading] tx tr queue catalog fees
  auditPlan a outputReceipt

theorem packet : CodeC10PrincipalPackets.read event = some rows := by
  rw [CodeC10PrincipalPackets.read,GuestCover.cut]
  decide +kernel

theorem canonical : CodeC10PrincipalNames.canonical GuestCover.ctx names [rows] = true := by
  decide +kernel

theorem intervalSize : joined.length = 480 := by decide +kernel
theorem publicSize : shown.length = 10 := by decide +kernel

-- This fixture contains a backslash, but no recognized escape in any fragment.
open OutputEscapes (decode next short)
def literal : Bytes → Bool
  | a :: b :: bs => (a != 92 || (b != 117 && (short b).isNone)) && literal (b::bs)
  | _ => true

private theorem tail {ys : Bytes} (xs : Bytes) (ok : literal (xs ++ ys)) : literal ys := by
  induction xs with
  | nil => exact ok
  | cons a xs ih =>
    apply ih
    rw [List.cons_append] at ok
    generalize xs ++ ys = v at ok ⊢
    cases v with
    | nil => rfl
    | cons b bs => exact (Bool.and_eq_true_iff.mp ok).2

private theorem unescaped {xs ys : Bytes} (ok : literal (xs ++ ys)) : decode xs = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have step : next a xs = (0,[a]) := by
      by_cases eq : a = 92
      · subst a
        cases xs with
        | nil => rfl
        | cons b bs =>
          simp only [List.cons_append,literal,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
            bne_iff_ne,Option.isNone_iff_eq_none] at ok
          simp [next,OutputEscapes.unicode,ok.1.2,OutputEscapes.unit,ok.1.1]
      · simp [next,eq]
    have last := ih (tail [a] ok)
    simp only [decode,List.length_cons,OutputEscapes.run,step,List.drop_zero,
      List.singleton_append]
    exact congrArg (List.cons a) last

theorem intervals :
    CodeC10Intervals.check modelCodecs localCredentials [sent] [] [] joined = true := by
  have lit : literal joined = true := by decide +kernel
  have bound : joined.length ≤ ClientEcho.Projection.maximum := by rw [intervalSize]; decide
  have clean : CodeC10Needles.clear modelCodecs localCredentials joined = true := by decide +kernel
  have ready := (Bool.and_eq_true_iff.mp checkedBytes).1
  apply CodeC10Intervals.accepted.mpr
  intro bs hit
  refine Bool.and_eq_true_iff.mpr ⟨ready,?_⟩
  apply (CodeC10Boundary.fields_iff _ (by simp)).mpr
  change CodeC10Boundary.Safe _ _ (bs ++ [])
  rw [List.append_nil]
  have sub : CodeC10Boundary.Clean modelCodecs localCredentials bs :=
    fun f n h present => CodeC10Needles.clear_iff.mp clean f n h (present.trans (hit.map f))
  refine ⟨Nat.le_trans hit.length_le bound,sub,?_⟩
  obtain ⟨l,r,eq⟩ := hit
  rw [← eq,List.append_assoc] at lit
  rw [unescaped (tail l lit)]
  exact sub

set_option maxRecDepth 1200
set_option maxHeartbeats 200000

open CodeC10PrincipalDisclosure (check screen)
open CodeC10GuestDisclosure (Reads stream)
open CodeC10HostFrame (Word)
open CodeC10PriceSchedule (production)
open CodeC10GuestQueue (requests)
open GuestCover (settings reader mask)

-- Separate the scan from the guest calculation. This lets the concrete
-- transfer reuse the cut, request and queue proofs in the cover fixture.
private theorem reduced {codec : StateCell.Codec} {r : CodeC10Exposure.Run 2 Word}
    {items : List (CodeC10HostQueue.Input 2)} {ps : List CodeC10GuestTree.Principal}
    {j : CodeC10GuestCalls.Invocation} {u : CodeC10PrincipalTree.Visit}
    {m : CodeC10PrincipalBatch.Policy} {left right : Reads}
    {c : CodeC10PrincipalValue.Context 2} {ds : List (CodeC10GuestQueue.Settings 2)}
    {ws : List CodeC10GuestQueue.Window} {pay : CodeC10HostFrame.Request 2}
    (ctx : CodeC10PrincipalValue.context codec.profile codec.network r.d.resolve = c)
    (visits : CodeC10PrincipalTree.collect 1 j [] = some [u])
    (prepared : CodeC10PrincipalBatch.scan c 1 j [] [m] items = some ds)
    (windows : CodeC10GuestJournal.windows ps = ws)
    (decoded : CodeC10GuestQueue.reads ws ds = some [pay])
    (same : requests items (CodeC10Exposure.ops r) = [pay])
    (replay : CodeC10GuestQueue.replay catalog (production fees) queue ws ds = some (queued,[180]))
    (read : CodeC10PrincipalPackets.read u = some rows)
    (agrees : CodeC10PrincipalNames.canonical c names [rows] = true) :
    check names codec r 1 j [] [m] items ps queue catalog (production fees) modelCodecs
      localCredentials [] [] left right =
    screen (MultiSigner.events r.xs) modelCodecs localCredentials [] [] left right [rows] := by
  rw [CodeC10PrincipalBatch.scan,visits,Option.bind_some] at prepared
  simp only [check,visits,ctx,prepared,windows,decoded,same,guard,↓reduceIte,
    Option.bind_eq_bind,Option.bind_some,replay,List.mapM_cons,read,
    List.mapM_nil,Option.pure_def,agrees]

theorem rendered : NativeC10ReceiptOutput.render profile chain 1 tx tr auditPlan outputReceipt = some shown :=
  exactOutput (log := []) paid rfl rfl

theorem captured_eq (a : Audit) :
    captured a = CodeC10PrincipalDisclosure.screen [sent] modelCodecs localCredentials [] []
      a.before (auditPlan.reads ++ a.after) [rows] := by
  have replay := (hostEffects paid (q := queue) (CodeC10Queue.initial _) catalog
    (production fees)).live.trans hostRun
  have window (j : CodeC10GuestCalls.Invocation) (v : CodeC10GuestHistory.Occurrence) :
      CodeC10GuestJournal.windows [⟨[],CodeC10GuestCalls.place j v⟩] =
        [CodeC10PrincipalTree.Visit.window ⟨j,v⟩] := rfl
  have windows : CodeC10GuestJournal.windows output.principals = [event.window] :=
    window guest GuestCover.visit
  have same : [host observation].map CodeC10GuestQueue.settings = [settings reader] := rfl
  rw [windows,same] at replay
  have eq : requests [host observation] (CodeC10Exposure.ops (run opening authorize)) =
      [GuestCover.payment] := by
    have ops : CodeC10Exposure.ops (run opening authorize) = [GuestCover.payment.op] :=
      ordered inventory observation paid
    rw [ops]
    exact requestedOp GuestCover.kind
  have ctx : CodeC10PrincipalValue.context profile chain
      (run opening authorize).d.resolve = GuestCover.ctx := by
    simp only [CodeC10PrincipalValue.context,run,NativeC10ChildReceipt.Transcript.record,
      trace,config,resolution,chain,GuestCover.ctx]
  have visits : CodeC10PrincipalTree.collect 1 guest [] = some [event] := GuestCover.journal.2
  have sub := reduced (items := [host observation]) (ps := output.principals)
    (j := guest) (u := event) (m := mask) (ds := [settings reader]) (ws := [event.window])
    (pay := GuestCover.payment) (c := GuestCover.ctx) (codec := ⟨profile,chain⟩) (r := run opening authorize)
    (left := a.before) (right := auditPlan.reads ++ a.after) ctx visits
    (scanned observation) windows GuestCover.decoded eq replay packet canonical
  simp only [captured,scan,outputReceipt,pair,output,tx,auditPlan,run,reading,List.map_cons,
    List.map_nil] at sub ⊢
  rw [sub]
  rfl

theorem scannedBytes : captured audit = some joined := by
  rw [captured_eq]
  have exact : CodeC10PrincipalDisclosure.joined audit.before (auditPlan.reads ++ audit.after)
      [rows] = joined := by
    simp only [CodeC10PrincipalDisclosure.joined,audit,auditPlan,stream,List.append_nil,
      List.map_nil,List.map_cons,List.flatten_nil,List.flatten_cons,List.nil_append,joined]
    rfl
  simp only [screen,exact,intervals,guard]
  rfl

theorem accepted : result audit = some shown := by
  refine NativeC10PrincipalOutput.inspected.mpr ⟨rendered,?_,?_⟩
  · have eq : stream audit.reads = joined := by
      simp only [stream,audit,joined,List.map_cons,List.map_nil,List.flatten_cons,
        List.flatten_nil,List.append_nil]
    rw [eq]
    exact scannedBytes
  · simp [audit]

-- A failed operand-side read fails the independent scan.
def failed : Audit := {audit with before := [(false,[])]}

theorem refused : captured failed = none := by
  rw [captured_eq]
  rfl

theorem refuseInspect : result failed = none := by
  cases eq : result failed with
  | none => rfl
  | some raw =>
    have h : captured failed = some (stream failed.reads) :=
      (NativeC10PrincipalOutput.inspected.mp eq).2.1
    rw [refused] at h
    contradiction

-- Even with exactly the same bytes, a reported read failure blocks release.
def flagged : Audit := {audit with reads := [(false,rows.flatten),(true,shown)]}

theorem flaggedScan : captured flagged = some joined :=
  scannedBytes

theorem rejectFlagged : result flagged = none := by
  cases eq : result flagged with
  | none => rfl
  | some raw =>
    have h := (NativeC10PrincipalOutput.inspected.mp eq).2.2
    exact False.elim (by cases h (false,rows.flatten) List.mem_cons_self)

-- Dropping the operand capture makes the byte-for-byte audit fail.
def truncated : Audit := {audit with reads := [(true,shown)]}

theorem truncatedScan : captured truncated = some joined :=
  scannedBytes

theorem rejectTruncated : result truncated = none := by
  cases eq : result truncated with
  | none => rfl
  | some raw =>
    have h : captured truncated = some (stream truncated.reads) :=
      (NativeC10PrincipalOutput.inspected.mp eq).2.1
    have len : joined.length = (stream truncated.reads).length :=
      congrArg List.length (Option.some.inj (truncatedScan.symm.trans h))
    rw [intervalSize] at len
    exact False.elim (by cases len)

-- A synthetic login from the cover fixture spans two successful reads.
-- The Unicode escape is itself split across the same boundary.
open ClientEcho (utf8)
def leaked : Audit :=
  let left := [(true,utf8 "o\\u007"),(true,utf8 "0aque")]
  ⟨left,[],left ++ audit.reads⟩

theorem leakBytes : stream leaked.reads = stream leaked.before ++ joined := by
  simp only [leaked,audit,stream,List.cons_append,List.nil_append,List.map_cons,
    List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc,joined]

theorem refuseLeak : captured leaked = none := by
  rw [captured_eq]
  let raw := CodeC10PrincipalDisclosure.joined leaked.before
    (auditPlan.reads ++ leaked.after) [rows]
  have hit : List.IsInfix (stream leaked.before) raw :=
    List.infix_append_iff.mpr (.inl (List.infix_append_iff.mpr (.inl (by simp))))
  have bad : CodeC10Intervals.check modelCodecs localCredentials [sent] [] [] raw = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have deny := CodeC10Intervals.password ok hit .decoded
      (part := OutputEscapes.decode (stream leaked.before)) (by simp)
      (user := "user") (pwd := "opaque") rfl (by decide)
    exact deny (by decide +kernel)
  unfold raw at bad
  simp only [screen,bad,Bool.and_false,guard,Bool.false_eq_true,↓reduceIte]
  rfl

theorem rejectLeak : result leaked = none := by
  cases eq : result leaked with
  | none => rfl
  | some raw =>
    have h : captured leaked = some (stream leaked.reads) :=
      (NativeC10PrincipalOutput.inspected.mp eq).2.1
    rw [refuseLeak] at h
    contradiction

open GuestChildren (env)
open GuestCover (seed)

-- The native receipt still requires the caller and an independently accepted
-- chain capture. The scan checks the same transfer as that receipt.
theorem published {codes : List Nat} {ctx : NativeC10Registry.Context}
    {hist : NativeC10Controller.History} {states : NativeC10Registry.Capture}
    {i : NativeC10Authority.Invocation} {enc : NativeOwnerRules.Encoding}
    {layout : NativeScale.Layout 2} {protect : NativeC10Consent.Users}
    {limit : NativeC10Consent.Limits} {strict : Bool} {d : NativeC10Routing.Domains}
    {w : NativeProgram.Store} {v : NativeC10Privacy.View 2} (caller : 0 = i.caller.id)
    (gate : NativeC10JournalReceipt.check env.files codes env.table ctx hist states i enc chain layout
      protect limit strict d w catalog (production fees) queue names literals guest output.principals
      (run opening authorize) [host observation] v = true) :
    NativeC10PrincipalOutput.publish profile seed env codes ctx hist states i enc chain layout
      protect limit strict d w catalog fees queue names literals 1 [] [] [] [] [reading]
      tx [observation] v auditPlan audit = some shown := by
  obtain ⟨retained,prices,log,success⟩ := gateView paid (CodeC10Queue.initial _) gate
  have tags : [stamped.origin] = v.host.rows.map CodeC10HostQueue.Effect.origin := by
    rw [retained]; rfl
  refine NativeC10PrincipalOutput.accepted.mpr
    ⟨_,_,(fromRetained paid).mpr ⟨⟨tags,caller⟩,gate⟩,?_⟩
  exact NativeC10PrincipalOutput.inspected.mpr
    ⟨exactOutput paid prices success,(NativeC10PrincipalOutput.inspected.mp accepted).2⟩

open Lean in
run_elab do
  for name in #[`InspectFixture.packet, `InspectFixture.canonical, `InspectFixture.intervals,
      `InspectFixture.intervalSize, `InspectFixture.publicSize, `InspectFixture.scannedBytes,
      `InspectFixture.accepted, `InspectFixture.refused, `InspectFixture.refuseInspect,
      `InspectFixture.flaggedScan, `InspectFixture.rejectFlagged, `InspectFixture.truncatedScan,
      `InspectFixture.rejectTruncated, `InspectFixture.leakBytes, `InspectFixture.refuseLeak,
      `InspectFixture.rejectLeak, `InspectFixture.published] do
    unless (← getConstInfo name).isTheorem do throwError "expected a theorem for {name}"
    for ax in ← collectAxioms name do
      unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
        throwError "unexpected dependency {ax} in {name}"

end InspectFixture
