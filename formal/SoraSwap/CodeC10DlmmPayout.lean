/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmOrigin
import SoraSwap.CodeC10PoolRead

/-!
The table contains a pointer. Check the actual envelope behind it in
the final guest memory, using the codec at the selected state boundary.
Join both returned regions before screening. The memory access policy
and the association of the guest inputs to the posted call are supplied
by the host.
-/
namespace SoraSwap.CodeC10DlmmPayout
open CodeC10DlmmRelease (Request method signers)
open CodeC10DlmmSequence (Bundle Audited assumeRoots)
open CodeC10DlmmWitness (Frame Evidence project trusted)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmOrigin (Source Signed Guarded)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10GuestDisclosure (stream contents)
open CodeC10GuestPrivacy (Fresh)
open CodeC10Guest (setup result execute)
open CodeC10Region (Memory)
open CodePoolBundle (root)
open CodeC10DlmmDisclosure (Protected)
open StatePoint (Store commitment)
open StateCell (Codec)
open StateRoot (Word)
open LiquidityPosted (Manager State Ready)
open DlmmVerify (Observation scan)
open DlmmReturn (Notice)
open SignerTimeline (Population Event)
open MultiSigner (Step events)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

variable {n : Nat} {p : Population}

def withQuantity (req : Request) (packet : Bytes) : Request :=
  {req with right := (true,packet) :: req.right}

def check (names : Names) (manager : Manager n) (s : State n) (start : Word)
    (fs : List Evidence) (bs : List Bundle) (ks : List Codec) (os : List (Observation n))
    (c : Codecs) (keys : Credentials) (es : List (Event p)) (idle : List Nat)
    (texts : List String) (src : CodeC10ReturnAccess.Source) (req : Request)
    (m : Memory) : Option Bytes := do
  let (_,rows) ← scan manager s os
  let row ← rows[req.index]?
  let codec ← ks[req.index]?
  let .swap side _ _ full := row.terms | none
  let (amount,packet) ← CodeC10PoolRead.read codec src req.ctx (root (method side full))
    req.bank m req.fuel
  guard (amount = row.result)
  CodeC10DlmmRelease.check names manager s start fs bs ks os c keys es idle texts
    (withQuantity req packet) m

variable {names : Names} {manager : Manager n} {s z : State n} {tag : Word}
    {fs : List Evidence} {bs : List Bundle} {ks : List Codec} {os : List (Observation n)}
    {c : Codecs} {keys : Credentials} {es : List (Event p)} {idle : List Nat}
    {texts : List String} {src : CodeC10ReturnAccess.Source} {req : Request}
    {m : Memory} {raw : Bytes} {rs : List (Notice n)} {row : Notice n} {codec : Codec}
    {side full : Bool} {amount minimum : Nat}

/-- Exact admission and rejection at the quantity comparison, even when
    the rest of the submitted history is well formed. -/
theorem accepted (seen : scan manager s os = some (z,rs)) (hit : rs[req.index]? = some row)
    (found : ks[req.index]? = some codec)
    (shape : row.terms = .swap side amount minimum full) :
    check names manager s tag fs bs ks os c keys es idle texts src req m = some raw ↔
      ∃ packet, CodeC10PoolRead.read codec src req.ctx (root (method side full))
          req.bank m req.fuel = some (row.result,packet) ∧
        CodeC10DlmmRelease.check names manager s tag fs bs ks os c keys es idle texts
          (withQuantity req packet) m = some raw := by
  simp only [check,seen,hit,found,shape,Option.bind_eq_bind,Option.bind_some]
  cases CodeC10PoolRead.read codec src req.ctx (root (method side full)) req.bank m req.fuel with
  | none => simp
  | some pair =>
    obtain ⟨q,packet⟩ := pair
    by_cases eq : q = row.result
    · subst q
      simp [guard]
    · simp [guard,eq,failure]

theorem mismatch (seen : scan manager s os = some (z,rs)) (hit : rs[req.index]? = some row)
    (found : ks[req.index]? = some codec)
    (shape : row.terms = .swap side amount minimum full)
    (wrong : ∀ packet, CodeC10PoolRead.read codec src req.ctx (root (method side full))
      req.bank m req.fuel ≠ some (row.result,packet)) :
    check names manager s tag fs bs ks os c keys es idle texts src req m = none := by
  cases h : check names manager s tag fs bs ks os c keys es idle texts src req m with
  | none => rfl
  | some raw =>
    obtain ⟨packet,equal,_⟩ := (accepted seen hit found shape).mp h
    exact False.elim (wrong packet equal)

theorem selected (pass : check names manager s tag fs bs ks os c keys es idle texts src req m =
    some raw) :
    ∃ z rs row codec side amount minimum full,
      scan manager s os = some (z,rs) ∧ rs[req.index]? = some row ∧ ks[req.index]? = some codec ∧
      row.terms = .swap side amount minimum full := by
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at pass
  obtain ⟨⟨z,rs⟩,seen,row,hit,codec,found,rest⟩ := pass
  split at rest <;> try contradiction
  exact ⟨z,rs,row,codec,_,_,_,_,seen,hit,found,by assumption⟩

def Bound (files : List Loaded) (table : Table) :=
  ∀ {n} {p : Population} {xs : List (Step p n)} {start : Ledger.State n}
    {policy : PostedHistory.Policy n} {names : Names} {manager : Manager n} {s : State n}
    {db : Store} {frames : List Frame} {bs : List Bundle} {ks : List Codec}
    {os : List (Observation n)} {c : Codecs} {keys : Credentials} {idle : List Nat}
    {texts : List String} {src : CodeC10ReturnAccess.Source} {req : Request}
    {m : Memory} {raw : Bytes},
    Source policy start xs os → Ready manager s → trusted db frames → assumeRoots db frames bs →
    req.ctx.image ∈ files → req.ctx.image.file.owner = CodePoolABI.owner →
    check names manager s (commitment db) (frames.map project) bs ks os c keys (events xs)
      idle texts src req m = some raw →
    Guarded policy start xs c keys raw ∧
    ∃ z rs row codec side amount minimum full,
      scan manager s os = some (z,rs) ∧ rs[req.index]? = some row ∧ ks[req.index]? = some codec ∧
      row.terms = .swap side amount minimum full ∧
      Audited names manager s z db frames bs ks os rs ∧
      ∃ o, os[req.index]? = some o ∧ Signed policy start xs o.posted row.ticket ∧
        o.result = row.result ∧ 0 < row.result ∧ minimum ≤ row.result ∧
        (∃ a l x, o.posted = PostedHistory.batch x ∧
          CodeC10DlmmReplay.Replayed files table manager policy a l x row ∧
          let v := manager.pool.snapshot row.ticket
          l.ledger.balance v.output row.actor = a.ledger.balance v.output row.actor + row.result) ∧
        ∃ w u packet,
          result req.ctx (root (method side full)) req.bank m req.fuel = some w ∧
          execute req.ctx (root (method side full)) req.bank m req.fuel = some u ∧
          CodeC10HubReturn.Output codec src w u.space.mem row.result packet ∧
          raw = stream req.left ++ contents w ++ packet ++ stream req.right ∧
          (∀ cut, List.IsInfix cut raw →
            Protected bs (frames.map project) c keys (events xs) (signers rs idle) texts cut) ∧
          ∀ d l, setup req.ctx (root (method side full)) req.bank = some d → Fresh d m l →
            check names manager s (commitment db) (frames.map project) bs ks os c keys (events xs)
              idle texts src req l = some raw

set_option maxHeartbeats 450000 in
theorem bound {files : List Loaded} {table : Table}
    (trace : CodeC10DlmmOrigin.Traced files table)
    (certified : CodeC10DlmmRelease.Certified files table) : Bound files table := by
  intro n p xs start policy names manager s db frames bs ks os c keys idle texts src req m raw
    history ready trust roots mem owner pass
  obtain ⟨z,rs,row,k,side,amount,minimum,full,seen,hit,found,shape⟩ := selected pass
  obtain ⟨packet,value,released⟩ := (accepted seen hit found shape).mp pass
  obtain ⟨w,u,tableOk,executed,decoded⟩ := CodeC10PoolRead.output value
  obtain ⟨guarded,z',rs',scan',run,allSigned,row',a,l,o,x,hit',entry,posted,agrees,_,replayed,_⟩ :=
    trace (req := withQuantity req packet) history ready trust roots mem owner released
  rw [seen] at scan'
  cases Option.some.inj scan'
  change rs[req.index]? = some row' at hit'
  rw [hit] at hit'
  cases Option.some.inj hit'
  obtain ⟨o',other,sig⟩ := allSigned _ _ hit
  change os[req.index]? = some o at entry
  rw [entry] at other
  cases Option.some.inj other
  obtain ⟨path,q,_,_,_,_,price,who,_,low,payout,settled,_⟩ := replayed side amount minimum full shape
  have credit := (SwapIntent.priced price).credit
  have receive := settled.traderReceived
  rw [payout,low] at credit
  rw [payout,who] at receive
  refine ⟨guarded,z,rs,row,k,side,amount,minimum,full,seen,hit,found,shape,run,o,entry,sig,
    agrees.2.2,credit.1,credit.2,⟨a,l,x,posted,replayed,receive⟩,w,u,packet,
    tableOk,executed,decoded,?_,?_,?_⟩
  · have copy := released
    simp only [CodeC10DlmmRelease.check,withQuantity,seen,hit,shape,Option.bind_eq_bind,
      Option.bind_some,Option.bind_eq_some_iff] at copy
    obtain ⟨_,_,output⟩ := copy
    obtain ⟨t,equal,_,joined,_⟩ := CodeC10DlmmDisclosure.accepted.mp output
    rw [tableOk] at equal
    cases Option.some.inj equal
    simpa [CodeC10GuestDisclosure.joined,stream,List.append_assoc] using joined
  all_goals
    obtain ⟨z',rs',row',scan',hit',_,side',amount',minimum',full',shape',_,_,_,_,_,_,_,_,
      _,_,_,_,_,_,_,_,_,safe,_,_,fresh⟩ :=
      certified (req := withQuantity req packet) ready trust roots (CodeC10DlmmOrigin.origin history) mem owner released
    rw [seen] at scan'
    cases Option.some.inj scan'
    change rs[req.index]? = some row' at hit'
    rw [hit] at hit'
    cases Option.some.inj hit'
    rw [shape] at shape'
    cases shape'
  · exact safe
  · intro d other init same
    refine (accepted seen hit found shape).mpr ⟨packet,?_,fresh d other init same⟩
    rw [← CodeC10PoolRead.unchanged init same]
    exact value


end SoraSwap.CodeC10DlmmPayout
