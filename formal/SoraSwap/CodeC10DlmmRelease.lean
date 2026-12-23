/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmReplay
import SoraSwap.CodeC10DlmmDisclosure

/-!
Use exactly the market, roster and position proofs consumed by history
verification as the disclosure check's inputs. The index chooses a swap
and hence the public pool root, including for a nested swap. This
offline check assumes the supplied guest context is the corresponding
call. It does not derive the guest bank from a signed request.
-/
namespace SoraSwap.CodeC10DlmmRelease
open CodeC10DlmmSequence (Entry Bundle Audited assumeRoots verify audited)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmWitness (Frame Evidence project trusted replay history privateBytes)
open CodeC10DlmmReplay (Replayed Histories)
open CodeC10DlmmDisclosure (Protected)
open CodeC10Guest (Context setup result)
open CodeC10GuestPrivacy (Fresh)
open CodeC10GuestDisclosure (Reads Returned)
open CodeC10Region (Memory)
open CodeC10ControlStep (Bank)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodePoolBundle (root)
open CodePoolTable (Method)
open CodeC10IntervalOutput (Hidden)
open StatePoint (Store commitment)
open StateCell (Codec)
open StateRoot (Word)
open LiquidityPosted (Manager State Ready)
open DlmmVerify (Observation scan)
open DlmmReturn (Notice)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SignerTimeline (Event Population)
open SigningFiles (Bytes)

structure Request where
  ctx : Context
  bank : Bank
  fuel : Nat
  index : Nat
  left : Reads
  right : Reads

def method (side full : Bool) : Method :=
  if full then if side then .base else .quoteSide else .selected

variable {n : Nat} {p : Population}

/-- Include every approving key in the checked history, even when the
    caller supplied no separate signer events or idle key list. -/
def signers (rows : List (Notice n)) (idle : List Nat) :=
  rows.map (fun row => row.ticket.key) ++ idle

theorem enrolled {rows : List (Notice n)} {row : Notice n} (member : row ∈ rows)
    (idle : List Nat) : row.ticket.key ∈ signers rows idle :=
  List.mem_append_left _ (List.mem_map_of_mem member)

/-- A missing row, non-swap row or failed state check releases nothing. -/
def check (names : Names) (manager : Manager n) (s : State n) (start : Word)
    (fs : List Evidence) (bs : List Bundle) (ks : List Codec) (os : List (Observation n))
    (c : Codecs) (keys : Credentials) (es : List (Event p)) (idle : List Nat)
    (texts : List String) (req : Request) (m : Memory) : Option Bytes := do
  guard (replay manager s start fs ks os && verify names manager s start fs bs ks os)
  let (_,rs) ← scan manager s os
  let row ← rs[req.index]?
  match row.terms with
  | .swap side _ _ full =>
    CodeC10DlmmDisclosure.check bs fs c keys es (signers rs idle) texts req.left req.right
      (result req.ctx (root (method side full)) req.bank m req.fuel)
  | _ => none

theorem missing {names : Names} {manager : Manager n} {s z : State n} {start : Word}
    {fs : List Evidence} {bs : List Bundle} {ks : List Codec}
    {os : List (Observation n)} {c : Codecs} {keys : Credentials} {es : List (Event p)}
    {idle : List Nat} {texts : List String} {req : Request} {m : Memory}
    {rs : List (Notice n)} {paid : Notice n} (seen : scan manager s os = some (z,rs))
    (member : paid ∈ rs) (gap : PrivateCoverage.includes c keys (p.secret paid.ticket.key) = false) :
    check names manager s start fs bs ks os c keys es idle texts req m = none := by
  simp only [check,seen,Option.bind_eq_bind,Option.bind_some]
  cases guard (replay manager s start fs ks os && verify names manager s start fs bs ks os)
      (f := Option) with
  | none => rfl
  | some =>
    cases rs[req.index]? with
    | none => rfl
    | some row =>
      simp only [Option.bind_some]
      split <;> first | rfl | exact CodeC10DlmmDisclosure.missing (.inr (enrolled member idle)) gap

/-- Use the exact indexed observations for both the posted operations and
    the privacy statement, including the raw bytes around the return. -/
def Certified (files : List Loaded) (table : Table) :=
  ∀ {n} {p : Population} {names : Names} {manager : Manager n} {s : State n}
    {db : Store} {fs : List Frame} {bs : List Bundle} {ks : List Codec}
    {os : List (Observation n)} {c : Codecs} {keys : Credentials} {es : List (Event p)}
    {idle : List Nat} {texts : List String} {req : Request} {m : Memory} {raw : Bytes},
    Ready manager s → trusted db fs → assumeRoots db fs bs →
    (∀ b ∈ os.map Observation.posted, ∃ x, b = PostedHistory.batch x) →
    req.ctx.image ∈ files → req.ctx.image.file.owner = CodePoolABI.owner →
    check names manager s (commitment db) (fs.map project) bs ks os c keys es idle texts req m =
      some raw →
    ∃ z rs row, scan manager s os = some (z,rs) ∧ rs[req.index]? = some row ∧
      Audited names manager s z db fs bs ks os rs ∧
      ∃ side amount minimum full, row.terms = .swap side amount minimum full ∧
      ∃ a l w f b k o x, (db :: fs.map Prod.fst)[req.index]? = some w ∧
        fs[req.index]? = some f ∧ bs[req.index]? = some b ∧ ks[req.index]? = some k ∧
        os[req.index]? = some o ∧ Entry names manager a l w f b k o x row ∧
        DlmmVerify.agrees o row ∧ Replayed files table manager o.policy a l x row ∧
        Returned req.ctx (root (method side full)) req.bank m req.fuel req.left req.right raw ∧
        (∀ cut, List.IsInfix cut raw → Protected bs (fs.map project) c keys es (signers rs idle) texts cut) ∧
        (∀ paid ∈ rs, PrivateCoverage.includes c keys (p.secret paid.ticket.key) = true ∧
          ∀ cut, List.IsInfix cut raw → PrivateCoverage.Protected (p.secret paid.ticket.key) cut) ∧
        (∀ proof ∈ b.proofs, Hidden (privateBytes proof) raw) ∧
        ∀ d l, setup req.ctx (root (method side full)) req.bank = some d → Fresh d m l →
          check names manager s (commitment db) (fs.map project) bs ks os c keys es idle texts req l =
            some raw

theorem certified {files : List Loaded} {roles : List AssetAccess.Entry} {table : Table}
    (runs : Histories files table) (secure : CodeC10PoolKeys.Secured files roles) :
    Certified files table := by
  intro n p names manager s db fs bs ks os c keys es idle texts req m raw
    ready trust roots origin mem owner passed
  simp only [check,Option.bind_eq_bind,Option.bind_eq_some_iff] at passed
  obtain ⟨_,guarded,⟨z,rs⟩,seen,row,hit,release⟩ := passed
  simp only [guard] at guarded
  split at guarded
  case isFalse => contradiction
  rename_i both
  obtain ⟨states,bins⟩ := Bool.and_eq_true_iff.mp both
  have audit := audited (history ready trust origin seen states) roots bins
  obtain ⟨a,l,w,f,b,k,o,x,dbHit,frameHit,openHit,codecHit,obsHit,entry,exec⟩ :=
    runs audit req.index row hit
  split at release <;> try contradiction
  rename_i side amount minimum full shape
  have rootOk := (secure req.ctx mem owner (method side full)).2.1
  obtain ⟨returned,safe⟩ := CodeC10DlmmDisclosure.admitted rootOk release
  refine ⟨z,rs,row,seen,hit,audit,side,amount,minimum,full,shape,a,l,w,f,b,k,o,x,
    dbHit,frameHit,openHit,codecHit,obsHit,entry,(DlmmVerify.exact.mp entry.computed).2,
    exec,returned,fun _ inc => CodeC10DlmmDisclosure.fragment safe inc,
    ?_,safe.state b (List.mem_of_getElem? openHit),?_⟩
  · intro paid member
    have found := enrolled member idle
    exact ⟨PrivateCoverage.includes_iff.mpr (safe.credentials.covered.2.1 _ (.inr found)),
      fun cut part => (CodeC10Intervals.safe safe.intervals part).1 _ (.inr found) |>.1⟩
  intro d other init fresh
  simp only [check,states,bins,Bool.and_self,guard,ite_true,Option.bind_eq_bind,
    pure,Option.bind_some,seen,hit,shape]
  rw [← CodeC10DlmmDisclosure.unchanged init fresh]
  exact release

end SoraSwap.CodeC10DlmmRelease
