/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Gate
import NativeC10Verification

/-!
At each index of a checked journal, join the authenticated browser
request, the captured C10 event, its retained stamp and the native
handler, with the same identities before and after the step.
-/
namespace SoraSwap.NativeC10Journal
open CodeC10Exposure (Run Checked Literals ops)
open CodeC10HostQueue (Input Effect)
open CodeC10HostFrame (Word)
open CodeC10Events (Event)
open MultiSigner (Row journal)
open NativeOwnerRules (Encoding)
open NativeC10Gate (project gate Identified)
open NativeC10Requests (Bound)
open NativeC10Authority (Invocation)
open NativeC10Live (Observe Audited)
open NativeC10Routing (Domains actor dispatch)
open NativeC10Identity (World Live)
open NativeScale (Layout)
open NativeProgram (Store Call Step)
open WriterReceipt (Receipt)

variable {n : Nat}

def Signed (i : Invocation) (enc : Encoding) (chain : UInt16) (r : Run n Word)
    (w v : World) (before : List (Row n)) (row : Row n) (after : List (Row n)) :=
  ∃ l call rest left right u z t a req,
    Receipt r.d r.s r.xs before row after l call rest left right u z t a req ∧
    Bound i w enc chain r.p r.d a req ∧ Bound i v enc chain r.p r.d a req

structure Position (i : Invocation) (read : Observe) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (d : Domains) (w : Store) (r : Run n Word)
    (before : List (Row n)) (row : Row n) (after : List (Row n))
    (event : Event Word String) (e : Effect n) (pre : List Call)
    (c : Call) (native : NativeDirect.Row) (x y : Store) : Prop where
  order : pre.length = before.length
  prior : NativeProgram.run w pre = .ok x
  dispatched : dispatch m d e = some c
  step : Step x c native y
  operation : CodeC10HostQueue.project e.instruction = some row.op ∧
    event.card.op = AssetTrace.kind row.op.action ∧ native.segment.operation = m.event row.op
  actor : c.actor = NativeC10Routing.actor e ∧ native.actor = NativeC10Routing.actor e
  first : Identified i e.origin (read before.length x) event
  last : Identified i e.origin (read (before.length + 1) y) event
  signed : Signed i enc chain r (read before.length x) (read (before.length + 1) y)
    before row after

variable {i : Invocation} {read : Observe} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w v : Store} {es : List (Effect n)}
  {cs : List Call} {rs : List NativeDirect.Row}
  {files : List CodeC10Policy.Loaded} {bundle : List AssetAccess.Entry}
  {names : CodePublicFrame.Names n} {lit : Literals} {r : Run n Word}
  {before after : List (Row n)} {row : Row n}

theorem locate {α : Type} {xs : List α} {j : Nat} (ok : j < xs.length) :
    ∃ left x right, xs = left ++ x :: right ∧ left.length = j ∧ xs[j]? = some x := by
  induction xs generalizing j with
  | nil => simp at ok
  | cons a xs ih =>
    cases j with
    | zero => exact ⟨[],a,xs,rfl,rfl,rfl⟩
    | succ j =>
      obtain ⟨left,x,right,rfl,len,hit⟩ := ih (Nat.lt_of_succ_lt_succ ok)
      exact ⟨a :: left,x,right,rfl,by simp [len],by simpa using hit⟩


theorem kind {env : SourceBatch.Inputs n} {rows : List (Row n)} {j : Nat}
    {calls : List (Event Word String)} {event : Event Word String}
    (aligned : CodeC10Recording.Aligned env rows calls)
    (op : rows[j]? = some row) (call : calls[j]? = some event) :
    event.card.op = AssetTrace.kind row.op.action := by
  induction aligned generalizing j with
  | nil => simp at op
  | cons h _ ih =>
    cases j with
    | succ j => exact ih (by simpa using op : _[j]? = some row) (by simpa using call)
    | zero =>
      simp at op call
      subst row event
      obtain ⟨_,_,_,_,_,_,_,_,_,_,_,witness,_⟩ := h
      exact witness.ledger

theorem projectAt {left right : List (Effect n)} {e : Effect n}
    (equal : left.length = before.length)
    (ordered : (left ++ e :: right).mapM (fun a => CodeC10HostQueue.project a.instruction) =
      some ((before ++ row :: after).map Row.op)) :
    CodeC10HostQueue.project e.instruction = some row.op := by
  induction left generalizing before with
  | nil =>
    obtain rfl : before = [] := List.length_eq_zero_iff.mp equal.symm
    simp [List.mapM_cons,Option.bind_eq_some_iff] at ordered
    exact ordered.1
  | cons a rest ih =>
    cases before with
    | nil => simp at equal
    | cons b before =>
      simp [List.mapM_cons,Option.bind_eq_some_iff] at ordered
      exact ih (by simpa using equal : rest.length = before.length) (by simpa [Option.bind_eq_some_iff] using ordered.2)

theorem atRow {table : CodeC10Dispatch.Table}
    (coverage : CodeC10Coverage.Verified files bundle table)
    (physical : NativeC10Settlement.Settlement m w v (MultiSigner.ledger r.s r.xs) (ops r) rs)
    (ordered : es.mapM (fun e => CodeC10HostQueue.project e.instruction) = some (ops r))
    (checked : Checked files bundle names lit r)
    (count : es.length = (journal r.s r.xs).length)
    (verified : Audited i read (gate i (project enc chain r)) m d w es cs rs v)
    (cut : journal r.s r.xs = before ++ row :: after) :
    ∃ event e left right pre c post early native late x y,
      r.calls[before.length]? = some event ∧ CodeC10Events.Valid files event ∧
      es = left ++ e :: right ∧ left.length = before.length ∧
      cs = pre ++ c :: post ∧ rs = early ++ native :: late ∧ early.length = before.length ∧
      Position i read enc chain m d w r before row after event e pre c native x y := by
  have lt : before.length < (journal r.s r.xs).length := by simp [cut]
  obtain ⟨_,event,_,_,_,host⟩ := locate (xs := r.calls) (j := before.length)
    (by rw [checked.capture.count]; exact lt)
  obtain ⟨left,e,right,split,len,_⟩ := locate (xs := es) (j := before.length)
    (by rw [count]; exact lt)
  obtain ⟨x,y,c,native,pre,post,early,late,calls,rows,front,back,prior,hit,step,first,last,_⟩ :=
    verified.each.position split
  simp only [Nat.zero_add,len] at first last
  have request : (journal r.s r.xs)[before.length]? = some row := by simp [cut]
  obtain ⟨preRoot,one⟩ := NativeC10Gate.atIndex first request host
  obtain ⟨postRoot,two⟩ := NativeC10Gate.atIndex last request host
  obtain ⟨l,call,rest,a,b,u,z,t,approval,req,receipt⟩ :=
    WriterReceipt.atRow checked.audit.audit checked.audit.codec cut
  have operation := physical.ordered
  rw [NativeC10Settlement.tagged,NativePosting.selected_mark,NativeEffects.principal,
    NativeDirect.segments,rows,ops,cut] at operation
  have matchRow : native.segment.operation = m.event row.op := by
    have pos := congrArg (fun items => items[early.length]?) operation
    have lengths := back.trans len
    simp [lengths] at pos
    exact pos
  rw [ops,cut,split] at ordered
  have pair := kind (CodeC10Exposure.aligned coverage checked) request host
  have stamp := (NativeC10Routing.properties hit).1
  exact ⟨event,e,left,right,pre,c,post,early,native,late,x,y,host,
    checked.valid event (List.mem_of_getElem? host),split,len,calls,rows,back.trans len,
    front.trans len,prior,hit,step,⟨projectAt len ordered,pair,matchRow⟩,⟨stamp,step.actor.trans stamp⟩,one,two,
    l,call,rest,a,b,u,z,t,approval,req,receipt,NativeC10Requests.linked receipt preRoot,
    NativeC10Requests.linked receipt postRoot⟩

end SoraSwap.NativeC10Journal
