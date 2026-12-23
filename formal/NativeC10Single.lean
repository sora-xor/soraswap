/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Deployment

/-!
An optional stricter receipt covers exactly one browser invocation with
nonempty committed principal effects. Count attempts, including empty
and rolled-back calls. Observations before and after the call are allowed.
-/
namespace SoraSwap.NativeC10Single
open MultiSigner (Step Call Row ledger invocations journal)
open SignerTimeline (Population)
open CodeC10Exposure (Run ops)
open CodeC10HostFrame (Word)
open CodeC10HostQueue (Input)
open NativeC10Deployment (Certified)
open NativeC10Authority (Invocation)
open NativeC10Live (Observe)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open NativeProgram (Store)
open NativeC10Privacy (View)
open NativeC10Routing (Domains)
open NativeC10Requests (Bound)
open WriterReceipt (Receipt)
open CanonicalRequest (Accepted)

variable {n : Nat} {p : Population}

/-- This count also includes attempts that have no journal row. -/
def count (xs : List (Step p n)) := (invocations xs).length

def check (attempts : Nat) (os : List (Ledger.Op n)) : Bool :=
  attempts == 1 && !os.isEmpty

variable {xs l rest : List (Step p n)} {call : Call n}

/-- Even a duplicate invocation with exactly the same tag must be counted. -/
theorem duplicate (os : List (Ledger.Op n)) (mid : List (Step p n)) (other : Call n) :
    check (count (l ++ .invoke call :: mid ++ .invoke other :: rest)) os = false := by
  simp only [count,invocations,List.filterMap_append,List.filterMap_cons,List.length_append,
    List.length_cons,check,Bool.and_eq_false_imp]
  have h : ∀ a b c : Nat, (a + (b+1) + (c+1) == 1) = false := by
    intro a b c
    simp only [beq_eq_false_iff_ne]
    omega
  simp [h]

theorem isolate (one : count xs = 1) (split : xs = l ++ .invoke call :: rest) :
    invocations l = [] ∧ invocations rest = [] ∧ invocations xs = [call.inv] := by
  have eq : invocations xs = invocations l ++ call.inv :: invocations rest := by
    simp [split,invocations]
  rw [count,eq,List.length_append,List.length_cons] at one
  have a := List.length_eq_zero_iff.mp (show (invocations l).length = 0 by omega)
  have b := List.length_eq_zero_iff.mp (show (invocations rest).length = 0 by omega)
  exact ⟨a,b,by rw [eq,a,b]; rfl⟩

theorem quiet (h : invocations xs = []) (s : Ledger.State n) :
    journal s xs = [] ∧ ledger s xs = s := by
  refine ⟨?_,by rw [ledger,h]; rfl⟩
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases a with
    | observe _ => exact ih h
    | invoke _ => simp [invocations] at h

theorem rows (s : Ledger.State n) {t : Ledger.State n}
    (before : invocations l = []) (after : invocations rest = [])
    (success : Ledger.run call.inv.auth s call.inv.ops = some t) :
    journal s (l ++ .invoke call :: rest) = call.inv.ops.map (Row.mk call.tag call.inv.entry) := by
  induction l with
  | nil => simp [journal,success,(quiet after t).1]
  | cons a l ih =>
    cases a with
    | observe _ => exact ih before
    | invoke _ => simp [invocations] at before

/-- The single call covers every committed operation in order. Its own
final state equals the ledger at the end of the entire history. -/
theorem exactCall {s : Ledger.State n} {t : Ledger.State n}
    (one : count xs = 1) (split : xs = l ++ .invoke call :: rest)
    (ok : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some t) :
    invocations xs = [call.inv] ∧ ledger s xs = t ∧
    Ledger.run call.inv.auth s call.inv.ops = some t ∧
    journal s xs = call.inv.ops.map (Row.mk call.tag call.inv.entry) ∧
    (journal s xs).map Row.op = call.inv.ops := by
  obtain ⟨a,b,all⟩ := isolate one split
  rw [(quiet a s).2] at ok
  have items := rows s a b ok
  rw [← split] at items
  refine ⟨all,?_,ok,items,?_⟩
  · simp [ledger,all,AssetTrace.execute,Ledger.commit,ok]
  · simp [items,List.map_map,Function.comp_def]

/-- Even at a repeated operation, the approval is the unique result
of the lookup for the entire batch. -/
theorem fixed {d : PostedHistory.Policy n} {s : Ledger.State n}
    {before after : List (Row n)} {row : Row n} {req : Accepted} {a : AssetPermit.Approval n}
    {left right : List (Ledger.Op n)} {u v t : Ledger.State n} {other : Call n}
    (one : count xs = 1) (tag : call.tag = some (a.ticket.key,req))
    (all : invocations xs = [call.inv])
    (items : journal s xs = call.inv.ops.map (Row.mk call.tag call.inv.entry))
    (approved : PostedHistory.Approved d (PostedHistory.batch call) a)
    (cut : journal s xs = before ++ row :: after)
    {b : AssetPermit.Approval n} {req' : Accepted}
    (rc : Receipt d s xs before row after l other rest left right u v t b req') :
    other = call ∧ b = a ∧ req' = req ∧ t = ledger s xs ∧
    left = before.map Row.op ∧ right = after.map Row.op := by
  obtain ⟨prior,_,used⟩ := isolate one rc.history
  have same := List.cons.inj (used.symm.trans all) |>.1
  have mem : row ∈ journal s xs := by simp [cut]
  rw [items] at mem
  obtain ⟨op,_,equal⟩ := List.mem_map.mp mem
  have tags : other.tag = call.tag :=
    rc.tag.trans (rc.identified.symm.trans (congrArg Row.tag equal).symm)
  have eq : other = call := by cases call; cases other; congr
  subst other
  have issued := (PostedHistory.lookup_iff.mpr rc.approved).symm.trans
    (PostedHistory.lookup_iff.mpr approved)
  have pair := Option.some.inj (rc.tag.symm.trans tag)
  have last := (exactCall one rc.history rc.completed).2.1
  have len := rc.prior
  rw [(quiet prior s).1,List.length_nil,Nat.zero_add] at len
  have part := (exactCall one rc.history rc.completed).2.2.2.2
  rw [cut,List.map_append,List.map_cons,rc.inside] at part
  have front := List.append_inj_left part (by simp [len])
  have back := List.append_inj_right part (by simp [len])
  exact ⟨rfl,Option.some.inj issued,(Prod.mk.inj pair).2,last.symm,front.symm,
    (List.cons.inj back).2.symm⟩

variable {i : Invocation} {read : Observe} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {d : Domains} {w v : Store} {tr : View n} {limit : Iroha.AssetKey → Nat}
  {protect : Iroha.AccountId → Bool} {cs : List NativeProgram.Call} {rs : List NativeDirect.Row}
  {log : List Iroha.LedgerEvent} {files : List CodeC10Policy.Loaded}
  {bundle : List AssetAccess.Entry} {r : Run n Word} {inputs : List (Input n)}

structure Single (i : Invocation) (read : Observe) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (d : Domains) (w : Store) (r : Run n Word) (call : Call n)
    (a : AssetPermit.Approval n) (req : Accepted) : Prop where
  one : invocations r.xs = [call.inv]
  nonempty : ops r ≠ []
  executed : Ledger.run call.inv.auth r.s call.inv.ops = some (ledger r.s r.xs)
  operations : ops r = call.inv.ops
  items : journal r.s r.xs = call.inv.ops.map (Row.mk call.tag call.inv.entry)
  approved : PostedHistory.lookup r.d (PostedHistory.batch call) = some a
  identified : call.tag = some (a.ticket.key,req)
  request : a.ticket.request = req.val
  protectedKey : ∀ j, ¬ SignerTimeline.Before (MultiSigner.events r.xs) j (.key a.ticket.key)
  each : ∀ before row after, journal r.s r.xs = before ++ row :: after →
    ∃ event e pre c native x y l rest u t,
      NativeC10Journal.Position i read enc chain m d w r before row after event e pre c native x y ∧
      Receipt r.d r.s r.xs before row after l call rest (before.map Row.op) (after.map Row.op)
        u t (ledger r.s r.xs) a req ∧
      Bound i (read before.length x) enc chain r.p r.d a req ∧
      Bound i (read (before.length + 1) y) enc chain r.p r.d a req

theorem certified
    (cert : Certified files bundle i read m protect limit d w v enc chain r inputs tr cs rs log)
    (pass : check (count r.xs) (ops r) = true) :
    ∃ call a req, Single i read enc chain m d w r call a req := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true',List.isEmpty_eq_false_iff] at pass
  obtain ⟨head,tail,first⟩ := List.exists_cons_of_ne_nil
    (show journal r.s r.xs ≠ [] by intro empty; exact pass.2 (by simp [ops,empty]))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pos⟩ := cert.atRow [] head tail first
  obtain ⟨l,call,rest,_,_,_,_,_,a,req,rc,_,_⟩ := pos.signed
  obtain ⟨only,last,run,items,all⟩ := exactCall pass.1 rc.history rc.completed
  refine ⟨call,a,req,only,pass.2,last.symm ▸ run,all,items,
    PostedHistory.lookup_iff.mpr rc.approved,rc.tag,rc.request,rc.protectedKey,?_⟩
  intro before row after cut
  obtain ⟨event,e,_,_,pre,c,_,_,native,_,x,y,_,_,_,_,_,_,_,here⟩ := cert.atRow _ _ _ cut
  obtain ⟨prior,other,remaining,left,right,u,t,z,b,otherReq,current,preOK,postOK⟩ := here.signed
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := fixed pass.1 rc.tag only items rc.approved cut current
  exact ⟨event,e,pre,c,native,x,y,prior,remaining,u,t,here,current,preOK,postOK⟩

end SoraSwap.NativeC10Single
