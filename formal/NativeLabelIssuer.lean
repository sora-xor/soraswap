/- SPDX-License-Identifier: Apache-2.0 -/
import NativeLabels
import SoraSwap.PrivateLabels

/-!
A private append-only dictionary issues a list of numbers for each
packet. Only the current packet, its response and the numeric cursor
are needed by the client. Integrity of issuer responses is a premise.
-/
namespace SoraSwap.NativeLabelIssuer

open PrivateLabels (Book code)
open LabelProjection (Atom Code Exact)
open NativeLabels (State reads held domain encode)
open NativeSeries (Settings Packet audit)
open NativeSeriesCursor (Cursor remember)
open NativeCompact (Record)
open AssetAccess (Entry)
open AssetPath (Rule)

variable {n : Nat} {f g : Code} {d : Settings n} {x : Packet n}
  {ps qs : List (Packet n)} {table : List Rule} {fs : List AssetBinding.Function}
  {entries : List Entry} {maximum : Nat}

def book (ps : List (Packet n)) : Book Atom := PrivateLabels.add [] (domain ps)
def name (ps : List (Packet n)) := code (book ps)
def view (d : Settings n) (ps : List (Packet n)) := encode (name ps) d (remember ps)

theorem exactNames (ps : List (Packet n)) : Exact (name ps) (domain ps) := by
  have mem : domain ps ⊆ book ps := fun _ h => PrivateLabels.member.mpr (Or.inr h)
  exact fun _ a _ b => (PrivateLabels.exact_code (mem a) (mem b)).mp

theorem enroll (ps : List (Packet n)) (x : Packet n) :
    book (ps ++ [x]) = PrivateLabels.add (book ps) (reads x) := by
  simp only [book,domain,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.append_nil,PrivateLabels.add_append]

theorem unchanged (ps qs : List (Packet n)) :
    encode (name (ps ++ qs)) d (remember ps) = view d ps := by
  apply NativeLabels.stable
  intro a h
  have mem : a ∈ book ps := PrivateLabels.member.mpr (Or.inr (NativeLabels.retained ps h))
  simp only [name,book,domain,List.flatMap_append,PrivateLabels.add_append]
  exact PrivateLabels.stable _ _ mem

theorem local_step (s : State) (same : ∀ a ∈ reads x, f a = g a) :
    NativeLabels.advance f table fs d maximum s x = NativeLabels.advance g table fs d maximum s x := by
  have proj := LabelProjection.stable (s := x.summary)
    (fun a h => same a (List.mem_append_left _ h))
  have agree : ∀ q ∈ x.requests, f (.request q) = g (.request q) :=
    fun _ h => same _ (List.mem_append_right _ (List.mem_map_of_mem h))
  have fresh : NativeLabels.fresh f s x.requests = NativeLabels.fresh g s x.requests := by
    unfold NativeLabels.fresh
    apply congrArg List.eraseDups
    apply List.filter_congr
    intro q h
    rw [agree q h]
  have ids : NativeLabels.ids f (NativeLabels.fresh g s x.requests) =
      NativeLabels.ids g (NativeLabels.fresh g s x.requests) :=
    List.map_congr_left fun _ h => agree _ (List.mem_filter.mp (List.mem_eraseDups.mp h)).1
  have step : NativeLabels.add f d s x = NativeLabels.add g d s x := by
    simp only [NativeLabels.add,proj,fresh,ids]
  rw [NativeLabels.advance,NativeLabels.advance,step]

def restore (xs : List Atom) (response : List Nat) (a : Atom) :=
  (response[code xs a]?).getD 0

theorem restore_eq (server xs : List Atom) {a : Atom} (h : a ∈ xs) :
    restore xs (PrivateLabels.release server xs) a = code (PrivateLabels.add server xs) a := by
  simp only [restore,PrivateLabels.release,List.getElem?_map,
    List.getElem?_eq_getElem (PrivateLabels.valid h),PrivateLabels.read h]
  rfl

def client (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (s : State) (x : Packet n) (response : List Nat) :=
  if response.length = (reads x).length then
    NativeLabels.advance (restore (reads x) response) table fs d maximum s x
  else none

theorem wrong_length {response : List Nat} (s : State) (size : response.length ≠ (reads x).length) :
    client table fs d maximum s x response = none := by
  rw [client,ite_eq_right size]

theorem client_eq (server : Book Atom) (s : State) :
    client table fs d maximum s x (PrivateLabels.release server (reads x)) =
      NativeLabels.advance (code (PrivateLabels.add server (reads x))) table fs d maximum s x := by
  rw [client,ite_eq_left (PrivateLabels.length ..)]
  exact local_step s (fun _ h => restore_eq _ _ h)

def extend (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (prior : Option (Book Atom × State × List Record)) (x : Packet n) :=
  prior.bind fun (server,s,os) =>
    (client table fs d maximum s x (PrivateLabels.release server (reads x))).map
      fun (next,out) => (PrivateLabels.add server (reads x),next,os ++ [out])

def pairState (d : Settings n) (server : Book Atom) (old : Option (Cursor × List Record)) :=
  old.map fun (s,os) => (server,encode (code server) d s,os)

def saved (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  pairState d (book ps) (NativeSeriesCursor.saved table fs d maximum ps)

def session (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  ps.foldl (extend table fs d maximum) (some ([],NativeLabels.empty,[]))

def run (table : List Rule) (fs : List AssetBinding.Function) (d : Settings n)
    (maximum : Nat) (ps : List (Packet n)) :=
  (session table fs d maximum ps).map Prod.snd

theorem push :
    extend table fs d maximum (saved table fs d maximum ps) x =
      saved table fs d maximum (ps ++ [x]) := by
  rw [saved,saved,← NativeSeriesCursor.push,NativeSeriesCursor.saved]
  cases audit table fs d maximum ps with
  | none => rfl
  | some os =>
    have ok : Exact (code (book (ps ++ [x]))) (held (remember ps) ++ reads x) :=
      NativeLabels.step_exact (exactNames (ps ++ [x]))
    have st : encode (code (book ps)) d (remember ps) =
        encode (code (book (ps ++ [x]))) d (remember ps) := (unchanged ps [x]).symm
    simp only [extend,pairState,Option.map_some,Option.bind_some,client_eq,← enroll,st,
      NativeLabels.advance_eq ok,NativeSeriesCursor.extend,NativeLabels.projectResult]
    cases NativeSeriesCursor.advance table fs d maximum (remember ps) x <;> rfl

theorem resume :
    qs.foldl (extend table fs d maximum) (saved table fs d maximum ps) =
      saved table fs d maximum (ps ++ qs) := by
  induction qs generalizing ps with
  | nil => rw [List.append_nil]; rfl
  | cons x xs ih =>
    rw [List.foldl_cons,push,ih,List.append_assoc,List.singleton_append]

theorem session_eq :
    session table fs d maximum ps = saved table fs d maximum ps := by
  have base : NativeSeriesCursor.saved table fs d maximum [] = some (NativeSeriesCursor.empty,[]) :=
    (NativeSeriesCursor.run_eq ..).symm
  have start : saved table fs d maximum [] = some ([],NativeLabels.empty,[]) := by
    rw [saved,base]
    rfl
  rw [session,← start,resume,List.nil_append]

theorem run_eq :
    run table fs d maximum ps =
      (audit table fs d maximum ps).map (fun os => (view d ps,os)) := by
  rw [run,session_eq,saved,NativeSeriesCursor.saved]
  cases audit table fs d maximum ps <;> rfl

theorem refusal (failed : run table fs d maximum ps = none) :
    run table fs d maximum (ps ++ qs) = none := by
  rw [run,session_eq,Option.map_eq_none_iff] at failed
  rw [run,session_eq,← resume,failed]
  induction qs with
  | nil => rfl
  | cons x xs ih => exact ih

def Checked (entries : List Entry) (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} {p : SignerTimeline.Population} (d : Settings n) (s : Ledger.State n)
    (w : NativeProgram.Store) (bs : List (NativeSeries.Block p n)) (z : NativeProgram.Store)
    (os : List Record) (maximum : Nat) (cursor : State),
    SharedSafety.Coherent (MultiSigner.events (NativeSeries.steps bs)) → (∀ k, p.fields k = BodyCodec.decode) →
    NativeScale.Matches d.layout s w.numeric.ledger → LedgerScale.Safe d.layout.scale s →
    NativeSeries.Runs d s w bs z →
    run table fs d maximum (NativeSeries.packets table d s w bs) = some (cursor,os) →
    cursor = view d (NativeSeries.packets table d s w bs) ∧
    cursor.reserved = SharedBudget.cap (NativeSeries.requests bs) d.wallet.amount ∧
    cursor.reserved ≤ maximum ∧
    NativeSeriesProof.Report entries table fs d s w bs z os maximum

theorem verified (full : NativeSeriesProof.Checked entries table fs) :
    Checked entries table fs := by
  intro n p d s w bs z os maximum cursor directory codec initial safe observed ok
  rw [run_eq,Option.map_eq_some_iff] at ok
  obtain ⟨records,pass,eq⟩ := ok
  cases eq
  have total : (view d (NativeSeries.packets table d s w bs)).reserved =
      SharedBudget.cap (NativeSeries.requests bs) d.wallet.amount := by
    unfold view encode remember SharedBudget.cap
    simp only [NativeSeries.request_list]
  exact ⟨rfl,total,total.symm ▸ (NativeSeries.audit_iff.mp pass).2.1,
    full d s w bs z os maximum directory codec initial safe observed pass⟩

end SoraSwap.NativeLabelIssuer
