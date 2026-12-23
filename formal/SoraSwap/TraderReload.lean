/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StorageFailures

/-!
Trader loadPendingTrades and fresh session maps, including the data left
by failed writes. Input rows use the StorageHistory representation after
JSON and scope decoding. A present hash is a string. Timestamps are
rendered numbers. No reminder establishes a submission or an outcome.
-/
namespace SoraSwap.TraderReload

open StorageHistory (Scope Row Reminder Session pack matching snapshot key_eq)
open Privacy (Receipt)
open Privacy.Source (sessionKey)
open StorageFailures (Attempt Observation Policy issue execute successful)
open Persistence (Store)

abbrev Entry := Scope × Reminder

def hashOK (h : String) : Bool :=
  h.length == 64 && h.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) &&
    h.toList.any (· != '0')

def timeOK (text : String) : Bool :=
  let n := Nat.ofDigitChars 10 text.toList 0
  n.repr == text && 0 < n && n ≤ 8640000000000000

def label (labels : List String) (name : String) :=
  if name ∈ labels then name else "Trade"

def scope : List String → Option Scope
  | [env,chain,url,who] => some ⟨env,chain,url,who⟩
  | _ => none

def admit (labels : List String) (row : Row) : Option Entry := do
  let who ← scope row.1
  let name := label labels ((row.2.lookup "label").getD "Trade")
  match row.2.lookup "hash" with
  | some h => if hashOK h then some (who,.hashed name h) else none
  | none =>
    let t ← row.2.lookup "startedAtMs"
    if timeOK t then some (who,.started name t) else none

/-- The restored marker belongs to memory only. All other fields,
    including any original request, note or outcome, start empty. -/
def restore (e : Entry) : Receipt :=
  match e.2 with
  | .hashed name h =>
    ⟨e.1.read,fun key => match key with
      | "label" => name | "hash" => h | "restored" => "true" | _ => "",true,false⟩
  | .started name t =>
    ⟨e.1.read,fun key => match key with
      | "label" => name | "startedAtMs" => t | _ => "",false,false⟩

def rowOf (e : Entry) := Privacy.stored (restore e)

def normalize (labels : List String) (r : Row) := (admit labels r).map rowOf

variable {labels : List String} {row : Row} {e : Entry}

theorem hashExact (h : String) :
    hashOK h = true ↔ h.length = 64 ∧
      (∀ c ∈ h.toList, ('0' ≤ c ∧ c ≤ '9') ∨ ('a' ≤ c ∧ c ≤ 'f')) ∧
      ∃ c ∈ h.toList, c ≠ '0' := by
  simp [hashOK,Char.isDigit,List.all_eq_true,List.any_eq_true,and_assoc]
  intros
  rfl

theorem timeExact (s : String) :
    timeOK s = true ↔ ∃ n : Nat, s = n.repr ∧ 0 < n ∧ n ≤ 8640000000000000 := by
  simp only [timeOK,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨eq,pos⟩,upper⟩
    exact ⟨_,eq.symm,pos,upper⟩
  · rintro ⟨n,rfl,pos,upper⟩
    rw [Nat.toList_repr,Nat.ofDigitChars_ten_toDigits]
    exact ⟨⟨rfl,pos⟩,upper⟩

theorem projected (who : Scope) (name value : String) :
    rowOf (who,.hashed name value) = (who.key,[("hash",value),("label",name)]) ∧
    rowOf (who,.started name value) = (who.key,[("label",name),("startedAtMs",value)]) :=
  ⟨rfl,rfl⟩

theorem restored (e : Entry) :
    (restore e).resolved = false ∧
    (restore e).fields "restored" = (if (restore e).hasHash then "true" else "") ∧
    ∀ k, k ∉ ["label","hash","restored","startedAtMs"] → (restore e).fields k = "" := by
  obtain ⟨who,m⟩ := e
  cases m <;> refine ⟨rfl,rfl,fun k missing => ?_⟩ <;>
    simp only [restore] <;> split <;> simp_all

theorem omitted {other : Row} (same : row.1 = other.1)
    (fields : ∀ k ∈ ["hash","label","startedAtMs"], row.2.lookup k = other.2.lookup k) :
    admit labels row = admit labels other := by
  simp only [admit,same,fields "hash" (by simp),fields "label" (by simp),
    fields "startedAtMs" (by simp)]

private theorem stableLabel (labels : List String) (s : String) :
    label labels (label labels s) = label labels s := by
  unfold label
  split <;> simp_all

private theorem scopeOf {keys : List String} {s : Scope} (ok : scope keys = some s) :
    keys = s.key := by
  unfold scope at ok
  split at ok
  · cases ok; rfl
  · contradiction

private theorem acceptKey (s : Scope) : scope s.key = some s := by cases s; rfl

/-- Accepted reminders retain their encoded scope and survive a second
    pass over the exact projection persisted by the trader. -/
theorem stable (ok : admit labels row = some e) :
    row.1 = e.1.key ∧ admit labels (rowOf e) = some e := by
  obtain ⟨s,keys,read⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at read
  cases hash : row.2.lookup "hash" with
  | some h =>
    simp only [hash] at read
    split at read
    · rename_i valid
      cases read
      refine ⟨scopeOf keys,?_⟩
      rw [(projected ..).1]
      simp [admit,acceptKey,stableLabel,valid,List.lookup]
    · contradiction
  | none =>
    simp only [hash] at read
    obtain ⟨t,_,seen⟩ := Option.bind_eq_some_iff.mp read
    split at seen
    · rename_i valid
      cases seen
      refine ⟨scopeOf keys,?_⟩
      rw [(projected ..).2]
      simp [admit,acceptKey,stableLabel,valid,List.lookup]
    · contradiction

/-- In particular, a malformed present hash never falls back to a time.
    No arbitrary label can enter the restored map outside the catalog
    and its fixed fallback. -/
theorem accepted (ok : admit labels row = some e) :
    ∃ name, (name ∈ labels ∨ name = "Trade") ∧
      ((∃ h, e.2 = .hashed name h ∧ row.2.lookup "hash" = some h ∧ hashOK h = true) ∨
       (∃ t, e.2 = .started name t ∧ row.2.lookup "hash" = none ∧
          row.2.lookup "startedAtMs" = some t ∧ timeOK t = true)) := by
  obtain ⟨s,_,read⟩ := Option.bind_eq_some_iff.mp ok
  refine ⟨label labels ((row.2.lookup "label").getD "Trade"),?_,?_⟩
  · unfold label
    split <;> simp_all
  cases hash : row.2.lookup "hash" with
  | some h =>
    simp only [hash] at read
    split at read
    · rename_i valid
      cases read
      exact .inl ⟨h,rfl,rfl,valid⟩
    · contradiction
  | none =>
    simp only [hash] at read
    obtain ⟨t,found,seen⟩ := Option.bind_eq_some_iff.mp read
    split at seen
    · rename_i valid
      cases seen
      exact .inr ⟨t,rfl,rfl,found,valid⟩
    · contradiction

/-- Update an existing Map entry in place or insert at the end in order
    of first acceptance. Repeated receipts are not deduplicated. -/
def push (e : Entry) : List Session → List Session
  | [] => [(e.1,[restore e])]
  | x :: xs =>
    if x.1 = e.1 then (x.1,x.2 ++ [restore e]) :: xs else x :: push e xs

def add (labels : List String) (ss : List Session) (r : Row) :=
  match admit labels r with
  | some item => push item ss
  | none => ss

def load (labels : List String) (rows : List Row) := rows.foldl (add labels) []

private theorem pushed (e : Entry) (ss : List Session) (who : Scope) :
    who ∈ (push e ss).map Prod.fst ↔ who = e.1 ∨ who ∈ ss.map Prod.fst := by
  induction ss with
  | nil => simp [push]
  | cons x ss ih =>
    simp only [push]
    split
    · rename_i same
      simp [same]
    · simp [ih,or_left_comm]

private theorem distinct (e : Entry) {ss : List Session} (ok : (ss.map Prod.fst).Nodup) :
    ((push e ss).map Prod.fst).Nodup := by
  induction ss with
  | nil => simp [push]
  | cons x ss ih =>
    simp only [List.map_cons,List.nodup_cons] at ok
    simp only [push]
    split
    · exact List.nodup_cons.mpr ok
    · rename_i away
      exact List.nodup_cons.mpr ⟨fun hit => (pushed e ss x.1).mp hit |>.elim away ok.1,ih ok.2⟩

private theorem selected (who s : Scope) (rs : List Receipt) (ss : List Session) :
    matching who (pack ((s,rs) :: ss)) =
      (if s = who then snapshot s rs else []) ++ matching who (pack ss) := by
  rw [show pack ((s,rs) :: ss) = snapshot s rs ++ pack ss by simp [pack]]
  simp only [matching,List.filter_append]
  congr 1
  split
  · rename_i same
    apply List.filter_eq_self.mpr
    intro row mem
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact decide_eq_true (congrArg Scope.key same)
  · rename_i diff
    apply List.filter_eq_nil_iff.mpr
    intro row mem
    obtain ⟨r,h,rfl⟩ := List.mem_map.mp mem
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp h).1
    exact fun yes => diff ((key_eq _ _).mp (of_decide_eq_true yes))

private theorem empty {who : Scope} {ss : List Session} (miss : who ∉ ss.map Prod.fst) :
    matching who (pack ss) = [] := by
  induction ss with
  | nil => rfl
  | cons x ss ih =>
    obtain ⟨s,rs⟩ := x
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    simp [selected,Ne.symm miss.1,ih miss.2]

private theorem appended (e : Entry) (rs : List Receipt) :
    snapshot e.1 (rs ++ [restore e]) = snapshot e.1 rs ++ [rowOf e] := by
  obtain ⟨s,m⟩ := e
  cases m <;> simp only [snapshot,Privacy.pending,List.map_append,List.filter_append] <;> rfl

private theorem next (who : Scope) (e : Entry) {ss : List Session}
    (ok : (ss.map Prod.fst).Nodup) :
    matching who (pack (push e ss)) =
      matching who (pack ss) ++ if e.1 = who then [rowOf e] else [] := by
  induction ss with
  | nil =>
    have one : snapshot e.1 [restore e] = [rowOf e] := appended e []
    simp [push,selected,one,show matching who (pack []) = [] from rfl]
  | cons x ss ih =>
    obtain ⟨s,rs⟩ := x
    simp only [List.map_cons,List.nodup_cons] at ok
    by_cases same : s = e.1
    · subst s
      by_cases pick : e.1 = who
      · subst who
        simp [push,selected,empty ok.1,appended]
      · simp [push,selected,pick]
    · simp [push,selected,same,ih ok.2]

private theorem loaded (labels : List String) (rows : List Row) (who : Scope)
    {ss : List Session} (ok : (ss.map Prod.fst).Nodup) :
    let result := rows.foldl (add labels) ss
    (result.map Prod.fst).Nodup ∧
    matching who (pack result) = matching who (pack ss) ++
      (matching who rows).filterMap (normalize labels) := by
  induction rows generalizing ss with
  | nil => exact ⟨ok,(List.append_nil _).symm⟩
  | cons r rows ih =>
    dsimp only [List.foldl_cons,add]
    cases input : admit labels r with
    | none =>
      obtain ⟨nd,eq⟩ := ih ok
      refine ⟨nd,?_⟩
      by_cases same : r.1 = who.key <;>
        simpa only [matching,List.filter_cons,decide_eq_true_eq,same,↓reduceIte,
          normalize,List.filterMap_cons,input,Option.map_none] using eq
    | some item =>
      obtain ⟨nd,eq⟩ := ih (distinct item ok)
      refine ⟨nd,?_⟩
      rw [eq,next who item ok,List.append_assoc]
      simp only [matching,List.filter_cons,(stable input).1,decide_eq_true_eq,key_eq]
      by_cases same : item.1 = who <;>
        simp [same,normalize,input]

/-- Selection after a reload is exactly the normalized projection for
    that scope, preserving order and multiplicity even across interleaving. -/
theorem projection (labels : List String) (rows : List Row) (who : Scope) :
    ((load labels rows).map Prod.fst).Nodup ∧
    matching who (pack (load labels rows)) =
      (matching who rows).filterMap (normalize labels) :=
  loaded labels rows who (ss := []) (by simp)

/-- Additional save and reload passes do not change the reminders
    selected for any scope when the action-label set stays fixed. -/
theorem repeated (labels : List String) (rows : List Row) (who : Scope) :
    matching who (pack (load labels (pack (load labels rows)))) =
      matching who (pack (load labels rows)) := by
  rw [(projection labels _ who).2,(projection labels rows who).2,List.filterMap_filterMap]
  apply congrArg (fun f : Row → Option Row => (matching who rows).filterMap f)
  funext r
  cases test : admit labels r with
  | none => simp [normalize,test]
  | some item => simp [normalize,test,(stable test).2]

/-- Existing in-memory sessions from other scopes survive later saves.
    An overwrite of that scope uses the ordinary pending projection. -/
theorem saved (labels : List String) (rows : List Row) (who selected : Scope) (rs : List Receipt) :
    matching who (pack (StorageHistory.put selected rs (load labels rows))) =
      if selected = who then snapshot selected rs else
        (matching who rows).filterMap (normalize labels) := by
  rw [StorageHistory.replace,(projection labels rows who).2]

/-- Each visit begins in a fresh tab session map. The selected scope,
    action labels, and storage read result are public inputs. A failed
    getItem or parse starts from an empty map and leaves the slot intact. -/
structure Visit where
  selected : Scope
  readable : Bool
  actions : List ConsoleStorage.Action

structure Config where
  labels : List String
  lower : String → String
  console : ConsoleStorage.Serialize
  encode : StorageHistory.Encode
  decode : String → List Row
  policy : Policy

def openTab (cfg : Config) (store : Store) (who : Scope) (readable : Bool) :
    StorageHistory.Browser :=
  let fresh : StorageHistory.Browser := ⟨who,[],store⟩
  let rows := if readable then StorageHistory.readTab cfg.decode fresh else []
  {fresh with sessions := load cfg.labels rows}

/-- Retain each cold start and the cumulative writer log, including
    failed attempts. The next read uses the last actual store. -/
def history (cfg : Config) (prior : Observation) :
    List Visit → List StorageHistory.Browser × Observation
  | [] => ([],prior)
  | v :: vs =>
    let begin := openTab cfg prior.store v.selected v.readable
    let endObs := execute cfg.policy cfg.encode begin prior.log
      (v.actions.map (ConsoleStorage.event cfg.lower cfg.console))
    let tail := history cfg endObs vs
    (begin :: tail.1,tail.2)

def Aligned (lower : String → String) : List Visit → List Visit → Prop
  | [],[] => True
  | x :: xs,y :: ys => x.selected = y.selected ∧ x.readable = y.readable ∧
    ConsoleStorage.Aligned lower x.actions y.actions ∧ Aligned lower xs ys
  | _,_ => False

/-- Changing omitted receipt details, resolved receipts or classified
    console fields preserves all attempted operations and results,
    intermediate storage contents, and every restored session map. -/
theorem identical (cfg : Config) (prior : Observation) {xs ys : List Visit}
    (same : Aligned cfg.lower xs ys) :
    history cfg prior xs = history cfg prior ys := by
  induction xs generalizing prior ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨who,readable,actions,tail⟩ := same
      let b := openTab cfg prior.store y.selected y.readable
      have eq := (ConsoleStorage.raw cfg.lower cfg.console cfg.encode
        (s := b) (t := b) ⟨rfl,rfl,rfl⟩ actions).1
      simp only [history,who,readable,StorageFailures.replay,StorageFailures.plan]
      rw [eq,ih _ tail]

private theorem writes (policy : Policy) (origin : Store) (ops : StorageHistory.Writes)
    (prior : Observation) (ok : prior.store = Persistence.run origin (successful prior.log)) :
    let now := ops.foldl (issue policy) prior
    now.store = Persistence.run origin (successful now.log) := by
  induction ops generalizing prior with
  | nil => exact ok
  | cons op ops ih =>
    apply ih (issue policy prior op)
    cases h : policy prior op <;>
      simp [issue,successful,h,Persistence.run,List.foldl_append] at ok ⊢ <;> rw [ok]

theorem audit (cfg : Config) (origin : Store) (visits : List Visit) (prior : Observation)
    (ok : prior.store = Persistence.run origin (successful prior.log)) :
    let final := (history cfg prior visits).2
    final.store = Persistence.run origin (successful final.log) := by
  induction visits generalizing prior with
  | nil => exact ok
  | cons v vs ih =>
    simp only [history,StorageFailures.replay]
    apply ih
    exact writes _ _ _ _ ok

/-- Read the last successful save or removal through any number of visits
    and later failed attempts. Only that value needs to round-trip. -/
theorem recovered (cfg : Config) (origin : Store) (visits : List Visit)
    (before after : StorageHistory.Writes) (rows : List Row) (who : Scope)
    (written : successful (history cfg ⟨origin,[]⟩ visits).2.log =
      before ++ (.tab sessionKey, StorageHistory.payload cfg.encode rows) :: after)
    (last : .tab sessionKey ∉ after.map Prod.fst)
    (codec : rows ≠ [] → cfg.decode (cfg.encode rows) = rows) :
    let store := (history cfg ⟨origin,[]⟩ visits).2.store
    matching who (pack (openTab cfg store who true).sessions) =
      (matching who rows).filterMap (normalize cfg.labels) := by
  have final := audit cfg origin visits ⟨origin,[]⟩ rfl
  dsimp only at final
  rw [written] at final
  have key : (history cfg ⟨origin,[]⟩ visits).2.store (.tab sessionKey) =
      StorageHistory.payload cfg.encode rows := by
    rw [final]
    unfold Persistence.run
    rw [List.foldl_append,List.foldl_cons]
    exact (Persistence.unrelated _ _ _ last).trans (by simp)
  simp only [openTab,StorageHistory.readTab,key,↓reduceIte]
  cases rows with
  | nil => rfl
  | cons r rows =>
    simp only [StorageHistory.payload,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
      Option.map_some,Option.getD_some,codec (by simp)]
    exact (projection ..).2

end SoraSwap.TraderReload
