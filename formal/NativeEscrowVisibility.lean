/- SPDX-License-Identifier: Apache-2.0 -/
import NativeEscrowExample

/-! A client can use prior aggregate replies to choose a nonce and
signature. The same server chooses the context in both executions.
Only attempts actually made in the first run need to be compared. -/
namespace SoraSwap.NativeEscrowVisibility
open NativeStatementTicket (Base Ticket describe Approved)
open NativeBranchAccess (replies position)
open NativeEscrowChain (routes)
open NativeEscrowAccess (restrict)
open NativeProgram (Store)
open StatementAuthority (Request Context Attempt)
open StateRoot (Word)
open SourceStatement (Statement)

abbrev Client := List (Option Statement) → Option Request
abbrev Server := List Attempt → Request → Context
abbrev Read := Ticket → Option Statement

def next (client : Client) (server : Server) (rs : List Attempt) (seen : List (Option Statement)) :=
  ((client seen).map fun req => Attempt.mk (server rs req) req).toList

def ask (b : Base) (book : List Ticket) (used : List Word) (read : Read)
    (client : Client) (server : Server) : Nat → List Attempt
  | 0 => []
  | fuel+1 =>
    let rs := ask b book used read client server fuel
    rs ++ next client server rs (replies b book used rs read)

def play (b : Base) (book : List Ticket) (used : List Word) (read : Read)
    (client : Client) (server : Server) (fuel : Nat) :=
  let rs := ask b book used read client server fuel
  (rs,replies b book used rs read)

variable {b : Base} {book : List Ticket} {used : List Word} {read view : Read}
    {client : Client} {server : Server} {fuel : Nat} {w u : Store}

theorem bounded : (ask b book used read client server fuel).length ≤ fuel := by
  induction fuel with
  | zero => exact Nat.le_refl 0
  | succ fuel ih =>
    rw [ask,List.length_append]
    apply Nat.add_le_add ih
    unfold next
    cases client _ <;> simp

def Agree (b : Base) (book : List Ticket) (used : List Word) (rs : List Attempt) (read view : Read) :=
  ∀ l r tail t, rs = l ++ r :: tail → Approved b book used l r t → read t = view t

theorem observable :
    play b book used read client server fuel = play b book used view client server fuel ↔
      Agree b book used (ask b book used read client server fuel) read view := by
  constructor
  · intro same l r tail t split ok
    simp only [play,Prod.mk.injEq] at same
    have observed := congrArg (fun msgs => msgs[l.length]?) same.2
    rw [position split,position (same.1.symm.trans split),StatementPermit.authorize_iff.mpr ok] at observed
    exact Option.some.inj observed
  intro agree
  have chosen : ask b book used read client server fuel = ask b book used view client server fuel := by
    induction fuel with
    | zero => rfl
    | succ fuel ih =>
      let prior := ask b book used read client server fuel
      have before : Agree b book used prior read view := by
        intro l r tail t split ok
        let more := next client server prior (replies b book used prior read)
        apply agree l r (tail ++ more) t _ ok
        change prior ++ more = _
        rw [split,List.append_assoc,List.cons_append]
      have answer := NativeBranchAccess.privateReads before
      rw [ask,ask]
      dsimp only [prior] at answer
      rw [answer,ih before]
  unfold play
  dsimp only
  rw [NativeBranchAccess.privateReads agree,chosen]

/-- When only route membership varies, precisely the approved attempts
with an available answer can distinguish the two lists. -/
theorem membership :
    play b book used (restrict w read) client server fuel =
      play b book used (restrict u read) client server fuel ↔
    ∀ l r tail t, ask b book used (restrict w read) client server fuel = l ++ r :: tail →
      Approved b book used l r t → (read t).isSome = true →
        (t.target.balance.account ∈ routes w ↔ t.target.balance.account ∈ routes u) := by
  rw [observable]
  constructor
  · intro agree l r tail t split grant hit
    have eq := agree l r tail t split grant
    cases value : read t with
    | none => simp [value] at hit
    | some bill =>
      by_cases a : t.target.balance.account ∈ routes w <;>
        by_cases d : t.target.balance.account ∈ routes u <;> simp_all [restrict]
  intro same l r tail t split grant
  cases value : read t with
  | none => simp [restrict,value]
  | some bill =>
    have eq := same l r tail t split grant (by simp [value])
    simp [restrict,eq]

theorem privateReads (same : ∀ l r tail t,
    ask b book used (restrict w read) client server fuel = l ++ r :: tail →
    Approved b book used l r t → t.target.balance.account ∉ routes w → read t = view t) :
    play b book used (restrict w read) client server fuel =
      play b book used (restrict w view) client server fuel := by
  apply observable.mpr
  intro l r tail t split grant
  unfold restrict
  split
  · rfl
  · rename_i outside
    exact same l r tail t split grant outside

open NativeCompact (Record)
open NativeSeries (Settings)
open NativePortfolio (Plan)
open SignerTimeline (Population)
open MultiSigner (Step)
open NativeBranchAccess (aggregate lookup summary disclosure)
open NativeBranchStream (log)
open NativeWalletSelection (select)
open SourceReplay (requests)
open SiteCandidates (forget)

variable {n k : Nat} {p q : Population} {cfg : Settings n} {alt : Settings k}
    {s : Ledger.State n} {s' : Ledger.State k} {xs : List (Step p n)} {ys : List (Step q k)}
    {plans : List (Plan n)} {other : List (Plan k)} {z z' : Store} {out out' : Record}

def visible (w : Store) (cfg : Settings n) (plans : List (Plan n)) (s : Ledger.State n)
    (xs : List (Step p n)) (t : Ticket) :=
  if t.target.balance.account ∈ routes w then none
  else (select cfg plans t.target).map (summary s xs)

/-- In two verified executions every approved answer either hides the
target or exposes exactly its opening balance and both gross flows. -/
theorem transcript {d window env limits tape code d' window' env' limits' tape' code'}
    (first : NativeBranchProof.Result d window env s xs cfg.layout w z out limits tape code)
    (second : NativeBranchProof.Result d' window' env' s' ys alt.layout u z' out' limits' tape' code')
    (one : NativeScale.Matches cfg.layout s w.numeric.ledger)
    (two : NativeScale.Matches alt.layout s' u.numeric.ledger) :
    let left := restrict w (aggregate cfg plans (forget env) (requests s xs) (log out) w.numeric.ledger)
    let right := restrict u (aggregate alt other (forget env') (requests s' ys) (log out') u.numeric.ledger)
    play b book used left client server fuel = play b book used right client server fuel ↔
      ∀ l r tail t, ask b book used left client server fuel = l ++ r :: tail →
        Approved b book used l r t → visible w cfg plans s xs t = visible u alt other s' ys t := by
  intro left right
  have eq (t : Ticket) :
      left t = right t ↔ visible w cfg plans s xs t = visible u alt other s' ys t := by
    unfold left right restrict visible
    rw [lookup first one,lookup second two]
    split <;> split <;> cases select cfg plans t.target <;> cases select alt other t.target <;>
      simp [disclosure]
  rw [observable]
  exact ⟨fun h l r tail t cut ok => (eq t).mp (h l r tail t cut ok),
    fun h l r tail t cut ok => (eq t).mpr (h l r tail t cut ok)⟩

open NativeBranchAccessExample (totals signed accepted)
open NativeStatementExample (ticket)
open NativePolicyExample (opening)
open NativeFunding (payer)
open NativeEscrowExample (listed)
open StatementPermit (authorize run advance)

def retry : Client
  | [] | [some _] => some signed.request
  | _ => none

def context : Server := fun _ _ => signed.context

/-- A public test signature, two identical requests and an available
statement. With the account listed the client stops on refusal. Without
that restriction the second request fails on the spent nonce. -/
theorem fixture (bill : Statement) :
    let available : Read := fun _ => some bill
    play totals [ticket] [] (restrict opening available) retry context 2 =
      ([signed,signed],[some bill,none]) ∧
    play totals [ticket] [] (restrict (listed opening payer.account) available) retry context 2 =
      ([signed],[none]) := by
  intro available
  have first : authorize (describe totals) [ticket] [] signed = some ticket :=
    StatementPermit.authorize_iff.mpr
      ⟨by simp,rfl,StatementAuthority.accepts_iff.mp accepted⟩
  have denied : authorize (describe totals) [ticket] [signed.request.nonce] signed = none :=
    StatementPermit.blocked List.mem_cons_self
  have step : next retry context [] [] = [signed] := rfl
  have left : restrict opening available ticket = some bill := rfl
  have right : restrict (listed opening payer.account) available ticket = none := rfl
  have again : next retry context [signed] [some bill] = [signed] := rfl
  have stop : next retry context [signed] [none] = [] := rfl
  simp only [play,ask,replies,run,advance,first,denied,Option.isSome_some,ite_true,List.map_nil,
    List.map_cons,List.nil_append,List.cons_append,Option.bind_some,step,left,right,again,stop]
  exact ⟨rfl,True.intro⟩

end SoraSwap.NativeEscrowVisibility

