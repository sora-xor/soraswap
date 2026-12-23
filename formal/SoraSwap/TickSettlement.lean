/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TwammPostconditions
import SoraSwap.FundingTransfers

/-!
Settlement of a deferred TWAMM tick. Compute the exact opening funds for
an ordered transcript using only the two endpoint transfers per slice.
Admission still checks the original four instructions at their execution
states. No later payout can fund an earlier debit. The algebra permits
equal assets or accounts even where a deployed venue requires separation.
-/
namespace SoraSwap.TickSettlement
open Ledger (Asset State Op Admit run)
open FundingLedger (Cell Funded amount change required book)
open FundingAdmission (permits)
open TwammReplay (Host Entry)
open TwammOnline (effects)
variable {n : Nat}

structure Layout (n : Nat) where
  asset : Bool → Asset
  custody : Fin n
  router : Fin n
  vault : Fin n

def layout (h : Host n) : Layout n :=
  ⟨h.market.asset,h.venue.custody,h.venue.router,h.venue.vault⟩

def movements (m : Layout n) : Entry → List (Op n)
  | (.route d q _,some (.amount p)) =>
    Flows.route (m.asset d) (m.asset (!d)) m.custody m.router m.vault q p
  | _ => []

theorem actual (h : Host n) : effects h = movements (layout h) := by
  funext e
  rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨_,_,_⟩), (_ | (⟨_⟩ | ⟨_⟩))⟩ <;> rfl

/-- A funding calculation only. These two operations do not replace the
    four original transfers in the admission policy. -/
def endpoints (m : Layout n) : Entry → List (Op n)
  | (.route d q _,some (.amount p)) =>
    [⟨m.asset d,.transfer m.custody m.vault q⟩,⟨m.asset (!d),.transfer m.vault m.custody p⟩]
  | _ => []

variable {m : Layout n} {s t : State n} {es : List Entry} {auth : Admit n}

/-- The least opening amount and residual credit agree cell by cell, for
    every prefix of complete calls as well as the entire transcript. -/
theorem compressed (m : Layout n) (es : List Entry) (c : Cell n) :
    FundingPlan.total (change c) (es.flatMap (movements m)) =
      FundingPlan.total (change c) (es.flatMap (endpoints m)) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons,List.flatMap_cons,FundingPlan.append,FundingPlan.append,ih]
    congr 1
    rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨_,_,_⟩), (_ | (⟨_⟩ | ⟨_⟩))⟩
    all_goals first | rfl | rw [movements,endpoints,FundingTransfers.route,
      FundingPlan.total,FundingLedger.single]

private theorem transfers (m : Layout n) (es : List Entry) (s : State n) :
    (book s (es.flatMap (movements m))).policy = s.policy ∧
    (book s (es.flatMap (movements m))).supply = s.supply := by
  apply FundingTransfers.transfer_only
  intro o mem
  obtain ⟨e,_,hit⟩ := List.mem_flatMap.mp mem
  rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨_,_,_⟩), (_ | (⟨_⟩ | ⟨_⟩))⟩
  all_goals simp [movements,Flows.route] at hit
  rcases hit with rfl | rfl | rfl | rfl <;> exact ⟨_,_,_,rfl⟩

def snapshot (s : State n) (m : Layout n) (es : List Entry) : State n :=
  {s with balance := (book s (es.flatMap (endpoints m))).balance}

theorem closing (s : State n) (m : Layout n) (es : List Entry) :
    book s (es.flatMap (movements m)) = snapshot s m es := by
  obtain ⟨policy,supply⟩ := transfers m es s
  have balance : (book s (es.flatMap (movements m))).balance =
      (book s (es.flatMap (endpoints m))).balance := by
    funext a i
    simp only [book,compressed]
  simp only [snapshot,← balance,← policy,← supply]

private theorem single {a : Asset} {u v : Fin n} {q : Nat} :
    Funded s [⟨a,.transfer u v q⟩] ↔ q ≤ s.balance a u := by
  simp [← FundingLedger.check_iff,FundingLedger.check,FundingLedger.debits,
    required,FundingLedger.single,amount,change,Ledger.debit]

/-- If a vault receives the asset it pays out, it can use that amount
    immediately. A transfer from itself creates no additional liquidity. -/
def Budget (s : State n) (m : Layout n) (d : Bool) (q p : Nat) :=
  q ≤ s.balance (m.asset d) m.custody ∧
  p ≤ s.balance (m.asset (!d)) m.vault +
    (if m.asset d = m.asset (!d) ∧ m.custody ≠ m.vault then q else 0)

theorem minimum (s : State n) (m : Layout n) (d : Bool) (q low p : Nat) :
    Funded s (movements m (.route d q low,some (.amount p))) ↔ Budget s m d q p := by
  let e : Entry := (.route d q low,some (.amount p))
  have same : Funded s (movements m e) ↔ Funded s (endpoints m e) := by
    simp only [Funded,required]
    exact forall_congr' fun c => by
      simpa using iff_of_eq (congrArg (fun x : FundingPlan.Flow => x.need ≤ amount s c)
        (compressed m [e] c))
  rw [same]
  change Funded s ([⟨m.asset d,.transfer m.custody m.vault q⟩] ++
    [⟨m.asset (!d),.transfer m.vault m.custody p⟩]) ↔ _
  rw [FundingLedger.split,single,single]
  by_cases asset : m.asset d = m.asset (!d)
  · by_cases account : m.custody = m.vault
    · simp [Budget,book,FundingLedger.single,FundingPlan.close,change,Ledger.debit,
        Ledger.credit,asset,account]
      omega
    · simp [Budget,book,FundingLedger.single,FundingPlan.close,change,Ledger.debit,
        Ledger.credit,asset,account,Ne.symm account]
  · simp [Budget,book,FundingLedger.single,FundingPlan.close,change,FundingPlan.empty,
      asset,Ne.symm asset]


/-- Check only the two endpoints of each route, against the credits and
    debits from strictly earlier replies. Quotes and probes carry no funds. -/
def Covered (s : State n) (m : Layout n) (es : List Entry) : Prop :=
  ∀ l d q low p r, es = l ++ (.route d q low,some (.amount p)) :: r →
    Budget (snapshot s m l) m d q p

private theorem snoc {P : List Entry → Prop} (es : List Entry) (nil : P [])
    (more : ∀ l e, P l → P (l ++ [e])) : P es := by
  rw [← List.reverse_reverse es]
  induction es.reverse with
  | nil => exact nil
  | cons e l ih => rw [List.reverse_cons]; exact more _ _ ih

theorem funding : Funded s (es.flatMap (movements m)) ↔ Covered s m es := by
  constructor
  · rintro enough l d q low p r rfl
    rw [List.flatMap_append,FundingLedger.split] at enough
    have here := enough.2
    rw [List.flatMap_cons,FundingLedger.split,closing] at here
    exact (minimum _ _ d q low p).mp here.1
  · induction es using snoc with
    | nil => exact fun _ _ => Nat.zero_le _
    | more l e ih =>
      intro ok
      have prior : Covered s m l := by
        intro u d q low p r eq
        exact ok u d q low p (r ++ [e]) (by simp [eq])
      rw [List.flatMap_append,FundingLedger.split,closing]
      refine ⟨ih prior,?_⟩
      simp only [List.flatMap_singleton]
      rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨d,q,low⟩), (_ | (⟨_⟩ | ⟨p⟩))⟩
      all_goals first | exact fun _ => Nat.zero_le _ | exact (minimum _ _ d q low p).mpr (ok l d q low p [] rfl)

/-- Exact criterion for all original operations including state-dependent
    admission of each intermediate payment. No opening router float is
    required unless the router is itself an endpoint. -/
theorem settlement :
    run auth s (es.flatMap (movements m)) = some t ↔
      Covered s m es ∧ permits auth s (es.flatMap (movements m)) = true ∧
      t = snapshot s m es := by
  rw [FundingAdmission.run_iff,funding,closing]

private theorem join_run {left right : List (Op n)} :
    run auth s (left ++ right) = (run auth s left).bind (fun v => run auth v right) := by
  induction left generalizing s with
  | nil => rfl
  | cons o l ih =>
    cases first : Ledger.step auth s o <;> simp [run,first,ih]

/-- Identify the first rejected instruction within a single four-leg
    slice. The instruction at this position was actually attempted. -/
structure Refusal (auth : Admit n) (s : State n) (ops : List (Op n)) (index : Nat)
    (o : Op n) (v : State n) : Prop where
  payment : ops[index]? = some o
  before : run auth s (ops.take index) = some v
  cause : auth v o = false ∨ Ledger.allowed v o.asset o.action = false

private theorem refusal {ops : List (Op n)} (bad : run auth s ops = none) :
    ∃ index o v, Refusal auth s ops index o v := by
  induction ops generalizing s with
  | nil => contradiction
  | cons o ops ih =>
    cases first : Ledger.step auth s o with
    | none =>
      refine ⟨0,o,s,rfl,rfl,?_⟩
      apply Bool.and_eq_false_iff.mp
      simpa [Ledger.step] using first
    | some u =>
      simp only [run,first,Option.bind_some] at bad
      obtain ⟨i,a,v,f⟩ := ih bad
      exact ⟨i+1,a,v,by simpa using f.payment,
        by simp [List.take_succ_cons,run,first,f.before],f.cause⟩


theorem Refusal.rejected {ops : List (Op n)} {i : Nat} {o : Op n} {v : State n}
    (f : Refusal auth s ops i o v) : run auth s ops = none := by
  obtain ⟨lt,atOp⟩ := List.getElem?_eq_some_iff.mp f.payment
  have denied : Ledger.step auth v o = none := by
    rw [Ledger.step,Bool.and_eq_false_iff.mpr f.cause]
    rfl
  rw [← List.take_append_drop i ops,List.drop_eq_getElem_cons lt,atOp,
    join_run,f.before,Option.bind_some,run,denied]
  rfl

private theorem firstSlice (bad : run auth s (es.flatMap (movements m)) = none) :
    ∃ l e r, es = l ++ e :: r ∧
      run auth s (l.flatMap (movements m)) = some (snapshot s m l) ∧
      run auth (snapshot s m l) (movements m e) = none := by
  induction es using snoc with
  | nil => contradiction
  | more l e ih =>
    rw [List.flatMap_append,join_run,List.flatMap_singleton] at bad
    cases first : run auth s (l.flatMap (movements m)) with
    | none =>
      obtain ⟨u,a,r,eq,ok,failed⟩ := ih first
      exact ⟨u,a,r ++ [e],by simp [eq],ok,failed⟩
    | some u =>
      have same := (settlement.mp first).2.2
      subst u
      exact ⟨l,e,[],rfl,first,by simpa only [first,Option.bind_some] using bad⟩

/-- A rejected route is identified by its transcript position even when
    several slices have identical prices, directions and amounts. The
    zero-based leg is custody to router, router to vault, vault to router
    or router to custody in that order. -/
def Rejected (auth : Admit n) (s : State n) (m : Layout n) (es : List Entry) : Prop :=
  ∃ l d q low p r, es = l ++ (.route d q low,some (.amount p)) :: r ∧
    run auth s (l.flatMap (movements m)) = some (snapshot s m l) ∧
    let ops := Flows.route (m.asset d) (m.asset (!d)) m.custody m.router m.vault q p
    (¬ Budget (snapshot s m l) m d q p ∨ permits auth (snapshot s m l) ops = false) ∧
    ∃ leg : Fin 4, ∃ o v, Refusal auth (snapshot s m l) ops leg.val o v

theorem rejection : run auth s (es.flatMap (movements m)) = none ↔ Rejected auth s m es := by
  constructor
  · intro bad
    obtain ⟨l,e,r,cut,prior,failed⟩ := firstSlice bad
    rcases e with ⟨(_ | ⟨_,_,_⟩ | ⟨d,q,low⟩), (_ | (⟨_⟩ | ⟨p⟩))⟩
    all_goals try contradiction
    obtain ⟨i,o,v,f⟩ := refusal failed
    have bound : i < 4 := (List.getElem?_eq_some_iff.mp f.payment).choose
    refine ⟨l,d,q,low,p,r,cut,prior,?_,⟨⟨i,bound⟩,o,v,f⟩⟩
    rcases FundingAdmission.failed.mp failed with funds | denied
    · left
      rw [← minimum _ _ _ _ low _,← FundingLedger.check_iff,funds]
      decide
    · exact .inr denied
  · rintro ⟨l,d,q,low,p,r,rfl,prior,_,leg,o,v,f⟩
    rw [List.flatMap_append,List.flatMap_cons,join_run,prior,Option.bind_some,
      join_run,movements,f.rejected]
    rfl


theorem Refusal.extend {l ops r : List (Op n)} {i : Nat} {o : Op n} {v : State n}
    (f : Refusal auth t ops i o v) (paid : run auth s l = some t) :
    Refusal auth s (l ++ (ops ++ r)) (l.length + i) o v := by
  have bound := (List.getElem?_eq_some_iff.mp f.payment).choose
  refine ⟨?_,?_,f.cause⟩
  · rw [List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left,
      List.getElem?_append_left bound,f.payment]
  · rw [List.take_length_add_append,List.take_append_of_le_length (Nat.le_of_lt bound),
      join_run,paid,Option.bind_some,f.before]

/-- Locate the failed transfer in the original queue. A quote or a venue
    probe preceding the failed route never shifts its payment index. -/
theorem firstPayment {h : Host n} {ops : List (Op n)}
    (word : ops = es.flatMap (effects h)) (bad : run auth s ops = none) :
    Ledger.commit auth s ops = s ∧
    ∃ l d q low p r, es = l ++ (.route d q low,some (.amount p)) :: r ∧
      ∃ leg : Fin 4, ∃ o v,
        (TwammReplay.transfers h d q p)[leg.val]? = some o ∧
        Refusal auth s ops (4 * (l.filter TwammOnline.routed).length + leg.val) o v := by
  refine ⟨by simp [Ledger.commit,bad],?_⟩
  subst ops
  rw [actual] at bad
  obtain ⟨l,d,q,low,p,r,cut,prior,_,leg,o,v,f⟩ := rejection.mp bad
  refine ⟨l,d,q,low,p,r,cut,leg,o,v,f.payment,?_⟩
  rw [← TwammPostconditions.length h,cut,actual,List.flatMap_append,List.flatMap_cons,movements]
  exact f.extend prior

/-- The operations in an accepted invocation have the same minimum opening
    balance at every cell as the endpoint calculation. The admission check
    refers to the full ordered list, including both router relays. -/
structure Receipt (auth : Admit n) (s t : State n) (ops : List (Op n))
    (m : Layout n) (es : List Entry) : Prop where
  word : ops = es.flatMap (movements m)
  threshold : ∀ c, required ops c = required (es.flatMap (endpoints m)) c
  opening : ∀ other, Funded other ops ↔ Covered other m es
  covered : Covered s m es
  admitted : permits auth s ops = true
  balances : t = snapshot s m es
  supply : t.supply = s.supply
  policy : t.policy = s.policy

theorem receipt {ops : List (Op n)} (word : ops = es.flatMap (movements m))
    (paid : run auth s ops = some t) : Receipt auth s t ops m es := by
  subst ops
  obtain ⟨enough,grants,rfl⟩ := settlement.mp paid
  exact ⟨rfl,fun c => congrArg FundingPlan.Flow.need (compressed m es c),
    fun _ => funding,enough,grants,rfl,rfl,rfl⟩

/-- Once every child has answered, either the entire overlay publishes
    with the endpoint balances, or a specific refused leg explains why the
    pool, orders, counters and ledger all retain their pre-tick values. -/
theorem planned {h : Host n} {allow : TwammOnline.Gate n}
    {b : TwammTick.Projection.Book} {now : Nat} {side : Nat → Bool}
    {a : SwapHistory.State n} {p : TwammOnline.Plan n}
    (ready : TwammOnline.prepare h allow b now side a = .ready p) (previous : Nat) :
    let result := TwammOnline.run h allow b now previous side a
    let endState := snapshot a.ledger (layout h) p.entries
    (result = ⟨.committed,p.entries,TwammOnline.after h b now previous p endState⟩ ∧
      Receipt h.market.auth a.ledger endState p.ops (layout h) p.entries) ∨
    (result = ⟨.settlementFailure,p.entries,TwammOnline.before a b previous⟩ ∧
      Rejected h.market.auth a.ledger (layout h) p.entries) := by
  have word := (TwammOnline.queue ready).trans (congrArg p.entries.flatMap (actual h))
  simp only [TwammOnline.run,ready]
  cases paid : run h.market.auth a.ledger p.ops with
  | none =>
    exact .inr ⟨rfl,rejection.mp (word ▸ paid)⟩
  | some t =>
    have report := receipt word paid
    have eq := report.balances
    subst t
    exact .inl ⟨rfl,report⟩

open TwammIndexed (Manager)
open TwammPosted (Applied Checked)
open TwammPostconditions (Ordered root)
open MultiSigner (Step ledger)

variable {d : PostedHistory.Policy n} {c : Manager n} {pop : SignerTimeline.Population}
  {xs : List (Step pop n)} {start final : TwammIndexed.State c}

/-- Match the actual signer-history occurrence. Both the original host
    admission function and the market policy approve the same four-leg
    word. The authority belongs to the signed ticket and can differ from
    the custody account debited for each slice. -/
theorem each (ok : Checked d c start xs final) :
    ∀ l x r t, xs = l ++ .invoke x :: r → x.inv.entry.name = root →
    run x.inv.auth (ledger start.ledger l) x.inv.ops = some t → x.inv.ops ≠ [] →
    ∃ u v approval actor p,
      u.ledger = ledger start.ledger l ∧ v.ledger = t ∧
      Applied d c u x v approval .tick actor .tick ∧
      approval.ticket.signature ∈ AssetSignatures.all ∧
      Ordered u v (c.now approval.ticket) x.inv.ops p ∧
      Receipt x.inv.auth (ledger start.ledger l) t x.inv.ops (layout c.host) p.entries ∧
      permits c.market.auth (ledger start.ledger l) x.inv.ops = true := by
  intro l x r t cut name paid active
  obtain ⟨u,v,a,actor,p,_,_,_,before,after,app,ordered,_⟩ :=
    TwammPostconditions.each ok l x r t cut name paid active
  have word := ordered.post.2.2.1.trans (congrArg p.entries.flatMap (actual c.host))
  have market := (receipt word app.effect.ledger).admitted
  rw [before] at market
  refine ⟨u,v,a,actor,p,before,after,app,?_,ordered,receipt word paid,market⟩
  have sig : a.ticket.signature ∈ AssetSignatures.all.filter
      (fun s => s.root.startsWith "dlmm_hooks.") := by
    rw [TwammPosted.coverage,app.signature]
    exact List.mem_map.mpr ⟨.tick,by decide,rfl⟩
  exact (List.mem_filter.mp sig).1

end SoraSwap.TickSettlement
