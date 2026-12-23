/- SPDX-License-Identifier: Apache-2.0 -/
import NativeDirectory

/-!
Finite signer settings for a completed private history. The decoder is
fixed to the reviewed body codec. Hash and resolver functions are replaced
by their values on the retained inputs, even for histories that fail.
The tables are local evidence and have no authenticity on their own.
-/
namespace SoraSwap.NativeFinite
open NativeInput (Notice)
open NativeDisclosure (Receipt Verification restrict)
open NativeFocus (minimize)
open NativeDirectory (tag pays pays_iff)
open NativeReadSet (select Exact exact_select)
open NativeContinuity (Window audit)
open AssetPermit (Approval permits)
open AssetIntent (Ticket)
open AssetSignatures (all)
open AssetInstruction (Resolution)
open AssetPath (Rule Site)
open CanonicalRequest (Bytes signed)
open MultiSigner (Directory)
open NativeScale (Layout)
open Iroha (AccountId)
open NativeOwnerRules (Encoding)
open EffectAudit (message permitted Permits)
open SignerAudit (Reads)
open SigningBoundary (Seed)

variable {n : Nat} {ns : List (Notice n)} {book : List (Approval n)}
  {cfg cfg' : Verification} {users users' : Directory} {x : Receipt n}
  {table : List Rule} {fs : List AssetBinding.Function} {host : Bool}
  {network : Bytes} {ρ : Resolution n} {word : Ticket → List Site}
  {window : Window n} {chain : UInt16} {enc : Encoding} {protect : AccountId → Bool}
  {m : Layout n}

def body : Notice n → Option (Nat × Bytes)
  | .release k req _ => some (k,req.body)
  | .invoke _ (some (k,req)) _ => some (k,req.val.body)
  | _ => none

def address : Notice n → Option (Nat × String)
  | .invoke _ (some (k,req)) _ =>
    (BodyCodec.decode req.val.body "contract_address").map (k,·)
  | _ => none

def targets (ns : List (Notice n)) (book : List (Approval n)) :=
  ns.filterMap address ++ book.map (fun a => (a.ticket.key,a.ticket.address))

def paying (ns : List (Notice n)) := (ns.filterMap tag).filter (pays ns)

structure Settings where
  accounts : List (Nat × String)
  hashes : List ((Nat × Bytes) × Bytes)
  contracts : List ((Nat × String) × Option String)
  verification : List (Nat × Seed)

def take (ns : List (Notice n)) (book : List (Approval n)) (cfg : Verification)
    (users : Directory) : Settings :=
  ⟨select (ns.filterMap tag) (fun k => (users k).account),
   select (ns.filterMap body) (fun p => cfg.sha p.1 p.2),
   select (targets ns book) (fun p => (users p.1).resolve p.2),
   select (paying ns) cfg.verification⟩

theorem exact (ns : List (Notice n)) (book : List (Approval n)) (cfg : Verification)
    (users : Directory) :
    let g := take ns book cfg users
    Exact (ns.filterMap tag) (fun k => (users k).account) g.accounts ∧
    Exact (ns.filterMap body) (fun p => cfg.sha p.1 p.2) g.hashes ∧
    Exact (targets ns book) (fun p => (users p.1).resolve p.2) g.contracts ∧
    Exact (paying ns) cfg.verification g.verification :=
  ⟨exact_select _ _,exact_select _ _,exact_select _ _,exact_select _ _⟩

/-- Defaults can be chosen independently of the signer data. Even a
    missing contract lookup on an observed address is retained as none. -/
structure Defaults where
  account : String
  digest : Bytes
  contract : Option String
  key : Seed

def get {α β : Type} [DecidableEq α] (rows : List (α × β)) (k : α) (pad : β) :=
  (rows.lookup k).getD pad

def restore (pad : Defaults) (g : Settings) : Verification :=
  ⟨fun k => get g.verification k pad.key,
   fun k b => get g.hashes (k,b) pad.digest, fun _ => BodyCodec.decode⟩

def directory (pad : Defaults) (g : Settings) : Directory :=
  fun k => ⟨get g.accounts k pad.account,
    fun a => get g.contracts (k,a) pad.contract⟩

structure Agree (ns : List (Notice n)) (cfg cfg' : Verification) (users users' : Directory) : Prop where
  codec : cfg.fields = cfg'.fields
  observed : ∀ y ∈ ns.map Notice.timing, Reads cfg.sha cfg'.sha cfg.fields users users' y
  publicKey : ∀ k, pays ns k = true → cfg.verification k = cfg'.verification k

private theorem value {α β : Type} [DecidableEq α] {ks : List α} {k : α}
    (f : α → β) (pad : β) (mem : k ∈ ks) :
    ((select ks f).lookup k).getD pad = f k := by
  rw [NativeReadSet.lookup,ite_eq_left mem]
  rfl

theorem restored (ns : List (Notice n)) (book : List (Approval n)) (users : Directory)
    (pad : Defaults) (codec : cfg.fields = fun _ => BodyCodec.decode) :
    let g := take ns book cfg users
    Agree ns cfg (restore pad g) users (directory pad g) := by
  refine ⟨codec,?_,?_⟩
  · intro y mem
    obtain ⟨notice,hit,rfl⟩ := List.mem_map.mp mem
    cases notice with
    | exposure => trivial
    | release k r flag =>
      exact (value (ks := ns.filterMap body) (k := (k,r.body)) (fun p => cfg.sha p.1 p.2)
        pad.digest (List.mem_filterMap.mpr ⟨_,hit,rfl⟩)).symm
    | invoke e t ops =>
      intro k req tagged
      change t = some (k,req) at tagged
      subst t
      refine ⟨?_,?_,?_⟩
      · exact (value (ks := ns.filterMap body) (k := (k,req.val.body)) (fun p => cfg.sha p.1 p.2)
          pad.digest (List.mem_filterMap.mpr ⟨_,hit,rfl⟩)).symm
      · exact (value (ks := ns.filterMap tag) (k := k) (fun j => (users j).account)
          pad.account (List.mem_filterMap.mpr ⟨_,hit,rfl⟩)).symm
      · intro addr seen
        rw [codec] at seen
        exact (value (ks := targets ns book) (k := (k,addr)) (fun p => (users p.1).resolve p.2)
          pad.contract (List.mem_append_left _ (List.mem_filterMap.mpr
            ⟨_,hit,by simp [address,seen]⟩))).symm
  · intro k yes
    obtain ⟨c,hit,req,tagged⟩ := pays_iff.mp yes
    have mem := NativeDirectory.used_iff.mpr (NativeFocus.payment_key (NativeFocus.sufficient ns) hit tagged)
    rw [NativeDirectory.indices,List.mem_eraseDups] at mem
    exact (value cfg.verification pad.key (List.mem_filter.mpr ⟨mem,yes⟩)).symm

theorem reviewed (ns : List (Notice n)) (book : List (Approval n)) (cfg : Verification)
    (users : Directory) (pad : Defaults)
    (used : ∀ a ∈ book, a.ticket.key ∈ ns.filterMap tag) :
    AssetScope.Agree book users (directory pad (take ns book cfg users)) := by
  intro a h
  refine ⟨(value (fun k => (users k).account) pad.account (used a h)).symm,?_⟩
  exact (value (ks := targets ns book) (k := (a.ticket.key,a.ticket.address))
    (fun p => (users p.1).resolve p.2) pad.contract
    (List.mem_append_right _ (List.mem_map.mpr ⟨_,h,rfl⟩))).symm

theorem Agree.payment (same : Agree ns cfg cfg' users users')
    {c : MultiSigner.Call n} {k : Nat} {req : CanonicalRequest.Accepted}
    (mem : c ∈ ns.filterMap Notice.payment) (paired : c.tag = some (k,req)) :
    cfg.sha k req.val.body = cfg'.sha k req.val.body := by
  obtain ⟨y,h,paid⟩ := List.mem_filterMap.mp mem
  have read := same.observed _ (List.mem_map_of_mem h)
  cases y with
  | invoke e t ops =>
    rw [Notice.payment] at paid
    split at paid
    · contradiction
    · cases paid
      exact (read k req paired).1
  | _ => contradiction

theorem Agree.consistent (same : Agree ns cfg cfg' users users')
    {k : Nat} {req : CanonicalRequest.Request}
    (hash : cfg.sha k req.body = cfg'.sha k req.body) :
    (ns.map Notice.timing).all (SpendAudit.consistent cfg.sha k req) =
    (ns.map Notice.timing).all (SpendAudit.consistent cfg'.sha k req) := by
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  refine forall_congr' fun y => forall_congr' fun mem => ?_
  cases y with
  | release j q browser =>
    by_cases key : j = k
    · subst j
      have other := same.observed _ mem
      simp only [Reads] at other
      simp only [SpendAudit.consistent,signed,hash,other]
    · simp [SpendAudit.consistent,key]
  | _ => rfl

theorem replay_eq (same : Agree ns cfg cfg' users users') (allow : Permits n) :
    NativeInput.replay cfg.sha cfg.fields users ns (restrict cfg chain enc protect m allow) =
    NativeInput.replay cfg'.sha cfg'.fields users' ns (restrict cfg' chain enc protect m allow) := by
  have each (c) (mem : c ∈ ns.filterMap Notice.payment) :
      message cfg.sha c = message cfg'.sha c ∧
      permitted cfg.sha (ns.map Notice.timing) (restrict cfg chain enc protect m allow) c =
      permitted cfg'.sha (ns.map Notice.timing) (restrict cfg' chain enc protect m allow) c := by
    unfold message permitted
    cases paired : c.tag with
    | none => exact ⟨rfl,rfl⟩
    | some pair =>
      obtain ⟨k,req⟩ := pair
      have hash := same.payment mem paired
      have key := same.publicKey k (pays_iff.mpr ⟨c,mem,req,paired⟩)
      simp only [Option.map_some,signed,hash,same.consistent hash,restrict,key,same.codec,true_and]
      rfl
  have order : (ns.filterMap Notice.payment).map (message cfg.sha) =
      (ns.filterMap Notice.payment).map (message cfg'.sha) :=
    List.map_congr_left fun c mem => (each c mem).1
  simp only [NativeInput.replay,SignerAudit.replay_reads same.observed,order,← same.codec]
  apply congrArg (Bool.and _)
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun c => forall_congr' fun mem => by rw [(each c mem).2]

theorem scope (same : Agree (minimize x).notices cfg cfg' users users')
    (kept : AssetScope.Agree (NativeIntentFocus.select x.notices book) users users') :
    audit table fs host cfg network users ρ word window book chain enc protect m x =
    audit table fs host cfg' network users' ρ word window book chain enc protect m x := by
  have checks : NativeContinuity.check ⟨network,users,ρ,NativeIntentFocus.select x.notices book⟩ window x.notices =
      NativeContinuity.check ⟨network,users',ρ,NativeIntentFocus.select x.notices book⟩ window x.notices := by
    exact NativeContinuity.scope kept network ρ window x.notices
  obtain ⟨align,swaps,basket⟩ := AssetScope.reviews kept network ρ all table fs word window.venue window.basket
  have compact : NativeCompact.produce table host cfg users
      (permits network users all ρ (NativeIntentFocus.select x.notices book)) chain enc protect m (minimize x) =
      NativeCompact.produce table host cfg' users'
      (permits network users' all ρ (NativeIntentFocus.select x.notices book)) chain enc protect m (minimize x) := by
    simp only [NativeCompact.produce,NativeCompact.screen,AssetScope.permits kept,replay_eq same]
    rfl
  simp only [audit,checks,NativeReview.audit,NativeSwapIntent.audit,align,swaps,basket,compact]

structure Packet (n : Nat) where
  receipt : Receipt n
  approvals : List (Approval n)
  settings : Settings

def reduce (cfg : Verification) (users : Directory) (book : List (Approval n)) (x : Receipt n) : Packet n :=
  let kept := NativeIntentFocus.select x.notices book
  let y := minimize x
  ⟨y,kept,take y.notices kept cfg users⟩

def replay (table : List Rule) (fs : List AssetBinding.Function) (host : Bool)
    (network : Bytes) (ρ : Resolution n) (word : Ticket → List Site) (window : Window n)
    (chain : UInt16) (enc : Encoding) (protect : AccountId → Bool) (m : Layout n)
    (pad : Defaults) (packet : Packet n) :=
  audit table fs host (restore pad packet.settings) network (directory pad packet.settings)
    ρ word window packet.approvals chain enc protect m packet.receipt

theorem sufficient (cfg : Verification) (users : Directory) (book : List (Approval n))
    (x : Receipt n) (pad : Defaults) :
    let kept := NativeIntentFocus.select x.notices book
    AssetScope.Agree kept users (directory pad (reduce cfg users book x).settings) := by
  apply reviewed
  intro a h
  obtain ⟨_,c,hit,req,paired,_⟩ := NativeIntentFocus.membership.mp h
  rw [NativeDirectory.tags]
  have mem := NativeDirectory.used_iff.mpr (NativeFocus.payment_key (NativeFocus.sufficient x.notices) hit paired)
  rwa [NativeDirectory.indices,List.mem_eraseDups] at mem

def Checked (table : List Rule) (fs : List AssetBinding.Function) : Prop :=
  ∀ {n : Nat} (host : Bool) (cfg : Verification) (network : Bytes) (users : Directory)
    (ρ : Resolution n) (word : Ticket → List Site) (window : Window n)
    (book : List (Approval n)) (chain : UInt16) (enc : Encoding)
    (protect : AccountId → Bool) (m : Layout n) (x : Receipt n) (pad : Defaults),
    (∀ k, cfg.fields k = BodyCodec.decode) →
    replay table fs host network ρ word window chain enc protect m pad (reduce cfg users book x) =
      audit table fs host cfg network users ρ word window book chain enc protect m x

theorem verified (table : List Rule) (fs : List AssetBinding.Function) : Checked table fs := by
  intro n host cfg network users ρ word window book chain enc protect m x pad codec
  have fits := restored (minimize x).notices (NativeIntentFocus.select x.notices book) users pad (funext codec)
  have kept := sufficient cfg users book x pad
  rw [scope fits kept]
  exact NativeContinuity.independent (NativeDirectory.idempotent x) (NativeDirectory.filtered x book)

/-- Both the private signer packet and the start of the interval can discard
    irrelevant history. The decision is identical even for rejected inputs. -/
theorem farm_replay (c : FarmPosted.Manager n) (start : FarmCalls.Snapshot n)
    (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : Defaults) (codec : ∀ k, cfg.fields k = BodyCodec.decode) :
    replay table fs host network ρ word (.farm c (FarmPosted.clean start) venue hub)
        chain enc protect m pad (reduce cfg users book x) =
      audit table fs host cfg network users ρ word (.farm c start venue hub)
        book chain enc protect m x := by
  rw [verified table fs host cfg network users ρ word _ book chain enc protect m x pad codec,
      NativeContinuity.clean_farm]

theorem independent {y : Receipt n} {other : List (Approval n)}
    (first : ∀ k, cfg.fields k = BodyCodec.decode)
    (second : ∀ k, cfg'.fields k = BodyCodec.decode)
    (equal : reduce cfg users book x = reduce cfg' users' other y) (pad : Defaults) :
    audit table fs host cfg network users ρ word window book chain enc protect m x =
      audit table fs host cfg' network users' ρ word window other chain enc protect m y := by
  rw [← verified table fs host cfg network users ρ word window book chain enc protect m x pad first,
      ← verified table fs host cfg' network users' ρ word window other chain enc protect m y pad second,
      equal]

theorem public_keys (ns : List (Notice n)) (book : List (Approval n)) (cfg : Verification)
    (users : Directory) (k : Nat) (pk : Seed) :
    (k,pk) ∈ (take ns book cfg users).verification ↔
      pays ns k = true ∧ pk = cfg.verification k := by
  rw [(exact ns book cfg users).2.2.2.2,paying,List.mem_filter]
  refine ⟨fun h => ⟨h.1.2,h.2⟩,?_⟩
  rintro ⟨yes,rfl⟩
  obtain ⟨c,hit,req,paired⟩ := pays_iff.mp yes
  have mem := NativeDirectory.used_iff.mpr (NativeFocus.payment_key (NativeFocus.sufficient ns) hit paired)
  rw [NativeDirectory.indices,List.mem_eraseDups] at mem
  exact ⟨⟨mem,yes⟩,rfl⟩

open PostedHistory (scan batch lookup Batch Policy)
open NativeContinuity (check payments gate)

/-- Supply defaults for unrelated quotes and drop old farm payments.
    The hub also allows independent outside payments, so keep both of
    its price sources. Swap and liquidity intervals omit the hub book. -/
def limited (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n) :
    Window n → Window n
  | .hub h u v => .hub h u v
  | .swaps pool start _ => .swaps pool start hub
  | .cover c start _ _ => .cover c start venue hub
  | .vault c start _ _ => .vault c start venue hub
  | .farm c start _ _ => .farm c (FarmPosted.clean start) venue hub
  | .escrow c start _ _ => .escrow c start venue hub
  | .referral c start _ _ => .referral c start venue hub
  | .services c start _ _ => .services c start venue hub
  | .margin c start _ _ => .margin c start venue hub
  | .redemption c start _ _ => .redemption c start venue hub
  | .liquidity c start _ => .liquidity c start hub
  | .auction c start _ _ => .auction c start venue hub
  | .bridge c start _ _ => .bridge c start venue hub
  | .twamm c start _ _ => .twamm c start venue hub
  | .options c start _ _ => .options c start venue hub
  | .perps c start _ _ => .perps c start venue hub
  | .sales c start _ _ => .sales c start venue hub
  | .seeds c start _ _ => .seeds c start venue hub

private theorem scan_member {α : Type} {f : α → Batch n → Option α}
    {start z : α} {bs : List (Batch n)} {b : Batch n}
    (ok : scan f start bs = some z) (mem : b ∈ bs) : ∃ u v, f u b = some v := by
  induction bs generalizing start with
  | nil => contradiction
  | cons head tail ih =>
    obtain ⟨v,ran,rest⟩ := Option.bind_eq_some_iff.mp ok
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨start,v,ran⟩
    · exact ih rest later

/-- A selected approval belongs to the successful lookup, even on an
    arbitrary receipt. Ambiguity is refused before consulting quotes. -/
private theorem selected_root {a a' : Approval n} {c : MultiSigner.Call n} {d : Policy n}
    (hit : a ∈ d.approvals) (used : AssetPermit.Uses a c)
    (ok : lookup d (batch c) = some a') :
    a.ticket.signature.root = (batch c).name := by
  obtain ⟨req,pair,same⟩ := used
  obtain ⟨k,r,tagged,name,issued⟩ := PostedHistory.lookup_iff.mp ok
  simp only [batch,pair,Option.map_some,Option.some.injEq,Prod.mk.injEq] at tagged
  have eq := issued.unique hit tagged.1 (same.trans tagged.2)
  exact eq ▸ name

def Quotes (u v : Window n) (t : Ticket) : Prop :=
  (SwapIntent.route t.signature.root = none ∨ u.venue t = v.venue t) ∧
  (N3xIntent.route t.signature.root = none ∨ u.basket t = v.basket t)

variable {venue : Ticket → SwapIntent.Venue n} {hub : Ticket → N3xIntent.Snapshot n}

set_option maxHeartbeats 2000000 in
theorem prices (ok : check ⟨network,users,ρ,NativeIntentFocus.select ns book⟩ window ns = true)
    {a : Approval n} (hit : a ∈ NativeIntentFocus.select ns book) :
    Quotes window (limited venue hub window) a.ticket := by
  obtain ⟨_,c,mem,used⟩ := NativeIntentFocus.membership.mp hit
  have paid : batch c ∈ payments ns := List.mem_map.mpr ⟨c,mem,rfl⟩
  cases window with
  | hub => exact ⟨.inr rfl,.inr rfl⟩
  | liquidity =>
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp (Bool.and_eq_true_iff.mp ok).2
    obtain ⟨u,v,step⟩ := scan_member run paid
    obtain ⟨a',look,absent⟩ := LiquidityPosted.recognized step
    exact ⟨.inr rfl,.inl (by rw [selected_root hit used look,absent])⟩
  | _ =>
    have tested := (Bool.and_eq_true_iff.mp ok).2
    try replace tested := (Bool.and_eq_true_iff.mp tested).1
    obtain ⟨z,run⟩ := Option.isSome_iff_exists.mp tested
    obtain ⟨u,v,step⟩ := scan_member run paid
    obtain ⟨a',look,rest⟩ := Option.bind_eq_some_iff.mp step
    obtain ⟨r,found,_⟩ := Option.bind_eq_some_iff.mp rest
    have name := selected_root hit used look
    have yes := List.find?_some found
    have route := of_decide_eq_true yes
    unfold Quotes
    rw [name,← route]
    constructor
    · first | exact .inr rfl | left; cases r <;> decide +kernel
    · left; cases r <;> decide +kernel

deriving instance DecidableEq for Ticket

/-- Store one site list per distinct ticket in the filtered approval book. -/
def paths (kept : List (Approval n)) (word : Ticket → List Site) :=
  select (kept.map Approval.ticket) word

theorem paths_exact (kept : List (Approval n)) (word : Ticket → List Site) :
    Exact (kept.map Approval.ticket) word (paths kept word) :=
  exact_select _ _

def path (rows : List (Ticket × List Site)) (t : Ticket) := (rows.lookup t).getD []

theorem reduced {word' : Ticket → List Site}
    (same : ∀ a ∈ NativeIntentFocus.select x.notices book, word' a.ticket = word a.ticket) :
    audit table fs host cfg network users ρ word' (limited venue hub window) book chain enc protect m x =
      audit table fs host cfg network users ρ word window book chain enc protect m x := by
  let kept := NativeIntentFocus.select x.notices book
  let d : Policy n := ⟨network,users,ρ,kept⟩
  have flags : gate (limited venue hub window) = gate window := by
    funext y
    cases y <;> cases window <;> rfl
  have decision : check d (limited venue hub window) x.notices = check d window x.notices := by
    simp only [check,flags]
    cases window <;> rfl
  dsimp only [d,kept] at decision
  simp only [audit,decision]
  by_cases ok : check d window x.notices = true
  · have align : kept.all (AssetAlignment.review network users all ρ table fs word') =
        kept.all (AssetAlignment.review network users all ρ table fs word) := by
      rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
      refine forall_congr' fun a => forall_congr' fun mem => ?_
      simp only [AssetAlignment.review,same a mem]
    have basket : kept.all (N3xIntent.review network users all ρ (limited venue hub window).basket) =
        kept.all (N3xIntent.review network users all ρ window.basket) := by
      rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
      refine forall_congr' fun a => forall_congr' fun mem => ?_
      rcases (prices (venue := venue) (hub := hub) ok mem).2 with absent | eq
      · simp [N3xIntent.review,absent]
      · simp only [N3xIntent.review,eq]
    have swaps : kept.all (SwapIntent.review network users all ρ (limited venue hub window).venue) =
        kept.all (SwapIntent.review network users all ρ window.venue) := by
      rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
      refine forall_congr' fun a => forall_congr' fun mem => ?_
      rcases (prices (venue := venue) (hub := hub) ok mem).1 with absent | eq
      · simp [SwapIntent.review,absent]
      · simp only [SwapIntent.review,eq]
    unfold kept at align basket swaps
    simp only [NativeReview.audit,NativeSwapIntent.audit,align,basket,swaps]
  · dsimp only [d,kept] at ok
    simp only [ite_eq_right ok]

/-- Replace path callbacks by finite rows, and use arbitrary defaults for
    unrelated quote sources. The result includes refusals. -/
theorem local_replay (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (pad : Defaults) (codec : ∀ k, cfg.fields k = BodyCodec.decode) :
    let packet := reduce cfg users book x
    replay table fs host network ρ (path (paths packet.approvals word)) (limited venue hub window)
        chain enc protect m pad packet =
      audit table fs host cfg network users ρ word window book chain enc protect m x := by
  dsimp only
  rw [verified table fs host cfg network users ρ _ _ book chain enc protect m x pad codec]
  apply reduced
  intro a mem
  have hit : a.ticket ∈ (reduce cfg users book x).approvals.map Approval.ticket :=
    List.mem_map.mpr ⟨a,mem,rfl⟩
  simp only [path,paths,NativeReadSet.lookup,ite_eq_left hit,Option.getD_some]

/-- Exact dependencies of the four finite tables, including failed lookups.
    The body codec is a separate assumption of the replay theorem. -/
def SameReads (ns : List (Notice n)) (book : List (Approval n))
    (cfg cfg' : Verification) (users users' : Directory) : Prop :=
  (∀ k ∈ ns.filterMap tag, (users k).account = (users' k).account) ∧
  (∀ p ∈ ns.filterMap body, cfg.sha p.1 p.2 = cfg'.sha p.1 p.2) ∧
  (∀ p ∈ targets ns book, (users p.1).resolve p.2 = (users' p.1).resolve p.2) ∧
  (∀ k ∈ paying ns, cfg.verification k = cfg'.verification k)

theorem settings_iff :
    take ns book cfg users = take ns book cfg' users' ↔ SameReads ns book cfg cfg' users users' := by
  simp only [take,Settings.mk.injEq,NativeReadSet.select_iff,SameReads]

/-- Two histories and approval books may differ outside the retained inputs. -/
theorem packet_iff {y : Receipt n} {other : List (Approval n)} :
    reduce cfg users book x = reduce cfg' users' other y ↔
    minimize x = minimize y ∧
    NativeIntentFocus.select x.notices book = NativeIntentFocus.select y.notices other ∧
    SameReads (minimize x).notices (NativeIntentFocus.select x.notices book) cfg cfg' users users' := by
  simp only [reduce,Packet.mk.injEq]
  refine and_congr_right fun history => and_congr_right fun kept => ?_
  rw [← history,← kept,settings_iff]

/-- Rebuilding from the local packet cannot introduce any extra defaults or
    expand the retained profile, including on rejected requests. -/
theorem reproject (cfg : Verification) (users : Directory) (book : List (Approval n))
    (x : Receipt n) (pad : Defaults) :
    let p := reduce cfg users book x
    reduce (restore pad p.settings) (directory pad p.settings) p.approvals p.receipt = p := by
  dsimp only
  symm
  apply packet_iff.mpr
  refine ⟨(NativeDirectory.idempotent x).symm,(NativeDirectory.filtered x book).symm,?_,?_,?_,?_⟩
  · intro k mem
    exact (value (fun j => (users j).account) pad.account mem).symm
  · intro p mem
    exact (value (fun q => cfg.sha q.1 q.2) pad.digest mem).symm
  · intro p mem
    exact (value (fun q => (users q.1).resolve q.2) pad.contract mem).symm
  · intro k mem
    exact (value cfg.verification pad.key mem).symm

/-- Changes to unused signer data, discarded events, unselected approvals,
    unqueried site lists and omitted price sources compose in one result. -/
theorem local_independent {y : Receipt n} {other : List (Approval n)}
    {word' : Ticket → List Site} {window' : Window n}
    (pad : Defaults) (venue : Ticket → SwapIntent.Venue n) (hub : Ticket → N3xIntent.Snapshot n)
    (first : ∀ k, cfg.fields k = BodyCodec.decode)
    (second : ∀ k, cfg'.fields k = BodyCodec.decode)
    (history : minimize x = minimize y)
    (kept : NativeIntentFocus.select x.notices book = NativeIntentFocus.select y.notices other)
    (same : SameReads (minimize x).notices (NativeIntentFocus.select x.notices book)
      cfg cfg' users users')
    (sites : ∀ a ∈ NativeIntentFocus.select x.notices book, word a.ticket = word' a.ticket)
    (prices : limited venue hub window = limited venue hub window') :
    audit table fs host cfg network users ρ word window book chain enc protect m x =
      audit table fs host cfg' network users' ρ word' window' other chain enc protect m y := by
  have equal := packet_iff.mpr ⟨history,kept,same⟩
  have samePaths : paths (reduce cfg users book x).approvals word =
      paths (reduce cfg users book x).approvals word' := by
    apply (NativeReadSet.select_iff _ _ _).mpr
    intro t mem
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
    exact sites a h
  rw [← local_replay venue hub pad first,← local_replay venue hub pad second,
    samePaths,equal,prices]

end SoraSwap.NativeFinite
