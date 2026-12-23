/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Footprint

/-!
For a fixed public request and receipt, only lookups along the supplied
authority trails at reachable native states may affect the decision.
The theorem covers both outcomes, including partial or refused attempts.
-/
namespace SoraSwap.NativeC10Noninterference
open NativeC10Registry (Context Capture observe world)
open NativeC10Footprint (Same Trail)
open NativeC10Authority (Invocation)
open NativeC10Live (Gate)
open NativeC10Route (Site)
open CodeC10HostQueue (Effect Stamp)
open CodeC10Policy (Loaded)
open NativeOwnerRules (Encoding)
open NativeC10Routing (Domains dispatch)
open NativeProgram (Store perform)
open NativeScale (Layout)
open NativeC10Privacy (View)

variable {n : Nat}

inductive Prefix (m : Layout n) (d : Domains) (w : Store) (es : List (Effect n)) :
    Nat → Store → List (Effect n) → Prop
  | start : Prefix m d w es 0 w es
  | step {j a b e rest c} :
      Prefix m d w es j a (e :: rest) → dispatch m d e = some c → perform a c = .ok b →
      Prefix m d w es (j+1) b rest

structure Equivalent (ctx : Context) (i : Invocation) (a b : Capture)
    (m : Layout n) (d : Domains) (w : Store) (es : List (Effect n)) : Prop where
  root : ∀ j v rest, Prefix m d w es j v rest → Same ctx (a j v) (b j v) i.root
  trails : ∀ j v rest, Prefix m d w es j v rest →
    ∀ e ∈ es, Trail ctx (a j v) (b j v) i e.origin

variable {files : List Loaded} {codes : List Nat} {enc : Encoding} {i : Invocation}
  {a b : Capture} {ctx : Context} {m : Layout n} {d : Domains} {w v : Store}
  {es rest : List (Effect n)} {j : Nat} {g : Gate}

def Local (files : List Loaded) (codes : List Nat) (ctx : Context) (enc : Encoding)
    (i : Invocation) (g : Gate) :=
  ∀ left right j s, Same ctx left right i.root → Trail ctx left right i s →
    g j (world files codes ctx enc left) s = g j (world files codes ctx enc right) s

theorem checks (eq : Equivalent ctx i a b m d w es) (localGate : Local files codes ctx enc i g)
    (reached : Prefix m d w es j v rest) (sub : rest ⊆ es) :
    NativeC10Live.check i (observe files codes ctx enc a) g m d j v rest =
      NativeC10Live.check i (observe files codes ctx enc b) g m d j v rest := by
  induction rest generalizing j v with
  | nil =>
    exact (eq.root j v [] reached).root
  | cons e tail ih =>
    have mem := sub (List.mem_cons_self (a := e))
    have root := eq.root _ _ _ reached
    have trail := eq.trails _ _ _ reached e mem
    have here := localGate _ _ j _ root trail
    simp only [NativeC10Live.check,observe,root.root,trail.live,here]
    cases hit : dispatch m d e with
    | none => rfl
    | some c =>
      simp only
      cases done : perform v c with
      | error => rfl
      | ok next =>
        have visit := Prefix.step reached hit done
        have post := eq.root _ _ _ visit
        have later := eq.trails _ _ _ visit e mem
        have after := localGate _ _ j _ post later
        have tailCheck := ih visit (fun _ h => sub (List.mem_cons_of_mem _ h))
        simp only [post.root,later.live,after]
        rw [tailCheck]

theorem live (eq : Equivalent ctx i a b m d w es) (localGate : Local files codes ctx enc i g) :
    NativeC10Live.verify i (observe files codes ctx enc a) g m d w es =
      NativeC10Live.verify i (observe files codes ctx enc b) g m d w es := by
  unfold NativeC10Live.verify
  rw [checks eq localGate .start (fun _ h => h)]
  have initial : NativeC10Live.preflight i (observe files codes ctx enc a) w es =
      NativeC10Live.preflight i (observe files codes ctx enc b) w es := by
    rw [Bool.eq_iff_iff]
    simp only [NativeC10Live.preflight,observe,(eq.root _ _ _ .start).root,
      Bool.and_eq_true,List.all_eq_true]
    apply and_congr_right
    intro _
    apply forall_congr' fun e => forall_congr' fun mem => ?_
    rw [(eq.trails _ _ _ .start e mem).live]
  rw [initial]

variable {table : CodeC10Dispatch.Table} {protect : Iroha.AccountId → Bool}
  {limit : Iroha.AssetKey → Nat} {tr : View n} {query : Option CodeC10Queue.Catalog}
  {fees : CodeC10HostQueue.Pricing n} {s : CodeC10HostQueue.State n}
  {names : CodePublicFrame.Names n} {lit : CodeC10Exposure.Literals}
  {attempts : Nat} {captures : List (List Site)} {p : NativeC10Verification.Public n}
  {data : NativeC10Gate.Evidence} {network : SigningFiles.Bytes}

theorem decision (eq : Equivalent ctx i a b m d w tr.host.rows) :
    NativeC10Registered.verify files codes table ctx a i enc m protect limit d w network
      query fees s names lit attempts captures p data tr =
    NativeC10Registered.verify files codes table ctx b i enc m protect limit d w network
      query fees s names lit attempts captures p data tr := by
  have signer : Local files codes ctx enc i (NativeC10Gate.gate i data) :=
    fun _ _ j _ root trail => trail.signer root _ j
  have sites : Local files codes ctx enc i (NativeC10Route.gate files table i captures) :=
    fun _ _ j _ _ trail => trail.sites _ _ j
  have opening :
      (tr.host.rows.all fun e => NativeC10Admission.launch files codes ctx enc i (a 0 w) e.origin) =
      (tr.host.rows.all fun e => NativeC10Admission.launch files codes ctx enc i (b 0 w) e.origin) := by
    rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
    apply forall_congr' fun e => forall_congr' fun mem => ?_
    rw [(eq.trails _ _ _ .start e mem).initial]
  simp only [NativeC10Registered.verify,NativeC10Invocation.verify,NativeC10Deployment.verify,
    opening,live eq signer,live eq sites]

theorem privateInputs {r u : CodeC10Exposure.Run n CodeC10HostFrame.Word}
    {xs ys : List (CodeC10HostQueue.Input n)} {chain : UInt16}
    (eq : Equivalent ctx i a b m d w tr.host.rows)
    (net : r.d.network = u.d.network)
    (same : CodeC10HostPrivacy.SamePublic r u xs ys)
    (targets : NativeC10Gate.project enc chain r = NativeC10Gate.project enc chain u)
    (attempts : NativeC10Single.count r.xs = NativeC10Single.count u.xs) :
    NativeC10Registered.verify files codes table ctx a i enc m protect limit d w r.d.network
      query fees s names lit (NativeC10Single.count r.xs) captures
      (NativeC10Verification.publicInput r xs) (NativeC10Gate.project enc chain r) tr =
    NativeC10Registered.verify files codes table ctx b i enc m protect limit d w u.d.network
      query fees s names lit (NativeC10Single.count u.xs) captures
      (NativeC10Verification.publicInput u ys) (NativeC10Gate.project enc chain u) tr := by
  rw [decision eq]
  exact NativeC10Registered.independent net same targets attempts

end SoraSwap.NativeC10Noninterference
