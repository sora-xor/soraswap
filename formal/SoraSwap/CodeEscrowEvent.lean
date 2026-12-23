/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeEscrowRelease

/-! Check the compact UTF-8 argument object used by smoke_escrow.sh.
This is a check on supplied bytes. Authenticating delivery, mapping
the native event to those bytes and granting trigger rights are external.
-/
namespace SoraSwap.CodeEscrowEvent
open SigningFiles (Bytes)
open AssetPayload (encode unpack)
open ClientEcho (utf8)
open EscrowPosted (Manager Applied)
open EscrowExecution (Context)
open CodePolicy (Loaded)

def fields (name : String) (code : Int) : AssetPayload.Fields :=
  [("escrow_id",name),("condition_code",code.repr)]

def bytes (name : String) (code : Int) : Bytes :=
  utf8 ((encode (fields name code)).getD "")

def parse (raw : Bytes) : Option (String × Int) := do
  let text ← String.fromUTF8? ⟨raw.toArray⟩
  let [(_,name),(_,repr)] := unpack (some text) | none
  let code ← AssetNumber.integer repr
  guard (raw = bytes name code)
  return (name,code)

variable {n : Nat} {name : String} {code : Int} {raw : Bytes} {c : Manager n} {id : Nat}

theorem unpacked (name : String) (code : Int) :
    unpack (some ((encode (fields name code)).getD "")) = fields name code := by
  let schema : AssetABI.Signature :=
    ⟨"soraswap_escrow_settle",[⟨"escrow_id",.name⟩,⟨"condition_code",.integer⟩]⟩
  exact AssetPayload.round_trip (s := schema) (ps := fields name code)
    (by decide +kernel) (List.Perm.refl _)

theorem exact_bytes :
    parse raw = some (name,code) ↔ raw = bytes name code ∧ AssetNumber.Fits code := by
  constructor
  · intro h
    obtain ⟨s,_,rest⟩ := Option.bind_eq_some_iff.mp h
    split at rest
    · obtain ⟨k,read,tail⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,pass,eq⟩ := Option.bind_eq_some_iff.mp tail
      cases eq
      have reject : (failure : Option Unit) = none := rfl
      exact ⟨by apply Classical.byContradiction; intro bad; simp [guard,bad,reject] at pass,
        (AssetNumber.integer_exact.mp read).1⟩
    contradiction
  · rintro ⟨rfl,valid⟩
    have utf (s : String) : String.fromUTF8? ⟨(utf8 s).toArray⟩ = some s := by
      simp [utf8,String.fromUTF8?]
      exact s.isValidUTF8
    simp only [parse,bytes,utf,Option.bind_eq_bind,Option.bind_some,unpacked]
    simp only [fields,AssetNumber.integer_repr,ite_eq_left valid,Option.bind_some]
    rfl

def select (c : Manager n) (raw : Bytes) :=
  CodeEscrowSigned.bindEvent c (parse raw) .event

theorem selected :
    select c raw = some (id,.trigger,some code) ↔
      raw = bytes (c.name id) code ∧ AssetNumber.Fits code ∧ c.identify (c.name id) = some id := by
  rw [select,CodeEscrowSigned.triggered,exact_bytes,and_assoc]

def delivered (c : Manager n) (ctx : Context n) (raw : Bytes) : Context n :=
  {ctx with eventId := (parse raw).bind fun p => c.identify p.1,
            eventCode := (parse raw).map Prod.snd}

def execute (file : CodeImage.File) (c : Manager n) (ctx : Context n)
    (s : Escrow.State n) (id : Nat) (raw : Bytes) :=
  CodeEscrowCommit.execute file c.config (delivered c ctx raw) s id .trigger

variable {g : Loaded} {ctx : Context n} {s : Escrow.State n} {out : EscrowExecution.Result n}

theorem bound (ok : CodeEscrowImage.Checked g)
    (ran : execute g.file c ctx s id raw = some out) :
    ∃ code, raw = bytes (c.name id) code ∧ AssetNumber.Fits code ∧
      c.identify (c.name id) = some id ∧
      (delivered c ctx raw).eventId = some id ∧ (delivered c ctx raw).eventCode = some code := by
  obtain ⟨_,f,p,input,key,pre,_⟩ := CodeEscrowCommit.applied ran
  simp only [CodeEscrowSelect.input,Option.some.injEq] at input
  subst f
  rw [CodeEscrowPlan.proposed ok] at pre
  cases seen : parse raw with
  | none => simp [CodeEscrowPlan.plan,CodeEscrowSelect.base,delivered,seen] at pre
  | some result =>
    obtain ⟨word,k⟩ := result
    cases hit : c.identify word with
    | none => simp [CodeEscrowPlan.plan,CodeEscrowSelect.base,delivered,seen,hit] at pre
    | some i =>
      simp [CodeEscrowSelect.base,delivered,seen,hit] at key
      subst i
      obtain ⟨eq,valid⟩ := exact_bytes.mp seen
      have name := c.inverse word id hit
      exact ⟨k,by rw [name,eq],valid,by rw [name,hit],
        by simp [delivered,seen,hit],by simp [delivered,seen]⟩

theorem unique (ok : CodeEscrowImage.Checked g)
    {j : Nat} {other : Context n} {t : Escrow.State n} {r : EscrowExecution.Result n}
    (first : execute g.file c ctx s id raw = some out)
    (second : execute g.file c other t j raw = some r) : id = j := by
  obtain ⟨_,_,_,_,hit,_⟩ := bound ok first
  obtain ⟨_,_,_,_,hit',_⟩ := bound ok second
  exact Option.some.inj (hit.symm.trans hit')

variable {d : PostedHistory.Policy n} {pre post : EscrowPosted.State n}
  {x : MultiSigner.Call n} {a : AssetPermit.Approval n} {actor : Fin n}

theorem approved (ok : CodeEscrowImage.Checked g) (venue : c.venue = .escrow)
    (app : Applied d c pre x post a .trigger actor id .trigger out)
    (authentic : parse raw = c.event a.ticket) :
    a.ticket.args = [] ∧ a.ticket.fields "payload" = none ∧
    (∃ k, raw = bytes (c.name id) k ∧ AssetNumber.Fits k) ∧
    execute g.file c (EscrowPosted.context c a.ticket actor x.inv.auth) pre.book id raw = some out := by
  obtain ⟨empty,missing,_⟩ := CodeEscrowSigned.trigger_empty app
  obtain ⟨k,hit,_⟩ := app.fields
  have call := (CodeEscrowApproval.reproduced ok venue app).1
  refine ⟨empty,missing,⟨k,exact_bytes.mp (authentic.trans hit)⟩,?_⟩
  rw [execute,delivered,authentic]
  exact call

end SoraSwap.CodeEscrowEvent
