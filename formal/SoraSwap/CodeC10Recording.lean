/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Receipt

/-!
Connect each admitted event to the values read for its approved
position. The interpretation of incoming machine operands remains an
explicit hypothesis. A predicted field can use only that ticket's
reader environment, with arbitrary defaults outside it.
-/
namespace SoraSwap.CodeC10Recording
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodeC10Events (Event Valid Admitted service observed)
open CodeC10Receipt (Witness)
open CodeC10Origin (Selected Scalar)
open CodeCatalog (Card Place)
open CodeOrigin (input term)
open CodeSelection (Algebra eval)
open CodeC10Launch (Frame)
open CodeDelivery (values expected Opening)
open CodeC10Image (File)
open CodePolicy (number)
open CodePublish (inputs)
open CodePublicFrame (Matches)
open AssetAccess (Entry)
open AssetIntent (Ticket)
open MultiSigner (Row)

variable {α β : Type} {n : Nat} {files : List Loaded} {bundle : List Entry} {table : Table}
  {c : Card} {f : File} {r : Frame α β} {src : String → β}

structure Reads (f : File) (c : Card) (r : Frame α β) (src : String → β) : Prop where
  authority : r.view r.a.authority = src "context::authority()"
  subject : r.view r.a.subject = src "context::seiyaku_subject()"
  state : ∀ key k schema, Scalar f key k schema →
    r.view (r.a.load (r.a.unpack (r.a.literal schema) (r.a.read (r.a.literal k))) 8) = src key
  opening : Opening c r.a r.view src
  sale : c.op = .register → r.view (r.p.literal 69) = src "\"SALE\"" ∧
    r.view (r.p.number 29) = src "NumericSpec::fractional(28)" ∧
    r.view (r.p.number 1) = src "Mintable::Once"

theorem ordered (sel : Selected f c) (env : Reads f c r src) :
    (values c r.a).map r.view =
      (c.args.map Prod.fst).map src ++ if c.op = .transfer then [r.view r.a.zero] else [] := by
  have equal : ((CodeOrigin.variables c).map (eval r.a)).map r.view =
      (c.args.map Prod.fst).map src := by
    simp only [CodeOrigin.variables,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro pair mem
    have name := sel.names pair mem
    rcases pair with ⟨key,place⟩
    cases place with
    | authority => rw [CodeC10Origin.authority name rfl]; exact env.authority
    | subject => rw [CodeC10Origin.subject name rfl]; exact env.subject
    | state k s => exact env.state _ k s (CodeC10Origin.state name rfl)
    | _ => exact env.opening _ (List.mem_filter.mpr ⟨mem,rfl⟩)
  unfold values input
  split <;> simp [equal,eval]

variable {e : Event α String} {env : SourceBatch.Inputs n} {row : Row n}
  {source : String → String} {calls : List (Event α String)} {rows : List (Row n)}

theorem delivered (ok : CodeC10Coverage.Verified files bundle table) (valid : Valid files e)
    (meaning : Reads e.image.file e.card e.machine source) :
    (service e).2 = some (expected e.card (e.machine.view e.machine.a.zero) source) := by
  obtain ⟨b,seen,got⟩ := CodeC10Launch.logged ok.delivery.writers valid.file valid.record
    e.machine valid.keep
  have eq := ordered (CodeC10Events.site ok valid).2.2 meaning
  rw [← got] at eq
  simp only [service,observed,seen,Option.map_some,Option.some.injEq]
  cases h : e.card.op with
  | register =>
    obtain ⟨name,spec,mint⟩ := meaning.sale h
    simp [inputs,h,number] at eq
    have len : e.card.args.length = 2 := by simpa using congrArg List.length eq.symm
    unfold expected Card.terms
    generalize e.card.args = xs at *
    match xs with
    | [u,v] =>
      simp [h,CodeC10Publish.original,number,name,spec,mint] at *
      exact ⟨eq.1,eq.2⟩
    | [] | [_] | _ :: _ :: _ :: _ => simp at len
  | transfer | burn | mint =>
    simpa [expected,Card.terms,h,number,CodeC10Publish.original,inputs] using eq

def Position (env : SourceBatch.Inputs n) (row : Row n) (e : Event α String) :=
  ∃ t : Ticket, ∃ req i site b, row.tag = some (t.key,req) ∧ t.request = req.val ∧
    t.signature.root = row.entry.name ∧ i < (env.model.word t).length ∧
    (env.model.word t)[i]? = some site ∧ AssetBinding.bind AssetBindings.all site = some b ∧
    Witness env t i e.card site b row.op ∧
    ∃ source, Reads e.image.file e.card e.machine source ∧
      ∃ f : SourceScope.Defaults n, ∀ pair ∈ b.write.args, ∀ value,
        CodeJournal.read (CodeScoped.isolate env t f) t i b pair.1 = some value →
          value.means env.resolve (source pair.2)

theorem matched (ok : CodeC10Coverage.Verified files bundle table)
    (valid : Valid files e) (position : Position env row e) :
    Matches env.resolve row.op (service e) := by
  obtain ⟨t,_,i,site,b,_,_,_,live,_,_,w,source,reads,f,agree⟩ := position
  obtain ⟨frame,someFrame,len,_⟩ := (CodeC10Events.disclosed ok valid).2
  have same := Option.some.inj (someFrame.symm.trans (delivered ok valid reads))
  refine ⟨w.ledger,frame,someFrame,len,?_⟩
  intro slot value used
  obtain ⟨expr,seen,passed,read⟩ := CodeC10Receipt.argument w
    (CodeC10Entry.member.mp valid.record).1 live used (e.machine.view e.machine.a.zero) source
  refine ⟨_,?_,agree _ seen _ (read f)⟩
  change (_,_) ∈ (AssetBinding.schema e.card.op).zip frame
  rw [w.ledger,same]
  exact passed

inductive Aligned (env : SourceBatch.Inputs n) : List (Row n) → List (Event α String) → Prop
  | nil : Aligned env [] []
  | cons {row e rs es} : Position env row e → Aligned env rs es → Aligned env (row::rs) (e::es)

theorem recorded (ok : CodeC10Coverage.Verified files bundle table)
    (valid : Admitted files calls) (aligned : Aligned env rows calls) :
    CodePublicLog.Recording env.resolve (rows.map Row.op) (calls.map service) := by
  induction aligned with
  | nil => exact .nil
  | cons position _ ih =>
    exact .cons (matched ok (valid _ List.mem_cons_self) position)
      (ih fun x h => valid x (List.mem_cons_of_mem _ h))

end SoraSwap.CodeC10Recording
