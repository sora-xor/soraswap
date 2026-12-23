/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodePublicLog
import SoraSwap.PrivateCoverage

/-!
Relate an offline scan of the financial projection to the actual modeled
argument stream. Scan UTF-8 values in publication order with no separator,
including across field and event boundaries. The host observes the opcode
as well. This stream does not include pointer bytes, logs or timing.
-/
namespace SoraSwap.CodeLogProtection
open CodePublicFrame (Packet Names render extra reader)
open CodePublicLog (Normal Recording Captured reconstruct)
open CodeEvents (Event observed)
open AssetInstruction (Resolution)
open MultiSigner (Row Step journal events ledger)
open Ledger (State Op)
open PrivateCoverage (Protected scan)
open ClientEcho (Credentials utf8)
open SigningFiles (Bytes)
open ResponseTokens (Codecs)
open SignerTimeline (Population Before)
open SourceAudit (Reviewed)
open SourceBatch (Tick)
open AssetIntent (Ticket)
open CodePolicy (Loaded)

def chunks (frames : List Packet) : List (Bool × Bytes) :=
  frames.flatMap fun frame => (frame.2.getD []).map fun field => (true,utf8 field)

def stream (frames : List Packet) := ((chunks frames).map Prod.snd).flatten

variable {n : Nat} {α : Type} {p : Population} {s : State n} {xs : List (Step p n)}
  {ρ : Resolution n} {names : Names n} {frames : List Packet} {ops : List (Op n)}
  {c : Codecs} {k : Credentials} {idle : List Nat} {texts : List String}
  {d : PostedHistory.Policy n} {m : WriterAmounts.Model n} {ticks : Ticket → Option (Tick n)}
  {files : List Loaded} {calls : List (Event α String)}

def projected (names : Names n) (ops : List (Op n)) (more : List (List String)) :=
  chunks (List.zipWith (render names) ops more)

theorem same (data : Recording ρ ops frames) (normal : Normal names ρ ops frames) :
    projected names ops (frames.map extra) = chunks frames := by
  rw [projected,CodePublicLog.canonical data normal]

/-- A passing scan requires all signing credentials in the history,
    plus the explicitly selected idle profiles and private strings. -/
def Checked (c : Codecs) (k : Credentials) (idle : List Nat) (texts : List String)
    (names : Names n) (s : State n) (xs : List (Step p n)) (frames : List Packet) :=
  scan c k (events xs) idle texts
    (projected names ((journal s xs).map Row.op) (frames.map extra)) = true

structure Safe (p : Population) (xs : List (Step p n)) (s : State n) (stream : Bytes)
    (c : Codecs) (texts : List String) : Prop where
  signer : ∀ row ∈ journal s xs, ∃ i req, row.tag = some (i,req) ∧
    CredentialBinding.Uses (events xs) i ∧ (∀ j, ¬ Before (events xs) j (.key i)) ∧
    Protected (p.secret i) stream ∧ PrivateRecordPrivacy.TextSafe (p.secret i) stream
  data : ∀ t ∈ texts, ∀ value, value ≠ "" →
    (value = t ∨ value = c.jsonEscape t ∨ value = c.urlQuote t ∨ value = c.base64 t) →
    ¬ List.IsInfix (utf8 value) stream ∧
    ¬ List.IsInfix (utf8 value) (OutputEscapes.decode stream)

theorem protectedStream (ok : Reviewed d m ticks s xs) {fields : List (Bool × Bytes)}
    (passed : scan c k (events xs) idle texts fields = true) :
    Safe p xs s (fields.map Prod.snd).flatten c texts := by
  constructor
  · intro row member
    obtain ⟨front,back,split⟩ := List.append_of_mem member
    obtain ⟨l,x,r,_,_,_,_,_,a,req,h⟩ :=
      WriterReceipt.atRow (d := d) ok.audit ok.codec split
    obtain ⟨delivery,_,sent,_⟩ := h.browser
    have used : CredentialBinding.Uses (events xs) a.ticket.key := by
      left
      refine ⟨.browser delivery,?_⟩
      rw [h.history]
      simpa [events] using Or.inl (b := SignerTimeline.Event.send a.ticket.key (.browser delivery) ∈ events r) sent
    exact ⟨a.ticket.key,req,h.identified,used,h.protectedKey,
      PrivateCoverage.signer passed (.inl used),PrivateCoverage.signer_text passed (.inl used)⟩
  · intro t selected value nonempty form
    exact PrivateCoverage.sensitive passed selected nonempty form

theorem protectedLog (ok : Reviewed d m ticks s xs)
    (data : Recording ρ ((journal s xs).map Row.op) frames) (normal : Normal names ρ ((journal s xs).map Row.op) frames)
    (passed : Checked c k idle texts names s xs frames) :
    Safe p xs s (stream frames) c texts := by
  rw [Checked,same data normal] at passed
  exact protectedStream ok passed

/-- At an individual event require a matching approved operation and
    its machine interpretation. The typed route uses parameter and
    sender provenance. The general route also handles registration.
    Both use the same isolated reader as the journal receipt. -/
def Position (env : SourceBatch.Inputs n) (row : Row n) (e : Event α String) :=
  ∃ t : Ticket, ∃ req i site b, row.tag = some (t.key,req) ∧ t.request = req.val ∧
    t.signature.root = row.entry.name ∧ i < (env.model.word t).length ∧
    (env.model.word t)[i]? = some site ∧ AssetBinding.bind AssetBindings.all site = some b ∧
    CodeJournal.Witness env t i e.image e.card site b row.op ∧
    ∃ f : SourceScope.Defaults n,
      (∃ j found g meaning,
        CodeVisible.Execution e.image e.card j found g e.inputs e.host e.view meaning ∧
        ∀ ds, CodeResolved.dependencies j g e.card = some ds →
          CodeValueReceipt.Linked env t i b j e.card ds meaning f) ∨
      (∃ source, CodeDelivery.Reads e.image.file e.inputs e.view source ∧
        CodeDelivery.Opening e.card e.inputs e.view source ∧ CodeDelivery.Sale e.card e.host e.view source ∧
        ∀ pair ∈ b.write.args, ∀ value,
          CodeJournal.read (CodeScoped.isolate env t f) t i b pair.1 = some value →
          value.means env.resolve (source pair.2))

variable {env : SourceBatch.Inputs n} {constants : CodeEvents.Constants String}
  {rows : List (Row n)}

inductive Aligned (env : SourceBatch.Inputs n) : List (Row n) → List (Event α String) → Prop
  | nil : Aligned env [] []
  | cons {row e rs es} : Position env row e → Aligned env rs es → Aligned env (row::rs) (e::es)

theorem recorded (users : CodeUser.All files) (valid : CodeEvents.Admitted files constants calls)
    (aligned : Aligned env rows calls) :
    Recording env.resolve (rows.map Row.op) (calls.map observed) := by
  induction aligned with
  | nil => exact .nil
  | @cons row e rs es position _ ih =>
    have event := valid e List.mem_cons_self
    refine .cons ?_ (ih fun x h => valid x (List.mem_cons_of_mem e h))
    obtain ⟨t,_,i,site,b,_,_,_,live,_,_,w,f,which⟩ := position
    rcases which with ⟨j,found,g,meaning,path,reads⟩ | ⟨source,reads,prior,sale,agree⟩
    · exact CodePublicFrame.traced users event.file w live path reads
    · exact CodePublicFrame.fromTicket w live reads prior sale event.keep agree

/-- The protection and reconstruction claims refer to the same complete
    sequence of interpreted calls. No live correspondence is inferred. -/
theorem result (users : CodeUser.All files) (ok : Reviewed d m ticks s xs)
    (valid : CodeEvents.Admitted files constants calls)
    (aligned : Aligned (SourceAudit.fromModel d m ticks) (journal s xs) calls)
    (normal : Normal names d.resolve ((journal s xs).map Row.op) (calls.map observed))
    (passed : Checked c k idle texts names s xs (calls.map observed)) :
    Safe p xs s (stream (calls.map observed)) c texts ∧
    reconstruct (reader d.resolve) s (calls.map observed) = some (ledger s xs) ∧
    (Ledger.Backed s → Ledger.Backed (ledger s xs)) := by
  have data : Captured d.resolve s xs calls := recorded users valid aligned
  exact ⟨protectedLog ok data normal passed,CodePublicLog.balances data,
    fun h => AssetTrace.backed h (MultiSigner.invocations xs)⟩

end SoraSwap.CodeLogProtection
