/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageInspection

/-!
Check the requests of one committed interval against a full observation
log. Every matching send must pass, including the first release selected
by the shared observer. Two prefixes of that log which already contain
the first release must identify the same profile and delivery.
-/
namespace SoraSwap.ImageEarliest
open ImageCatalog (Catalog Plan Spec)
open ImageEvidence (Instance Snapshot)
open ComparedImages (Image Report)
open SourceBatch (Inputs)
open SignerTimeline (Event Population)
open MultiSigner (Step events ledger)
open PostedHistory (batch posted)
open CanonicalRequest (Accepted)
open BrowserSubmission (Delivery)
open SharedSafety (Earliest)

variable {n : Nat} {p : Population} {plan : Plan} {files : List Image} {reports : List Report}
  {x : Snapshot} {store : WriterArtifact.Snapshot} {env : Inputs n} {log : List (Event p)}
  {xs l l' tail : List (Step p n)} {k j j' : Nat} {req : Accepted}
  {d : Delivery (p.context j)} {d' : Delivery (p.context j')}

def check (plan : Plan) (files : List Image) (x : Snapshot) (store : WriterArtifact.Snapshot)
    (env : Inputs n) (log : List (Event p)) (s : Ledger.State n) (xs : List (Step p n)) :=
  (SourceReplay.requests s xs).all (ImageInspection.ticket plan files x store env log)

theorem passed {s z : Ledger.State n} {call : MultiSigner.Call n}
    (pass : check plan files x store env log s xs = true)
    (loc : xs = l ++ .invoke call :: tail)
    (ran : Ledger.run call.inv.auth (ledger s l) call.inv.ops = some z)
    (active : call.inv.ops ≠ []) (tag : call.tag = some (k,req)) :
    ImageInspection.ticket plan files x store env log (k,req.val) = true := by
  have present : batch call ∈ posted s xs := by
    rw [PostedHistory.occurrence loc ran active]
    exact List.mem_append_right _ List.mem_cons_self
  exact List.all_eq_true.mp pass _ (List.mem_filterMap.mpr ⟨_,present,by simp [batch,tag]⟩)

theorem released {t : AssetIntent.Ticket} {r : AssetPath.Rule} {a : Instance} {spec : Spec}
    {file : Image} {ops : List (Ledger.Op n)}
    (catalog : Catalog plan files reports) (snapshot : ImageEvidence.Accepted plan files x)
    (valid : ImagePrediction.Result plan files reports x env k req.val ops t r a spec file)
    (codec : p.fields j = BodyCodec.decode)
    (pass : ImageInspection.ticket plan files x store env log (k,req.val) = true)
    (prefixOf : List.IsPrefix (events l) log) (first : Earliest l k req j d) :
    ∃ choice bytes,
      ImageReceipt.Released (p := p) x store env k req t a file j d choice bytes := by
  simp only [ImageInspection.ticket,valid.source.parsed.restored,Option.any,Bool.and_eq_true]
    at pass
  obtain ⟨⟨⟨_,aligned⟩,_⟩,ok⟩ := pass
  obtain ⟨left,right,cut,_⟩ := first.2
  have sent : Event.send j (.browser d) ∈ log := by
    apply prefixOf.subset
    rw [cut]
    exact List.mem_append_right _ List.mem_cons_self
  let result := ImageInspection.observed store d && ImageReceipt.verify plan files x store d t
  have used : result = true := List.all_eq_true.mp ok result (List.mem_filterMap.mpr
    ⟨_,sent,by simp [result,ImageInspection.inspect,first.1.2.1,first.1.2.2.1]⟩)
  obtain ⟨seen,verified⟩ := Bool.and_eq_true_iff.mp used
  exact ImageReceipt.released catalog snapshot valid first.1 codec (ImageInspection.captured seen)
    (fun row mem => of_decide_eq_true (List.all_eq_true.mp aligned row mem)) verified

/-- The first observable position agrees even if the identical send occurs again later. -/
theorem threshold {es fs : List (Event p)} {a b : Nat} {item : SignerIsolation.Item}
    (left : List.IsPrefix es log) (right : List.IsPrefix fs log)
    (bound : a < es.length) (other : b < fs.length)
    (first : ∀ i, SharedObserver.Before es i item ↔ a < i)
    (second : ∀ i, SharedObserver.Before fs i item ↔ b < i) : a = b := by
  obtain ⟨_,h⟩ := left
  obtain ⟨_,g⟩ := right
  have agree (i : Nat) (small : i ≤ es.length) (fits : i ≤ fs.length) : a < i ↔ b < i := by
    have eq := congrArg (List.take i) (h.trans g.symm)
    rw [List.take_append_of_le_length small,List.take_append_of_le_length fits] at eq
    rw [← first,← second,SharedObserver.Before,SharedObserver.Before,eq]
  rcases Nat.lt_trichotomy a b with lt|eq|gt
  · have := agree (a + 1) bound (by omega)
    omega
  · exact eq
  · have := agree (b + 1) (by omega) other
    omega

theorem unique_prefix (left : List.IsPrefix (events l) log) (right : List.IsPrefix (events l') log)
    (first : Earliest l k req j d) (second : Earliest l' k req j' d') : j = j' ∧ HEq d d' := by
  obtain ⟨a,b,cut,early⟩ := first.2
  obtain ⟨c,f,split,other⟩ := second.2
  have eq := threshold left right (a := a.length) (b := c.length)
    (by simp [cut]) (by simp [split]) early other
  obtain ⟨_,h⟩ := left
  obtain ⟨_,g⟩ := right
  have same := congrArg (List.drop a.length) (h.trans g.symm)
  rw [cut,split,List.append_assoc,List.append_assoc,List.drop_left,eq,List.drop_left] at same
  have send := (List.cons.inj same).1
  cases send
  exact ⟨rfl,HEq.rfl⟩

theorem unique (first : Earliest l k req j d) (second : Earliest l k req j' d') :
    j = j' ∧ HEq d d' :=
  unique_prefix (log := events l) (List.prefix_refl _) (List.prefix_refl _) first second

end SoraSwap.ImageEarliest
