/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalDisclosure

/-!
Compare byte transcripts, not just decoded account indices and amounts.
Guests can start with different stale stack and unused result bytes.
Follow each visit back to its own readable memory immediately before
the service, including visits in nested calls.
-/
namespace SoraSwap.CodeC10PrincipalIsolation
open CodeC10PrincipalPackets (slots fetch read)
open CodeC10PrincipalTree (Visit Pair collect)
open CodeC10PrincipalFrame (field fields)
open CodeC10PrincipalBatch (Policy frame Checked prepare)
open CodeC10PrincipalValue (Context context)
open CodeC10DeliveryPacket (state states)
open CodeC10Guest (State)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestIsolation (Same Children)
open CodeC10GuestQueue (Settings Aligned)
open CodeC10HostBatch (prepared)
open CodeC10HostQueue (Origin Input Pricing change)
open CodeC10HostFrame (Word Request Value)
open CodeC10GuestTree (Tree Closed Principal)
open CodeC10GuestJournal (Corresponds)
open CodeC10PrincipalDisclosure (check)
open CodeC10GuestDisclosure (Reads)
open CodeC10Queue (Valid Catalog)
open CodeC10Exposure (Run Literals)
open CodeC10Policy (Loaded)
open CodeC10Dispatch (Table)
open CodePublicFrame (Names)
open StateCell (Codec)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SigningFiles (Bytes)

variable {n : Nat} {c : Context n} {a b : Visit} {m : Policy} {s t : State} {r : Request n}
    {us vs : List Visit} {ms : List Policy} {os : List Origin}
    {ds : List (Settings n)} {rs : List (Request n)}

theorem required (typed : fields c (frame a m s) a.window r) :
    ∀ i ∈ slots a, ∃ v, field c (frame a m s) a.event.regs i v := by
  obtain ⟨_,data⟩ := typed
  intro i mem
  cases kind : r.op.action <;> simp only [kind] at data
  · obtain ⟨id,asset,name,_,_,_,_,home⟩ := data
    simp [slots,id,CodeC10GuestConfidentiality.handles] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,asset⟩
    · exact ⟨_,name⟩
    · exact ⟨_,home⟩
  · obtain ⟨id,_,src,dst,asset,amount,scope⟩ := data
    simp [slots,id,CodeC10GuestConfidentiality.handles,scope] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact ⟨_,src⟩
    · exact ⟨_,dst⟩
    · exact ⟨_,asset⟩
    · exact ⟨_,amount⟩
  all_goals
    obtain ⟨id,_,actor,asset,amount⟩ := data
    simp [slots,id,CodeC10GuestConfidentiality.handles] at mem
    rcases mem with rfl|rfl|rfl
    · exact ⟨_,actor⟩
    · exact ⟨_,asset⟩
    · exact ⟨_,amount⟩

theorem stable {i : Nat} {v : Value n}
    (seen : field c (frame a m s) a.event.regs i v)
    (same : CodeC10MemoryPort.Same s.space t.space) : fetch a s i = fetch a t i := by
  obtain ⟨_,_,_,_,_,raw,own,len,bytes,typed⟩ := seen
  have got : fetch a s i = some raw :=
    CodeC10ArgumentBytes.checked.mpr ⟨len,bytes,CodeC10DlmmPackets.parses typed⟩
  rw [got]
  symm
  apply CodeC10ArgumentBytes.unchanged got
  intro j lo hi
  have mem := same.memory
  have legal := own.1.2.2.1
  simp only [frame] at legal
  cases spec : s.space.frames with
  | nil => rw [spec] at legal; contradiction
  | cons f tail =>
    rw [spec] at legal mem
    exact CodeC10MemoryView.allowed mem legal j
      (Bool.and_eq_true_iff.mpr ⟨decide_eq_true lo,decide_eq_true hi⟩)

theorem packet (pair : Pair a b) (ran : state a.guest a.event.cut = some s)
    (typed : fields c (frame a m s) a.window r) : read a = read b := by
  obtain ⟨same,visit⟩ := pair
  obtain ⟨t,other,eq⟩ := states same _ _ ran
  have indices : slots a = slots b := congrArg
    (fun e : CodeC10GuestHistory.Occurrence => CodeC10GuestConfidentiality.handles e.id e.regs) visit
  simp only [CodeC10PrincipalPackets.read,← visit,ran,other,Option.bind_eq_bind,Option.bind_some,← indices]
  have go (is : List Nat) (subset : ∀ i ∈ is, i ∈ slots a) :
      is.mapM (fetch a s) = is.mapM (fetch b t) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      obtain ⟨v,seen⟩ := required typed i (subset _ List.mem_cons_self)
      have one : fetch a s i = fetch b t i := by
        rw [stable seen eq.space]
        unfold fetch
        rw [visit]
      rw [List.mapM_cons,List.mapM_cons,one,ih (fun _ h => subset _ (List.mem_cons_of_mem _ h))]
  exact go _ fun _ h => h

theorem packets (paired : Aligned Pair us vs) (typed : Checked c us ms os ds rs) :
    us.mapM read = vs.mapM read := by
  induction typed generalizing vs with
  | nil => cases paired; rfl
  | cons _ _ ran _ data _ ih =>
    cases paired with
    | cons pair more => rw [List.mapM_cons,List.mapM_cons,packet pair ran data,ih more]

variable {files : List Loaded} {bundle : List AssetAccess.Entry} {table : Table}
    {j k : Invocation} {xs ys : List Tree} {ps : List Principal} {items : List (Input n)}
    {names : Names n} {lit : Literals} {record : Run n Word} {codec : Codec}
    {queue : CodeC10HostQueue.State n} {query : Option Catalog} {fees : Pricing n}
    {codes : Codecs} {keys : Credentials} {idle : List Nat} {texts : List String}
    {left right : Reads} {raw : Bytes} {fuel : Nat}

theorem mirrors (same : Same j k) (children : Children xs ys)
    (journal : CodeC10GuestJournal.Verified files bundle table)
    (closed : Closed files bundle table j xs ps)
    (paired : Aligned Corresponds ps (items.map Input.event))
    (source : CodeC10Exposure.Checked files bundle names lit record)
    (order : items.map Input.event = record.calls) (ready : prepared record.d.resolve items)
    (valid : Valid change queue.queued)
    (pass : check names codec record fuel j xs ms items ps queue query fees
      codes keys idle texts left right = some raw) :
    check names codec record fuel k ys ms items ps queue query fees
      codes keys idle texts left right = some raw := by
  obtain ⟨us,ds,_,_,_,ok⟩ := CodeC10PrincipalDisclosure.checked journal closed paired
    source order ready valid pass
  obtain ⟨vs,visited,eq⟩ := CodeC10PrincipalTree.paired same children us ok.ordered
  obtain ⟨_,more,_,typed⟩ := ok.verified.visits
  cases Option.some.inj (more.symm.trans ok.ordered)
  simp only [check,ok.ordered,visited,Option.bind_eq_bind,Option.bind_some,
    CodeC10PrincipalBatch.paired eq,packets eq typed] at pass ⊢
  exact pass

theorem isolated (same : Same j k) (children : Children xs ys)
    (journal : CodeC10GuestJournal.Verified files bundle table)
    (closed : Closed files bundle table j xs ps)
    (paired : Aligned Corresponds ps (items.map Input.event))
    (source : CodeC10Exposure.Checked files bundle names lit record)
    (order : items.map Input.event = record.calls) (ready : prepared record.d.resolve items)
    (valid : Valid change queue.queued) :
    check names codec record fuel j xs ms items ps queue query fees codes keys idle texts left right =
      check names codec record fuel k ys ms items ps queue query fees codes keys idle texts left right := by
  cases pass : check names codec record fuel j xs ms items ps queue query fees
      codes keys idle texts left right with
  | some raw => exact (mirrors same children journal closed paired source order ready valid pass).symm
  | none =>
    cases other : check names codec record fuel k ys ms items ps queue query fees
        codes keys idle texts left right with
    | none => rfl
    | some raw =>
      have closed' := CodeC10GuestIsolation.unchanged same children closed
      have accepted := mirrors same.symm children.symm journal closed' paired source order ready valid other
      rw [pass] at accepted
      contradiction

end SoraSwap.CodeC10PrincipalIsolation
