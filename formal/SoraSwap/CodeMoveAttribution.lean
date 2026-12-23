/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeMoveSafety

/-!
Take an arbitrary committed row, retaining the *same* invocation,
approval, writer and operation index for the browser and image proofs.
A row assigned to a private helper has a replay criterion on the
remaining arguments and host state.
-/
namespace SoraSwap.CodeMoveAttribution
open CodePolicy (Loaded)
open SourceAudit (Reviewed fromModel)
open MultiSigner (Row Step events journal)

variable {n : Nat} {p : SignerTimeline.Population} {files : List Loaded}
  {d : PostedHistory.Policy n} {m : WriterAmounts.Model n}
  {ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)} {s : Ledger.State n}
  {xs : List (Step p n)} {before after : List (Row n)} {r : Row n}

def Attributed (files : List Loaded) (d : PostedHistory.Policy n) (m : WriterAmounts.Model n)
    (ticks : AssetIntent.Ticket → Option (SourceBatch.Tick n)) (s : Ledger.State n)
    (xs : List (Step p n)) (before : List (Row n)) (r : Row n) (after : List (Row n)) :=
  ∃ l x rest left right u v final a req,
    WriterReceipt.Receipt d s xs before r after l x rest left right u v final a req ∧
    SharedSafety.Secure xs l rest final a.ticket.key req ∧
    ∃ j delivery, SharedSafety.Earliest l a.ticket.key req j delivery ∧
      WriterKey.Signed (p := p) d.users a.ticket.key req (WriterBody.input a.ticket) j delivery ∧
    ∃ earlier site later b, m.word a.ticket = earlier ++ site :: later ∧
      earlier.length = left.length ∧ later.length = right.length ∧
      AssetBinding.bind AssetBindings.all site = some b ∧
      ∃ image ∈ files, ∃ card,
        CodeJournal.Witness (fromModel d m ticks) a.ticket left.length image card site b r.op ∧
        (CodeHelper.helper card = true → ∃ k,
          CodeMoveCatalog.row card = CodeMoveCatalog.key k ∧ CodeMoveImage.Verified image.file k ∧
          CodeMoveJournal.Replay files (fromModel d m ticks) a.ticket left.length b r.op
            x.inv.auth u v k ∧
          ∀ market z c h,
            CodeMoveJournal.recover (fromModel d m ticks) a.ticket left.length b k market z = some c →
            CodeMoveJournal.Compatible h c →
            CodeMoveSafety.Protected files x.inv.auth u v xs a.ticket.key j delivery h c)

theorem at_row {hash dir} (images : CodeMoveImage.Bundle files)
    (origins : CodeOrigins.Result files m.entries hash dir) (functions : m.functions = AssetBindings.all)
    (review : Reviewed d m ticks s xs) (directory : SharedSafety.Coherent (events xs))
    (secure : SharedSafety.accept d.users s xs (WriterAudit.permits d) = true)
    (split : journal s xs = before ++ r :: after) :
    Attributed files d m ticks s xs before r after := by
  obtain ⟨l,x,rest,left,right,u,v,final,a,req,receipt,earlier,site,later,b,cut,pos,len,bound,
    image,mem,card,w⟩ := CodeJournal.locate origins functions review split
  obtain ⟨safe,j,delivery,early,signed⟩ := WriterKey.secure directory secure review.codec receipt
  refine ⟨l,x,rest,left,right,u,v,final,a,req,receipt,safe,j,delivery,early,signed,earlier,site,
    later,b,cut,pos,len,bound,image,mem,card,w,fun helper => ?_⟩
  obtain ⟨k,address,verified,replay⟩ := CodeMoveJournal.replay images mem w receipt.step helper
  refine ⟨k,address,verified,replay,fun market z c h recovered compatible => ?_⟩
  obtain ⟨c',found,_,_,_,same,positive,_⟩ := replay.cases market z
  have eq := Option.some.inj (found.symm.trans recovered)
  subst c'
  exact CodeMoveSafety.paid images receipt early signed same positive compatible

end SoraSwap.CodeMoveAttribution
