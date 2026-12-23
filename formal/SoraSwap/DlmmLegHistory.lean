/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.DlmmLegCut
import SoraSwap.DlmmLegBalances
import SoraSwap.CodeC10DlmmSequence

/-! Connect an opened pair of pool and position books to the actual
principal ledger at a selected interior payment. The prefix journal
uses the same calls and observations as the state-opening verifier. -/
namespace SoraSwap.DlmmLegHistory
open CodeC10DlmmSequence (Bundle Entry verify assumeRoots opened)
open CodeC10DlmmWitness (History Frame project)
open CodeC10DlmmLayout (Names)
open StatePoint (Store commitment)
open StateCell (Codec)
open DlmmVerify (Observation)
open PostedHistory (Batch batch)
open DlmmReturn (Notice)
open DlmmSeries (principal)
open LiquidityPosted (Manager State)
open FundingLedger (book)
open FundingJournal (Journal)
open MultiSigner (Call)
open DlmmLegCut (At)

variable {n : Nat} {c : Manager n} {s z : State n} {db : Store} {fs : List Frame}
    {ks : List Codec} {os : List (Observation n)} {rs : List (Notice n)} {r : Notice n}
    {bs : List (Batch n)} {books : List Bundle} {names : Names} {i j k : Nat}

structure Row (names : Names) (c : Manager n) (s : State n) (db : Store) (fs : List Frame)
    (books : List Bundle) (ks : List Codec) (os : List (Observation n)) (bs : List (Batch n))
    (j : Nat) (r : Notice n) (a t : State n) (w : Store) (f : Frame) (b : Bundle)
    (codec : Codec) (o : Observation n) (x : Call n) : Prop where
  prior : (db :: fs.map Prod.fst)[j]? = some w
  next : fs[j]? = some f
  bundle : books[j]? = some b
  key : ks[j]? = some codec
  obs : os[j]? = some o
  posted : bs[j]? = some (batch x)
  entry : Entry names c a t w f b codec o x r
  earlier : Journal s.ledger a.ledger (principal (bs.take j))

theorem indexed (hist : History c s db fs ks os rs z) (trust : assumeRoots db fs books)
    (check : verify names c s (commitment db) (fs.map project) books ks os)
    (order : os.map Observation.posted = bs) (hit : rs[j]? = some r) :
    ∃ a t w f b codec o x, Row names c s db fs books ks os bs j r a t w f b codec o x := by
  subst bs
  induction hist generalizing books j with
  | nil => simp at hit
  | @cons s t z w f fs k ks o os y rs x head source paid tied tail ih =>
    cases books with
    | nil => contradiction
    | cons b books =>
      simp only [List.map_cons,verify,head,Option.any_some,Bool.and_eq_true,project] at check
      obtain ⟨⟨before,after⟩,more⟩ := check
      cases j with
      | zero =>
        cases Option.some.inj hit
        have pre := opened (o := o) paid.prior trust.1 before
        have post := opened (o := o) paid.after trust.2.1 after
        have entry : Entry names c s t w f b k o x r :=
          ⟨source,head,paid,pre,post,tied,CodeC10DlmmFills.filled paid pre.1 post.1⟩
        exact ⟨s,t,w,f,b,k,o,x,rfl,rfl,rfl,rfl,rfl,congrArg some source,entry,
          FundingJournal.empty _⟩
      | succ j =>
        obtain ⟨a,u,w',f',b',k',o',x',row⟩ := ih trust.2.2 more hit
        refine ⟨a,u,w',f',b',k',o',x',row.prior,row.next,row.bundle,row.key,row.obs,
          row.posted,row.entry,?_⟩
        rw [List.map_cons,List.take_succ_cons,principal,List.flatMap_cons,source]
        exact FundingJournal.append paid.funding.journal row.earlier

theorem inside {a t : State n} {w : Store} {f : Frame} {b : Bundle} {codec : Codec}
    {o : Observation n} {x : Call n} {posted : Batch n}
    (row : Row names c s db fs books ks os bs j r a t w f b codec o x)
    (run : DlmmSeries.Chain c s bs rs z) (cut : At bs i j k posted) :
    posted = batch x ∧ k ≤ x.inv.ops.length ∧
    book s.ledger ((principal bs).take i) = book a.ledger (x.inv.ops.take k) := by
  have eq := Option.some.inj (cut.row.symm.trans row.posted)
  subst posted
  have funds := FundingJournal.available.mp (DlmmSeries.endpoints run).2.2.2.enough
  rw [DlmmLegCut.localBook cut funds,← row.earlier.closed]
  exact ⟨rfl,cut.within,rfl⟩

end SoraSwap.DlmmLegHistory
