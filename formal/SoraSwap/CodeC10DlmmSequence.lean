/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10DlmmFills
import SoraSwap.CodeC10DlmmRoster
import SoraSwap.CodeC10DlmmWitness

/-! Match each ledger step with openings at the same boundaries
as its position evidence. Swaps also require both market openings. -/
namespace SoraSwap.CodeC10DlmmSequence
open StatePoint (Proof Store commitment)
open StateRoot (Word Bytes)
open StateCell (Codec)
open CodeC10DlmmLayout (Names)
open CodeC10DlmmBook (Bound check authenticated)
open CodeC10DlmmWitness (Frame Evidence History project privateBytes)
open CodeC10DlmmHolding (Linked)
open CodeC10DlmmFills (Filled filled)
open CodeC10IntervalOutput (Hidden hidden)
open LiquidityPosted (Manager State)
open DlmmReturn (Notice)
open DlmmVerify (Observation one)
open DlmmPayment (Paid)
open MultiSigner (Call)
open PostedHistory (batch)

structure Bundle where
  prior : List Proof
  after : List Proof
  earlier : List Proof
  later : List Proof

def Bundle.proofs (b : Bundle) := b.prior ++ b.after ++ b.earlier ++ b.later

def Trust (db : Store) (ps slots : List Proof) :=
  CodeC10Cells.Trust db ps ∧ CodeC10DlmmRoster.Trust db slots

def assumeRoots (db : Store) : List Frame → List Bundle → Prop
  | f :: fs,b :: bs => Trust db b.prior b.earlier ∧ Trust f.1 b.after b.later ∧
      assumeRoots f.1 fs bs
  | _,_ => True

variable {n : Nat} {c : Manager n} {s t z : State n} {db : Store} {names : Names}
    {fs : List Frame} {bs : List Bundle} {ks : List Codec} {os : List (Observation n)}
    {rs : List (Notice n)} {r : Notice n} {i : Nat}

def endpoint (k : Codec) (d : PostedHistory.Policy n) (c : Manager n) (s : State n)
    (names : Names) (root : Word) (ps slots : List Proof) :=
  check k d c s names root ps && CodeC10DlmmRoster.check k d c s root slots

def verify (names : Names) (c : Manager n) (s : State n) (root : Word) :
    List Evidence → List Bundle → List Codec → List (Observation n) → Bool
  | [],[],[],[] => true
  | f :: fs,b :: bs,k :: ks,o :: os =>
    (one c s o).any fun (t,_) =>
      endpoint k o.policy c s names root b.prior b.earlier &&
      endpoint k o.policy c t names f.1 b.after b.later &&
      verify names c t f.1 fs bs ks os
  | _,_,_,_ => false

def Opened (k : Codec) (o : Observation n) (c : Manager n) (s : State n)
    (names : Names) (db : Store) (ps slots : List Proof) :=
  Bound k o.policy c s names db ∧
  CodeC10DlmmRoster.Holders k o.policy c s db slots ∧
  ps.map Proof.path = CodeC10Cells.paths k c.pool.poolAddress (CodeC10DlmmBook.claims c s names) ∧
  (ps.map Proof.path).Nodup ∧ StateJournal.verified (commitment db) ps = true

structure Entry (names : Names) (c : Manager n) (s t : State n) (db : Store) (f : Frame)
    (b : Bundle) (k : Codec) (o : Observation n) (x : Call n) (r : Notice n) : Prop where
  source : o.posted = batch x
  computed : one c s o = some (t,r)
  paid : Paid o.policy c s t x r
  before : Opened k o c s names db b.prior b.earlier
  after : Opened k o c t names f.1 b.after b.later
  position : Linked k o.policy c s t x r db f.1 f.2
  swaps : Filled k c s t db f.1 r

structure Audited (names : Names) (c : Manager n) (s z : State n) (db : Store)
    (fs : List Frame) (bs : List Bundle) (ks : List Codec) (os : List (Observation n))
    (rs : List (Notice n)) : Prop where
  chain : History c s db fs ks os rs z
  size : bs.length = rs.length
  atBoundary : ∀ (i : Nat) r, rs[i]? = some r →
    ∃ a t w f b k o x, (db :: fs.map Prod.fst)[i]? = some w ∧ fs[i]? = some f ∧
      bs[i]? = some b ∧ ks[i]? = some k ∧ os[i]? = some o ∧
      DlmmVerify.scan c s (os.take i) = some (a,rs.take i) ∧
      DlmmVerify.scan c s (os.take (i+1)) = some (t,rs.take (i+1)) ∧
      Entry names c a t w f b k o x r

theorem Audited.indexed (run : Audited names c s z db fs bs ks os rs) :
    ∀ (i : Nat) r, rs[i]? = some r →
    ∃ a t w f b k o x, (db :: fs.map Prod.fst)[i]? = some w ∧ fs[i]? = some f ∧
      bs[i]? = some b ∧ ks[i]? = some k ∧ os[i]? = some o ∧ Entry names c a t w f b k o x r := by
  intro j row hit
  obtain ⟨a,l,w,f,b,k,o,x,prior,frame,book,codec,obs,_,_,entry⟩ := run.atBoundary j row hit
  exact ⟨a,l,w,f,b,k,o,x,prior,frame,book,codec,obs,entry⟩

theorem opened {k : Codec} {o : Observation n} {ps slots : List Proof}
    (ready : LiquidityPosted.Ready c s) (trust : Trust db ps slots)
    (valid : endpoint k o.policy c s names (commitment db) ps slots = true) :
    Opened k o c s names db ps slots := by
  obtain ⟨ok,run⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨bound,paths,unique⟩ := authenticated ready trust.1 ok
  exact ⟨bound,CodeC10DlmmRoster.authenticated ready trust.2 run,paths,unique,
    ((CodeC10Cells.accepted trust.1).mp (Bool.and_eq_true_iff.mp ok).2).2.1⟩

theorem audited (run : History c s db fs ks os rs z)
    (trust : assumeRoots db fs bs)
    (ok : verify names c s (commitment db) (fs.map project) bs ks os = true) :
    Audited names c s z db fs bs ks os rs := by
  induction run generalizing bs with
  | nil ready =>
    cases bs with
    | nil => exact ⟨.nil ready,rfl,by simp⟩
    | cons => contradiction
  | @cons s t z w f fs k ks o os r rs x head source paid tied tail ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      simp only [List.map_cons,verify,head,Option.any_some,Bool.and_eq_true,project] at ok
      obtain ⟨⟨first,last⟩,more⟩ := ok
      have pre := opened (o := o) paid.prior trust.1 first
      have post := opened (o := o) paid.after trust.2.1 last
      have rest := ih trust.2.2 more
      have entry : Entry names c s t w f b k o x r :=
        ⟨source,head,paid,pre,post,tied,filled paid pre.1 post.1⟩
      refine ⟨.cons head source paid tied tail,congrArg Nat.succ rest.size,?_⟩
      intro i y hit
      cases i with
      | zero =>
        cases Option.some.inj hit
        refine ⟨s,t,w,f,b,k,o,x,rfl,rfl,rfl,rfl,rfl,rfl,?_,entry⟩
        exact DlmmVerify.cons.mpr ⟨t,r,[],head,rfl,rfl⟩
      | succ i =>
        obtain ⟨a,u,w',f',b',k',o',x',prev,row,bundle,codec,obs,before,after,one⟩ :=
          rest.atBoundary i y hit
        exact ⟨a,u,w',f',b',k',o',x',prev,row,bundle,codec,obs,
          DlmmVerify.cons.mpr ⟨t,r,_,head,before,rfl⟩,
          DlmmVerify.cons.mpr ⟨t,r,_,head,after,rfl⟩,one⟩

theorem counts {root : Word} {es : List Evidence}
    (ok : verify names c s root es bs ks os = true) :
    es.length = bs.length ∧ ks.length = bs.length ∧ os.length = bs.length := by
  induction es generalizing bs ks os s root with
  | nil => cases bs <;> cases ks <;> cases os <;> first | contradiction | exact ⟨rfl,rfl,rfl⟩
  | cons e es ih =>
    cases bs <;> cases ks <;> cases os <;> try contradiction
    simp only [verify,Option.any_eq_true,Prod.exists,Bool.and_eq_true] at ok
    obtain ⟨_,_,_,_,more⟩ := ok
    obtain ⟨a,b,d⟩ := ih more
    simp [a,b,d]

def needles (b : Bundle) := b.proofs.flatMap privateBytes

def screen (bs : List Bundle) (out : Bytes) :=
  CodeC10Intervals.starts (CodeC10ArgumentOutput.clear (bs.flatMap needles)) out

def Private (bs : List Bundle) (out : Bytes) :=
  ∀ b ∈ bs, ∀ p ∈ b.proofs, Hidden (privateBytes p) out

theorem screened {out : Bytes} :
    screen bs out = true ↔ Private bs out := by
  unfold screen
  rw [hidden]
  constructor
  · intro ok b mem p seen
    exact CodeC10IntervalOutput.subset ok fun x hit =>
      List.mem_flatMap.mpr ⟨b,mem,List.mem_flatMap.mpr ⟨p,seen,hit⟩⟩
  · intro all x hit
    obtain ⟨b,mem,was⟩ := List.mem_flatMap.mp hit
    obtain ⟨p,seen,inside⟩ := List.mem_flatMap.mp was
    exact all b mem p seen x inside

end SoraSwap.CodeC10DlmmSequence
