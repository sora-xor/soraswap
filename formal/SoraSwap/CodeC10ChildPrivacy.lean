/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10ChildTree

/-! Replacement of stale bytes at a dispatch. Child hosts, registers,
address resolution and limits are fixed. The new memory may vary in the
ranges overwritten by the loader and the protected result and stack. -/
namespace SoraSwap.CodeC10ChildPrivacy
open CodeC10ArgumentHeap (Output Cursor)
open CodeC10ArgumentPrivacy (Agree Replaced)
open CodeC10ArgumentBrowser (Seed)
open CodeC10ArgumentStart (start results bank input memory)
open CodeC10ArgumentWords (outside independent)
open CodeC10ChildCapture (Tape Typed)
open CodeC10ChildInstall (appendFlag install accepted placed)
open CodeC10ChildLaunch (enter launch Registry)
open CodeC10ChildSchema (plan)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestHistory (Occurrence)
open CodeC10GuestIsolation (Same)
open CodeC10Region (Memory)
open CodeC10FrameAccess (floor)

variable {o z : Output} {c : Cursor} {t : Tape} {count : Nat} {m n : Memory}

theorem changed (a : install c m t count = some o) (b : install c n t count = some z)
    (words : z.words = o.words) (same : start z = start o)
    {i : Nat} (hit : Replaced o t.rows i) : memory o i = memory z i := by
  rcases hit with table | ⟨j,raw,w,get,key,lo,hi⟩
  · rw [memory,memory,same,words]
    exact independent _ _ _ _ _ table.1 table.2
  obtain ⟨x,num,rfl⟩ := Option.map_eq_some_iff.mp (by
    simpa only [Tape.rows,List.getElem?_map] using get :
      t.numbers[j]?.map NumericFrame.envelope = some raw)
  obtain ⟨u,left,_,_,_,_,bytes⟩ := (placed a).point j x num
  obtain ⟨v,right,_,_,_,_,bytes'⟩ := (placed b).point j x num
  rw [words] at right
  cases Option.some.inj (left.symm.trans key)
  cases Option.some.inj (right.symm.trans key)
  have lt : i-w.toNat < (NumericFrame.envelope x).length := by omega
  have eq := (bytes _ lt).2.2.trans (bytes' _ lt).2.2.symm
  rwa [Nat.add_sub_of_le lo] at eq

theorem aligned (a : install c m t count = some o) (n : Memory) :
    ∃ z, install c n t count = some z ∧ z.words = o.words ∧ z.cursor = o.cursor ∧
      ∀ i, m i = n i → o.mem i = z.mem i := by
  obtain ⟨valid,out,go,rfl,fits⟩ := accepted.mp a
  obtain ⟨other,done,words,cursor,eq⟩ := CodeC10ArgumentHeap.replace go n
  refine ⟨appendFlag other t.flag,accepted.mpr ⟨valid,other,done,rfl,?_⟩,
    by simp only [appendFlag,words],cursor,eq⟩
  simpa only [CodeC10ArgumentStart.room,results,appendFlag,words,cursor] using fits

theorem paired (a : install c m t count = some o) (agree : Agree o count t.rows m n) :
    ∃ z, install c n t count = some z ∧ z.words = o.words ∧ z.cursor = o.cursor ∧
    ∀ i, i < floor → ¬(results o ≤ i ∧ i < results o + 8*count) → memory o i = memory z i := by
  obtain ⟨out,b,words,cursor,eq⟩ := aligned a n
  have same : start out = start o := by rw [start,start,words,cursor]
  refine ⟨out,b,words,cursor,?_⟩
  intro i lt notResult
  by_cases hit : Replaced o t.rows i
  · exact changed a b words same hit
  have gap : i < start o ∨ start o + 8*o.words.length ≤ i := by
    have no : ¬(start o ≤ i ∧ i < start o + 8*o.words.length) := fun h => hit (.inl h)
    omega
  rw [memory,memory,same,words,outside _ _ _ _ gap,outside _ _ _ _ gap]
  exact eq _ (agree i lt notResult hit)

variable {e : Seed} {j k : Invocation}

theorem inputs (a : install e.cursor e.mem t count = some o)
    (agree : Agree o count t.rows e.mem n) :
    ∃ z, install e.cursor n t count = some z ∧
      bank z count e.regs = bank o count e.regs ∧
      Same (input o count e.regs e.source e.ctx e.root e.steps)
        (input z count e.regs e.source e.ctx e.root e.steps) := by
  obtain ⟨out,b,words,cursor,same⟩ := paired a agree
  have regs : bank out count e.regs = bank o count e.regs := by
    unfold bank start results
    rw [words,cursor]
  refine ⟨out,b,regs,?_⟩
  rw [input,input,regs]
  apply Same.replace
  intro f init
  have p := placed a
  have h := CodeC10ArgumentStart.layout p.valid p.fits
  obtain ⟨r10,r11,r12,r13⟩ := CodeC10ArgumentStart.registers p.fits p.valid e.regs
  obtain ⟨_,d,_,_,_,_,_,args,res,lenA,lenR,_⟩ :=
    CodeC10Directory.sourced (CodeC10Guest.admitted init).1
  change ((bank o count e.regs) 11).toNat = d.args at lenA
  change ((bank o count e.regs) 13).toNat = d.results at lenR
  change CodeC10Region.table ((bank o count e.regs) 10).toNat d.args = some f.args at args
  change CodeC10Region.table ((bank o count e.regs) 12).toNat d.results = some f.results at res
  rw [r10,← lenA,r11] at args
  rw [r12,← lenR,r13] at res
  obtain ⟨beginArg,endArg,_,_,_,_⟩ := CodeC10Region.extent args
  obtain ⟨beginRes,endRes,_,_,_,_⟩ := CodeC10Region.extent res
  refine ⟨?_,?_⟩
  · intro i lt gap
    apply same i lt
    simp [CodeC10Region.inside] at gap
    omega
  · intro i hit
    simp [CodeC10Region.inside] at hit
    apply same
    · unfold floor; omega
    · omega

def Safe (e : Seed) (n : Memory) :=
  ∀ s d t o, plan e.source.name = some s →
    CodeC10Directory.lookup e.ctx.image.file (e.root.address/4) = some d →
    Typed s t → install e.cursor e.mem t d.results = some o → Agree o d.results t.rows e.mem n

theorem Safe.symm (safe : Safe e n) : Safe {e with mem := n} e.mem := by
  intro s d t o kind got typed a
  obtain ⟨z,b,words,cursor,_⟩ := aligned a e.mem
  have eq := safe s d t z kind got typed b
  simp only [Agree,Replaced,results,start,words,cursor] at eq ⊢
  exact fun i lt gap fresh => (eq i lt gap fresh).symm

theorem entered (ok : enter e count t = some k)
    (safe : ∀ o, install e.cursor e.mem t count = some o → Agree o count t.rows e.mem n) :
    ∃ l, enter {e with mem := n} count t = some l ∧ Same k l := by
  obtain ⟨_,budget,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨o,go,next⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨f,init,eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨z,b,regs,pair⟩ := inputs go (safe o go)
  refine ⟨_,?_,pair⟩
  exact Option.bind_eq_some_iff.mpr ⟨_,budget,Option.bind_eq_some_iff.mpr
    ⟨z,b,Option.bind_eq_some_iff.mpr ⟨f,by simpa only [input,regs] using init,rfl⟩⟩⟩

theorem launched {env : CodeC10ChildTree.Env} {v : Occurrence} {address : String}
    {other : Invocation} (parent : Same j other) (safe : Safe e n)
    (ok : launch env.files env.bundle env.table env.resolve j v address e = some k) :
    ∃ l, launch env.files env.bundle env.table env.resolve other v address {e with mem := n} =
      some l ∧ Same k l := by
  simp only [launch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq] at ok
  obtain ⟨u,g,c,pos,x,name,s,kind,d,found,t,request,child,go,y,auth,rfl⟩ := ok
  have source : e.source.name = c.site.name := by simpa [guard] using name
  obtain ⟨st,_,extract⟩ := Option.bind_eq_some_iff.mp request
  obtain ⟨_,_,captured⟩ := Option.bind_eq_some_iff.mp extract
  have typed := (CodeC10ChildCapture.exact captured).toTyped
  obtain ⟨l,ready,same⟩ := entered go (fun o => safe s d t o (source.symm ▸ kind) found typed)
  refine ⟨l,?_,same⟩
  rw [CodeC10ChildRequest.unchanged parent] at request
  have pos' : CodeC10ChildLaunch.site env.files env.table other v = some c := by
    cases parent; exact pos
  have auth' : CodeC10ChildLaunch.admits env.files env.bundle l =
      CodeC10ChildLaunch.admits env.files env.bundle child := by cases same; rfl
  simp only [launch,bind,pure,Option.bind_eq_some_iff,Option.some.injEq]
  exact ⟨u,g,c,pos',x,name,s,kind,d,found,t,request,l,ready,y,by rwa [auth'],rfl⟩

end SoraSwap.CodeC10ChildPrivacy
