/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Intervals
import SoraSwap.CodeC10DeliveryOutput

/-! Collect the protected representations once from the signed call
and completed children. Check every possible starting point in a
combined native and guest response. -/
namespace SoraSwap.CodeC10IntervalOutput
open CodeC10Intervals (starts)
open CodeC10ArgumentOutput (clear patterns representations Field)
open CodeC10DeliveryOutput (Internal needles)
open CodeC10DeliverySchema (plan)
open CodeC10DeliveryPacket (collect Completed)
open CodeC10GuestCalls (Invocation)
open CodeC10GuestTree (Tree)
open CodeC10GuestDisclosure (contents)
open CodeC10GuestSequence (Part Located)
open CodeC10Exposure (Run)
open CodeC10HostFrame (Word)
open SigningFiles (Bytes)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open MultiSigner (events)
open IdSyntax (Profile)
open AssetIntent (Ticket)
open CurlRelease (Reading)

def gather (p : Profile) : Nat → List Tree → Option (List Bytes)
  | _,[] => some []
  | 0,_::_ => none
  | fuel+1,.node j children :: rest => do
    let ks ← plan j.source.name
    let xs ← collect p j ks
    let sub ← gather p fuel children
    let tail ← gather p fuel rest
    return xs ++ sub ++ tail

def absent (ns : List Bytes) (bs : Bytes) :=
  ∀ needle ∈ ns, ¬List.IsInfix needle bs ∧ ¬List.IsInfix needle (OutputEscapes.decode bs)

def Hidden (ns : List Bytes) (raw : Bytes) :=
  ∀ needle ∈ ns, ∀ bs, List.IsInfix bs raw → ∀ view part,
    Reading bs view → List.IsInfix part view → ¬List.IsInfix needle part

variable {p : Profile} {d : UInt16} {c : Codecs} {k : Credentials} {raw : Bytes}
    {j u : Invocation} {ts : List Tree} {fuel : Nat} {ns xs : List Bytes}

theorem prefixes : clear ns raw = true ↔ ∀ bs, List.IsPrefix bs raw → absent ns bs := by
  constructor
  · exact fun h _ cut _ hit => CodeC10ArgumentOutput.excludes h hit cut
  · intro h
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    exact fun n mem => decide_eq_true (h _ (List.take_prefix i raw) n mem)

theorem hidden : starts (clear ns) raw = true ↔ Hidden ns raw := by
  rw [CodeC10Intervals.fragments (P := absent ns) (fun _ => prefixes)]
  constructor
  · intro h n mem bs cut _ _ seen part
    exact CodeC10Intervals.excludes (h bs cut n mem) seen part
  · intro h bs cut n mem
    exact ⟨h n mem bs cut bs bs .literal (by simp),
      h n mem bs cut _ _ .decoded (by simp)⟩

theorem child (collected : gather p fuel ts = some xs) (mem : Internal u ts) :
    ∃ ks rows, plan u.source.name = some ks ∧ collect p u ks = some rows ∧
      Completed p u ks rows ∧ ∀ w ∈ rows, w ∈ xs := by
  induction mem generalizing fuel xs with
  | here =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at collected
      obtain ⟨ks,h,rows,hit,_,_,_,_,rfl⟩ := collected
      exact ⟨ks,rows,h,hit,CodeC10DeliveryPacket.completed hit,
        fun _ ok => List.mem_append_left _ (List.mem_append_left _ ok)⟩
  | nested _ ih | later _ ih =>
    cases fuel with
    | zero => contradiction
    | succ f =>
      simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq] at collected
      obtain ⟨_,_,_,_,_,sub,_,tail,rfl⟩ := collected
      first
      | obtain ⟨t,rows,h,hit,done,all⟩ := ih sub
        exact ⟨t,rows,h,hit,done,fun _ ok =>
          List.mem_append_left _ (List.mem_append_right _ (all _ ok))⟩
      | obtain ⟨t,rows,h,hit,done,all⟩ := ih tail
        exact ⟨t,rows,h,hit,done,fun _ ok => List.mem_append_right _ (all _ ok)⟩

theorem subset {more : List Bytes} (ok : Hidden ns raw)
    (sub : ∀ w ∈ more, w ∈ ns) : Hidden more raw :=
  fun w hit => ok w (sub w hit)

theorem earlier (ok : Hidden ns raw) : clear ns raw = true := by
  have hit := List.all_eq_true.mp (hidden.mpr ok) 0 (List.mem_range.mpr (by omega))
  exact hit

theorem tree (collected : gather p fuel ts = some xs)
    (ok : Hidden (xs.flatMap (needles p d c)) raw) :
    CodeC10DeliveryOutput.tree p d c raw fuel ts = true := by
  induction fuel generalizing ts xs with
  | zero => cases ts <;> first | rfl | contradiction
  | succ f ih =>
    cases ts with
    | nil => rfl
    | cons t ts =>
      cases t with
      | node u sub =>
        simp only [gather,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
          Option.some.injEq] at collected
        obtain ⟨ks,h,rows,hit,_,left,_,right,rfl⟩ := collected
        rw [CodeC10DeliveryOutput.tree,CodeC10DeliveryOutput.scan,h,Option.any_some,hit,
          Option.any_some,Bool.and_eq_true,Bool.and_eq_true]
        rw [List.flatMap_append,List.flatMap_append] at ok
        exact ⟨⟨earlier (subset ok fun _ m => List.mem_append_left _ (List.mem_append_left _ m)),
          ih left (subset ok fun _ m => List.mem_append_left _ (List.mem_append_right _ m))⟩,
          ih right (subset ok fun _ m => List.mem_append_right _ m)⟩

variable {n : Nat} {r : Run n Word} {idle : List Nat} {texts keys : List String}
    {front back : Bytes} {t : Ticket}


/-- Resolve names from the posted request, independent of any unrelated
guest bytes. The argument receipt ties these values to installed memory. -/
def signed (r : Run n Word) := do
  let [b] := PostedHistory.posted r.s r.xs | none
  let (key,req) ← b.tag
  let tag ← WriterBody.restore r.d.users key req
  let vs ← AssetValues.decode tag.args tag.signature.params
  return (tag,vs)

theorem restored {vs : AssetValues.Values}
    (loaded : CodeC10ArgumentOutput.read p d j r = some (t,vs))
    (typed : AssetValues.decode t.args t.signature.params = some vs) :
    signed r = some (t,vs) := by
  unfold CodeC10ArgumentOutput.read at loaded
  cases one : PostedHistory.posted r.s r.xs with
  | nil => rw [one] at loaded; contradiction
  | cons b rest =>
    rw [one] at loaded
    cases rest with
    | cons => contradiction
    | nil =>
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
        Option.some.injEq,Prod.mk.injEq] at loaded
      obtain ⟨⟨key,req⟩,tag,_,hit,_,_,_,_,rfl,rfl⟩ := loaded
      simp [signed,one,tag,hit,typed]

theorem sameInputs {tag : Ticket} {vs : AssetValues.Values}
    (verified : CodeC10ArgumentOutput.Guarded p d j r t)
    (found : signed r = some (tag,vs)) :
    CodeC10ArgumentOutput.read p d j r = some (tag,vs) := by
  obtain ⟨_,lookup,typed,_⟩ := verified
  cases Option.some.inj (found.symm.trans (restored lookup typed))
  exact lookup

def release (p : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (ts : List Tree) (fuel : Nat) (c : Codecs) (k : Credentials)
    (idle : List Nat) (texts keys : List String) (front back : Bytes) : Option Bytes := do
  let (_,vs) ← signed r
  let fields ← patterns p d c vs keys
  let children ← gather p fuel ts
  let w ← j.done
  let raw := front ++ (contents w ++ back)
  guard (CodeC10Intervals.check c k (events r.xs) idle texts raw)
  guard (starts (clear (fields ++ children.flatMap (needles p d c))) raw)
  return raw

theorem accepted :
    release p d j r ts fuel c k idle texts keys front back = some raw ↔
    ∃ tag vs fields children w,
      signed r = some (tag,vs) ∧
      patterns p d c vs keys = some fields ∧ gather p fuel ts = some children ∧
      j.done = some w ∧ raw = front ++ (contents w ++ back) ∧
      CodeC10Intervals.check c k (events r.xs) idle texts raw = true ∧
      Hidden (fields ++ children.flatMap (needles p d c)) raw := by
  constructor
  · intro pass
    simp only [release,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
      Option.some.injEq] at pass
    obtain ⟨⟨tag,vs⟩,found,fields,named,children,got,w,done,_,safe,_,checked,rfl⟩ := pass
    simp [guard] at safe checked
    exact ⟨tag,vs,fields,children,w,found,named,got,done,rfl,safe,hidden.mp checked⟩
  · rintro ⟨tag,vs,fields,children,w,found,named,got,done,rfl,safe,checked⟩
    simp [release,found,named,got,done,safe,hidden.mpr checked,guard]

theorem sequence {w : CodeC10Region.Store}
    (done : j.done = some w) (eq : raw = front ++ (contents w ++ back))
    (safe : CodeC10Intervals.check c k (events r.xs) idle texts raw = true) :
    CodeC10GuestSequence.check c k (events r.xs) idle texts
      ([.read true front] ++ .guest j :: [.read true back]) = some raw := by
  rw [CodeC10GuestSequence.focus]
  refine CodeC10GuestDisclosure.accepted.mpr ⟨w,done,?_,?_,?_,?_⟩
  · exact (PrivateCoverage.scan_iff.mp (CodeC10Intervals.accepted.mp safe raw (by simp))).1
  · simp [CodeC10GuestDisclosure.joined,CodeC10GuestSequence.records,CodeC10GuestSequence.project]
  · intro bs cut
    exact (PrivateCoverage.scan_iff.mp (CodeC10Intervals.accepted.mp safe _ cut.isInfix)).2
  · simp [CodeC10GuestDisclosure.joined,CodeC10GuestSequence.records,CodeC10GuestSequence.project,
      CodeC10GuestDisclosure.stream,eq]

theorem previous (verified : CodeC10ArgumentOutput.Guarded p d j r t)
    (ok : release p d j r ts fuel c k idle texts keys front back = some raw) :
    CodeC10ArgumentOutput.release p d j r c k idle texts keys [.read true front]
      [.read true back] = some raw ∧
    CodeC10DeliveryOutput.release p d j r ts fuel c k idle texts keys [.read true front]
      [.read true back] = some raw ∧ Located j front.length raw := by
  obtain ⟨_,_,_,_,_,found,named,got,done,eq,safe,no⟩ := accepted.mp ok
  have checked := sequence (r := r) done eq safe
  have hit := earlier (subset no fun _ m => List.mem_append_left _ m)
  have walk := tree got (subset no fun _ m => List.mem_append_right _ m)
  have pass : CodeC10ArgumentOutput.release p d j r c k idle texts keys [.read true front]
      [.read true back] = some raw := by
    simp only [CodeC10ArgumentOutput.release,sameInputs verified found,named,Option.bind_eq_bind,
      Option.bind_some,checked,hit,guard,↓reduceIte]
    rfl
  refine ⟨pass,?_,?_⟩
  · simp [CodeC10DeliveryOutput.release,pass,walk,guard]
  · simpa [CodeC10GuestSequence.bytes,CodeC10GuestSequence.records,
      CodeC10GuestSequence.project,CodeC10GuestDisclosure.stream] using
      CodeC10GuestSequence.located checked

structure Protected (p : Profile) (d : UInt16) (j : Invocation) (r : Run n Word)
    (ts : List Tree) (t : Ticket) (c : Codecs) (k : Credentials)
    (idle : List Nat) (texts keys : List String) (front back raw : Bytes) : Prop where
  exact : ∃ w, j.done = some w ∧ raw = front ++ (contents w ++ back)
  located : Located j front.length raw
  credentials : PrivateCoverage.Complete c k (events r.xs) idle texts
  intervals : ∀ bs, List.IsInfix bs raw →
    CodeC10Intervals.check c k (events r.xs) idle texts bs = true ∧
    CodeC10Slices.Safe c (events r.xs) idle texts bs
  arguments : ∃ vs, CodeC10ArgumentOutput.read p d j r = some (t,vs) ∧
    AssetValues.decode t.args t.signature.params = some vs ∧
    ∀ key ∈ keys, ∃ v wire, Field p d j t vs key v wire ∧ Hidden (representations c v wire) raw
  children : ∀ u, Internal u ts → ∃ ks rows, plan u.source.name = some ks ∧
    collect p u ks = some rows ∧ Completed p u ks rows ∧
    ∀ w ∈ rows, Hidden (needles p d c w) raw

theorem protectedOutput (verified : CodeC10ArgumentOutput.Guarded p d j r t)
    (ok : release p d j r ts fuel c k idle texts keys front back = some raw) :
    Protected p d j r ts t c k idle texts keys front back raw := by
  obtain ⟨tag,vs,fields,children,w,found,named,got,done,eq,safe,no⟩ := accepted.mp ok
  obtain ⟨old,_,located⟩ := previous verified ok
  obtain ⟨vals,lookup,decode,proof⟩ := verified
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ((restored lookup decode).symm.trans found))
  refine ⟨⟨w,done,eq⟩,located,?_,?_,⟨_,lookup,decode,?_⟩,?_⟩
  · exact (PrivateCoverage.scan_iff.mp (CodeC10Intervals.accepted.mp safe raw (by simp))).1
  · exact fun _ cut => ⟨CodeC10Intervals.narrow safe cut,CodeC10Intervals.safe safe cut⟩
  · intro key hit
    obtain ⟨v,wire,field,_⟩ := (proof _ _ _ _ _ _ _ _ old).2.2 key hit
    obtain ⟨other,b,atKey,_,enc,covered⟩ := CodeC10ArgumentOutput.selected named hit
    cases Option.some.inj (atKey.symm.trans field.1)
    cases Option.some.inj (enc.symm.trans field.2.2.2.2.1.stored)
    exact ⟨_,_,field,subset no (fun _ mem => List.mem_append_left _ (covered _ mem))⟩
  · intro u hit
    obtain ⟨ks,results,chosen,collected,completed,all⟩ := child got hit
    refine ⟨ks,results,chosen,collected,completed,?_⟩
    intro v mem
    exact subset no (fun _ h => List.mem_append_right _
      (List.mem_flatMap.mpr ⟨v,all v mem,h⟩))

theorem missing (verified : CodeC10ArgumentOutput.Guarded p d j r t)
    {key : String} (hit : key ∈ keys) (unknown : t.args.lookup key = none) :
    release p d j r ts fuel c k idle texts keys front back = none := by
  cases result : release p d j r ts fuel c k idle texts keys front back with
  | none => rfl
  | some raw =>
    obtain ⟨_,_,_,h⟩ := (protectedOutput verified result).arguments
    obtain ⟨_,_,field,_⟩ := h _ hit
    exact False.elim (by cases unknown.symm.trans field.2.1)

theorem gather_eq {us : List Tree} (same : CodeC10GuestIsolation.Children ts us) :
    gather p fuel ts = gather p fuel us := by
  induction same generalizing fuel with
  | nil => rfl
  | @cons a b _ _ _ _ h _ _ sub rest =>
    cases fuel with
    | zero => rfl
    | succ n =>
      have names : a.source.name = b.source.name := by cases h; rfl
      have packets : collect p a = collect p b :=
        funext fun _ => CodeC10DeliveryPacket.collection h
      simp only [gather,names,packets,sub,rest]

theorem isolated {us : List Tree} (same : CodeC10GuestIsolation.Same j u)
    (paired : CodeC10GuestIsolation.Children ts us) :
    release p d j r ts fuel c k idle texts keys front back =
      release p d u r us fuel c k idle texts keys front back := by
  simp only [release,gather_eq paired,(CodeC10GuestIsolation.outputs same).1]

end SoraSwap.CodeC10IntervalOutput
