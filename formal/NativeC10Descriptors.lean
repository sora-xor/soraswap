/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Envelope
import NativeC10Manifest

/-!
Read the exact C10 signing projection independently of the executable
table. Preserve the rest of each signed record in the envelope. Only the
instance-scoped profile used by these contracts is accepted.
-/
namespace SoraSwap.NativeC10Descriptors
open NoritoChecksum (Bytes little)
open NativeC10Compact (pack fields Fits)
open NativeC10Values (string require hash sequence present)
open NativeC10Manifest (Fields Descriptor PermissionScope)
open CodeC10Selectors (Kind Authorization)
open NativeC10Envelope (Slots)
open ClientEcho (utf8)

def kind : Bytes → Option Kind
  | [0,0,0,0] => some .kotoage
  | [1,0,0,0] => some .view
  | [2,0,0,0] => some .hajimari
  | [3,0,0,0] => some .kaizen
  | _ => none

def tag : Kind → Bytes
  | .kotoage => [0,0,0,0]
  | .view => [1,0,0,0]
  | .hajimari => [2,0,0,0]
  | .kaizen => [3,0,0,0]

def authorization : Bytes → Option Authorization
  | [0,0,0,0] => some .anyone
  | 1::0::0::0::tail => do
    let name ← NativeC10Values.unpack tail
    return .permission (← string name)
  | [2,0,0,0] => some .runtimeLifecycle
  | _ => none

def rule : Authorization → Bytes
  | .anyone => [0,0,0,0]
  | .permission name => [1,0,0,0] ++ pack (pack (utf8 name))
  | .runtimeLifecycle => [2,0,0,0]

def permission (raw : Bytes) : Option (String × PermissionScope) := do
  let [name,[0,0,0,0]] ← NativeC10Compact.parse 2 raw | none
  return (← string name,.instanceOnly)

def entry (raw : Bytes) : Option Descriptor := do
  let [name,k,_,_,_,_,auth,_,_,_,_,_] ← NativeC10Compact.parse 12 raw | none
  return ⟨← string name,← kind k,← authorization auth⟩

def projection (s : Slots) : Option Fields := do
  let name ← string (← require s.name)
  let code ← hash s.code
  let abi ← hash s.abi
  let features ← NativeC10Values.number 8 s.features
  let perms ← (← sequence s.permissions).mapM permission
  let rows ← (← sequence (← require s.entries)).mapM entry
  return ⟨name,some code,some abi,some features,perms,some rows⟩

variable {bs : Bytes} {k : Kind} {a : Authorization} {d : Descriptor}

theorem tagged (hit : kind bs = some k) : bs = tag k := by
  unfold kind at hit
  split at hit <;> cases hit <;> rfl

theorem policy (hit : authorization bs = some a) : bs = rule a := by
  unfold authorization at hit
  split at hit
  · cases hit; rfl
  · obtain ⟨name,ok,h⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨s,found,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    rw [← (NativeC10Values.unpacked.mp ok).2,← (NativeC10Values.text.mp found).2]
    rfl
  · cases hit; rfl
  · contradiction

theorem localGrant {pair : String × PermissionScope} (hit : permission bs = some pair) :
    pair.2 = .instanceOnly ∧ bs = fields [pack (utf8 pair.1),[0,0,0,0]] := by
  obtain ⟨xs,found,h⟩ := Option.bind_eq_some_iff.mp hit
  split at h
  · obtain ⟨s,read,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    rw [← (NativeC10Compact.exact.mp found).2.2,← (NativeC10Values.text.mp read).2]
    exact ⟨rfl,rfl⟩
  · contradiction

theorem signed (hit : entry bs = some d) :
    ∃ params arguments output result reads writes complete skipped triggers,
    bs = fields [pack (utf8 d.name),tag d.kind,params,arguments,output,result,rule d.auth,
      reads,writes,complete,skipped,triggers] := by
  obtain ⟨xs,found,h⟩ := Option.bind_eq_some_iff.mp hit
  split at h
  · obtain ⟨name,read,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨kind,typed,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨auth,check,eq⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj eq
    rw [← (NativeC10Compact.exact.mp found).2.2,← (NativeC10Values.text.mp read).2,
      tagged typed,policy check]
    exact ⟨_,_,_,_,_,_,_,_,_,rfl⟩
  · contradiction

/-- Keep each occurrence, including duplicate entries and repeated names,
at its exact offset in the vector. -/
theorem occurrence {α : Type} {decode : Bytes → Option α}
    {raw : List Bytes} {pre post : List α} {x : α}
    (ok : raw.mapM decode = some (pre ++ x :: post)) :
    ∃ left data right, raw = left ++ data :: right ∧ left.length = pre.length ∧
      decode data = some x ∧ right.mapM decode = some post := by
  induction pre generalizing raw with
  | nil =>
    cases raw with
    | nil => simp at ok
    | cons b xs =>
      simp only [List.mapM_cons,List.nil_append,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,List.cons.injEq] at ok
      obtain ⟨_,h,_,tail,rfl,rfl⟩ := ok
      exact ⟨[],b,xs,rfl,rfl,h,tail⟩
  | cons y ys ih =>
    cases raw with
    | nil => simp at ok
    | cons b xs =>
      simp only [List.mapM_cons,List.cons_append,Option.bind_eq_bind,Option.bind_eq_some_iff,
        Option.pure_def,Option.some.injEq,List.cons.injEq] at ok
      obtain ⟨_,_,_,tail,rfl,rfl⟩ := ok
      obtain ⟨left,row,right,eq,len,hit,rest⟩ := ih tail
      exact ⟨b::left,row,right,by rw [eq]; rfl,by simp [len],hit,rest⟩

structure Projected (s : Slots) (f : Fields) : Prop where
  name : s.name = present (pack (utf8 f.name))
  code : ∃ n, f.code = some n ∧ n < 256^32 ∧ s.code = present (little 32 n)
  abi : ∃ n, f.abi = some n ∧ n < 256^32 ∧ s.abi = present (little 32 n)
  features : ∃ n, f.features = some n ∧ n < 256^8 ∧ s.features = present (little 8 n)
  permissions : ∃ ps, sequence s.permissions = some ps ∧ ps.mapM permission = some f.permissions
  methods : ∃ data rs rows, require s.entries = some data ∧ sequence data = some rs ∧
    rs.mapM entry = some rows ∧ f.entries = some rows

theorem projected {s : Slots} {f : Fields} (ok : projection s = some f) : Projected s f := by
  simp only [projection,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at ok
  obtain ⟨buf,unbox,name,read,code,id,abi,version,features,bits,ps,items,decls,grants,body,
    contained,rs,rows,methods,entries,eq⟩ := ok
  cases Option.some.inj eq
  have a := (NativeC10Values.digest.mp id).1
  have b := (NativeC10Values.digest.mp version).1
  have c := (NativeC10Values.numeric (by decide : 8 < 256^8)).mp bits
  exact ⟨by rw [← (NativeC10Values.required.mp unbox).2,← (NativeC10Values.text.mp read).2],
    ⟨code,rfl,a.1,a.2.symm⟩,⟨abi,rfl,b.1,b.2.symm⟩,⟨features,rfl,c.1,c.2.symm⟩,
    ⟨ps,items,grants⟩,⟨body,rs,methods,contained,rows,entries,rfl⟩⟩

end SoraSwap.NativeC10Descriptors
