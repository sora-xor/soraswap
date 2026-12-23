/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Fixture
import NativeC10ControllerPrivacy

/-!
Connect the byte vectors exported by the native library to registered
receipt proofs. An accepted publisher must have signed the exact vector
at the index of the selected compiler image.
-/
namespace SoraSwap.NativeC10Archive
open CodeC10Policy (Loaded)
open SigningFiles (Bytes)
open NativeC10Manifest (Manifest)
open NativeC10Provenance (Seal)
open NativeC10Controller (History policy Evidence)
open NativeC10Publisher (trust)
open NativeC10Registry (Context)
open NativeC10Identity (Snapshot)
open NativeOwnerRules (Encoding)

structure Verified (files : List Loaded) (codes : List Nat) (tables : List CodeC10Selectors.Table)
    (messages : List Bytes) : Prop where
  registry : CodeC10Registry.Verified files codes
  count : messages.length = files.length
  every : ∀ j, j < files.length → ∃ msg, messages[j]? = some msg ∧
    NativeC10Fixture.Checked files codes tables j msg

variable {files : List Loaded} {codes : List Nat} {tables : List CodeC10Selectors.Table}
  {messages : List Bytes} {ctx : Context} {st : NativeC10Registry.State}
  {enc : Encoding} {hist : History} {snap : Snapshot} {space : UInt64} {f : Loaded} {a : Manifest}

theorem matched (checked : Verified files codes tables messages)
    (proof : Seal (policy enc hist) files ctx st snap space f a) :
    ∃ j : Nat, files[j]? = some f ∧ codes[j]? = some snap.code ∧ messages[j]? = some a.body.complete ∧
      Evidence hist ⟨space,snap.code⟩ a ∧
      ∀ id, hist.account ⟨space,snap.code⟩ = some id → ∀ name,
        enc.name id ≠ NativeC10Address.subject enc name := by
  obtain ⟨j,index⟩ := List.mem_iff_getElem?.mp proof.file
  have bound : j < files.length := by
    apply Nat.lt_of_not_ge
    intro notFound
    rw [List.getElem?_eq_none notFound] at index
    contradiction
  obtain ⟨message,entry,file,code,tab,atFile,atCode,_,digest,canonical⟩ := checked.every j bound
  cases Option.some.inj (atFile.symm.trans index)
  cases digest.symm.trans proof.key
  have encoded := (NativeC10Publisher.exact checked.registry).mp
    ((canonical message.length space _).mpr ⟨Nat.le_refl _,rfl⟩)
  obtain ⟨packet,other,identifier,framed,_,key,inside,hashed,derived⟩ := encoded.content
  have value : identifier = snap.code := (Option.some.inj key).symm
  rw [value] at hashed derived
  have eq := CodeC10Registry.unique checked.registry inside proof.file (hashed.trans proof.key.symm)
  subst other
  obtain ⟨_,_,_,_,published,_⟩ := proof.method
  obtain ⟨actual,bytes,_,built⟩ := published.payload
  have same := Option.some.inj ((NativeC10Projection.derived.mpr derived).symm.trans
    (NativeC10Projection.derived.mpr built))
  subst actual
  refine ⟨j,index,atCode,?_,NativeC10Controller.issuer proof⟩
  rw [entry,framed.exactBytes,bytes.exactBytes]

open NativeC10Provenance (Across Journal)
open NativeC10Registry (Capture)
open NativeC10Authority (Invocation path)

def SignedAt (hist : History) (files : List Loaded) (codes : List Nat) (messages : List Bytes)
    (enc : Encoding) (ctx : Context) (opening prior next : NativeC10Registry.State)
    (x : Snapshot) (file : Loaded) :=
  ∃ j : Nat, ∃ space, ∃ first before after : Manifest, files[j]? = some file ∧ codes[j]? = some x.code ∧
    messages[j]? = some first.body.complete ∧
    Seal (policy enc hist) files ctx opening x space file first ∧
    Seal (policy enc hist) files ctx prior x space file before ∧
    Seal (policy enc hist) files ctx next x space file after ∧
    first.body = before.body ∧ before.body = after.body ∧
    Evidence hist ⟨space,x.code⟩ first ∧ Evidence hist ⟨space,x.code⟩ before ∧
    Evidence hist ⟨space,x.code⟩ after

theorem signedAt {prior next} (checked : Verified files codes tables messages)
    (seen : Across (policy enc hist) files ctx st prior next snap f) :
    SignedAt hist files codes messages enc ctx st prior next snap f := by
  obtain ⟨d,initial,before,after,start,pre,post,left,right⟩ := seen
  obtain ⟨j,file,code,bytes,issued,_⟩ := matched checked start
  exact ⟨j,d,initial,before,after,file,code,bytes,start,pre,post,left,right,issued,
    (NativeC10Controller.issuer pre).1,(NativeC10Controller.issuer post).1⟩

variable {n : Nat} {states : Capture} {i : Invocation} {chain : UInt16}
  {scale : NativeScale.Layout n} {d : NativeC10Routing.Domains}
  {r : CodeC10Exposure.Run n CodeC10HostFrame.Word} {w : NativeProgram.Store}
  {tr : NativeC10Privacy.View n}

/-- Use the journal from NativeC10Provenance.accepted. Include every
parent of a nested writer, even when that parent moves no assets itself. -/
theorem journal (checked : Verified files codes tables messages)
    (receipt : Journal (policy enc hist) files codes ctx states i enc chain scale d w r tr)
    {pre row post} (atRow : MultiSigner.journal r.s r.xs = pre ++ row :: post) :
    ∃ event e prior c native u v parents leaf,
      r.calls[pre.length]? = some event ∧ tr.host.rows[pre.length]? = some e ∧
      NativeC10Backed.Backed files codes ctx states i enc chain scale d w r pre row post
        event e prior c native u v parents leaf ∧
      SignedAt hist files codes messages enc ctx (states 0 w) (states pre.length u)
        (states (pre.length+1) v) leaf event.image ∧
      ∀ left x right, path i e.origin = some (left ++ x :: right) →
        ∃ file, SignedAt hist files codes messages enc ctx (states 0 w) (states pre.length u)
          (states (pre.length+1) v) x file := by
  obtain ⟨event,e,prior,c,native,u,v,parents,leaf,call,host,backed,writer,frames⟩ :=
    receipt pre row post atRow
  refine ⟨event,e,prior,c,native,u,v,parents,leaf,call,host,backed,signedAt checked writer,?_⟩
  intro left x right found
  obtain ⟨file,frame⟩ := frames left x right found
  exact ⟨file,signedAt checked frame⟩

end SoraSwap.NativeC10Archive
