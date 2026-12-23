/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10Pool
import SoraSwap.CodeC10GuestDisclosure

/-!
Connect the five reviewed public pool roots to the guest interpreter and
the offline readback check. The same caller, guest context and arguments
are used in both runs. Only the fresh stack and unused output cells may
vary. The disclosure check covers the whole supplied stream, including
prefixes that span the returned table and adjoining reads.
-/
namespace SoraSwap.CodeC10PoolKeys
open CodeC10Guest (Context setup execute result)
open CodeC10GuestPrivacy (Fresh observe)
open CodeC10GuestDisclosure (Reads check Returned)
open CodeC10Region (Memory)
open CodeC10ControlStep (Bank)
open CodeC10Image (Root subjects text)
open CodeC10Policy (Loaded)
open CodePoolTable (Method methods)
open CodePoolBundle (root)
open CodeC10Pool (Bundle declared scan)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)
open SignerTimeline (Event Population)
open SigningFiles (Bytes)
open CredentialBinding (Uses)

/-- The indexed population and extra private strings must be supplied
    by the caller. A missing credential, a prior exposure, or an
    interrupted read precludes a passing check. -/
structure Protected (c : Codecs) (keys : Credentials) {p : Population}
    (es : List (Event p)) (idle : List Nat) (texts : List String) (raw : Bytes) : Prop where
  covered : PrivateCoverage.Complete c keys es idle texts
  signer : ∀ bs, List.IsPrefix bs raw → ∀ i, Uses es i ∨ i ∈ idle →
    PrivateCoverage.Protected (p.secret i) bs ∧
      ∀ view part, CurlRelease.Reading bs view → List.IsInfix part view →
        ∀ word, SignerSpelling.Spelling (p.secret i) word → ¬ List.IsInfix word part
  privateText : ∀ bs, List.IsPrefix bs raw → ∀ t ∈ texts, ∀ s : String, s ≠ "" →
    (s = t ∨ s = c.jsonEscape t ∨ s = c.urlQuote t ∨ s = c.base64 t) →
    ¬ List.IsInfix (ClientEcho.utf8 s) bs ∧
      ¬ List.IsInfix (ClientEcho.utf8 s) (OutputEscapes.decode bs)

variable {ctx : Context} {r : Root} {bank : Bank} {m l : Memory}
  {p : Population} {es : List (Event p)} {keys : Credentials} {c : Codecs}
  {idle : List Nat} {texts : List String} {left right : Reads} {raw : Bytes} {fuel : Nat}

theorem protectedRead (pass : check c keys es idle texts left right
    (result ctx r bank m fuel) = some raw) : Protected c keys es idle texts raw := by
  obtain ⟨_,_,complete,_⟩ := CodeC10GuestDisclosure.accepted.mp pass
  exact ⟨complete, fun _ pre _ use => CodeC10GuestDisclosure.secrets pass pre use,
    fun _ pre _ mem _ nonempty form => CodeC10GuestDisclosure.privateText pass pre mem nonempty form⟩

theorem missing {i : Nat} (use : Uses es i ∨ i ∈ idle)
    (gap : PrivateCoverage.includes c keys (p.secret i) = false) :
    check c keys es idle texts left right (result ctx r bank m fuel) = none := by
  cases pass : check c keys es idle texts left right (result ctx r bank m fuel) with
  | none => rfl
  | some _ =>
    have found := PrivateCoverage.includes_iff.mpr ((protectedRead pass).covered.2.1 i use)
    simp [gap] at found

/-- Even when no output is admitted, the two runs have identical
    observable states at every fuel bound. On release, every returned
    byte comes from the final frame in both runs. -/
def Private (ctx : Context) (r : Root) :=
  ∀ {bank d m l}, setup ctx r bank = some d → Fresh d m l → ∀ fuel,
    (execute ctx r bank m fuel).map (observe ctx d) =
      (execute ctx r bank l fuel).map (observe ctx d) ∧
    ∀ {p : Population} {es : List (Event p)} {keys c idle texts left right},
      check c keys es idle texts left right (result ctx r bank m fuel) =
        check c keys es idle texts left right (result ctx r bank l fuel) ∧
      ∀ raw, check c keys es idle texts left right (result ctx r bank m fuel) = some raw →
        Returned ctx r bank m fuel left right raw ∧
        Returned ctx r bank l fuel left right raw ∧
        Protected c keys es idle texts raw

theorem privateRoot (entry : r ∈ ctx.image.directory) : Private ctx r := by
  intro bank d m l init same fuel
  refine ⟨CodeC10GuestPrivacy.hidden init same fuel,?_⟩
  intro p es keys c idle texts left right
  have eq := CodeC10GuestDisclosure.unchanged (es := es) (c := c) (k := keys)
    (idle := idle) (texts := texts) (left := left) (right := right) (n := fuel) init same
  refine ⟨eq,?_⟩
  intro raw pass
  exact ⟨CodeC10GuestDisclosure.returned entry pass,
    CodeC10GuestDisclosure.returned entry (eq.symm.trans pass),protectedRead pass⟩

def Secured (files : List Loaded) (roles : List AssetAccess.Entry) :=
  ∀ (ctx : Context), ctx.image ∈ files → ctx.image.file.owner = CodePoolABI.owner →
    ∀ method : Method, CodePoolBundle.access roles method ∧
      root method ∈ ctx.image.directory ∧
      (∀ id ∈ subjects, CodeC10Flow.Possible (text ctx.image.file) method.shape.root id ↔
        method.writer = true ∧ id = 0x2c) ∧ Private ctx (root method)

theorem secured {files : List Loaded} {roles : List AssetAccess.Entry}
    (pool : Bundle files roles)
    (names : files.all (scan fun x => methods.all (declared x)) = true) :
    Secured files roles := by
  intro ctx mem owner method
  have hit : methods.all (declared ctx.image) = true := by
    simpa only [scan,owner,bne_self_eq_false,Bool.false_or] using List.all_eq_true.mp names _ mem
  have named := List.all_eq_true.mp hit method (by cases method <;> decide)
  simp only [declared,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at named
  obtain ⟨⟨s,pc,mask⟩,entry,⟨a,b⟩,c⟩ := named
  change s = _ at a
  change pc = _ at b
  change mask = _ at c
  subst s pc mask
  exact ⟨pool.access method,entry,CodeC10Pool.principal (pool.all _ mem owner) method,privateRoot entry⟩

end SoraSwap.CodeC10PoolKeys
