/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ProfileGuard

/-! Both servers apply the combined credential scan to each complete
formatted record, before writing it to stdout or stderr. -/
namespace SoraSwap.ProfileRecords

open Privacy (Bytes)
open SignerAccess (Binding inventory views)
open ResponseTokens (Codecs)
open CurlRelease (Reading)
open CurlRelease.Projection (codecs)
open ClientEcho (utf8)
open SigningBoundary (Seed)

def allowed (c : Codecs) (ps : List Binding) (line : String) :=
  decide ((utf8 line).length ≤ ClientEcho.Projection.maximum) &&
    ps.all (fun p => (views line).all (FragmentGuard.check (codecs c) (inventory p)))

def write (c : Codecs) (ps : List Binding) (line : String) :=
  if allowed c ps line then some line else none

def startup (c : Codecs) (ps : List Binding) (message : String) :=
  write c ps (message ++ "\n")

variable {c : Codecs} {ps qs : List Binding} {p : Binding} {line msg out s : String}
    {raw part view : Bytes} {key : Seed}

theorem written : write c ps line = some out ↔
    (utf8 line).length ≤ ClientEcho.Projection.maximum ∧
    (∀ p ∈ ps, ∀ b ∈ views line, FragmentGuard.check (codecs c) (inventory p) b = true) ∧
    out = line := by
  unfold write
  have ok : allowed c ps line = true ↔
      (utf8 line).length ≤ ClientEcho.Projection.maximum ∧
      ∀ p ∈ ps, ∀ b ∈ views line, FragmentGuard.check (codecs c) (inventory p) b = true := by
    simp [allowed]
  split
  · rename_i guard
    obtain ⟨bound,all⟩ := ok.mp guard
    exact ⟨fun eq => ⟨bound,all,(Option.some.inj eq).symm⟩,fun h => congrArg some h.2.2.symm⟩
  · rename_i no
    exact ⟨fun h => (nomatch h),fun h => (no (ok.mpr ⟨h.1,h.2.1⟩)).elim⟩

theorem original (ok : write c ps line = some out) : SignerAccess.write c ps line = some out := by
  obtain ⟨len,all,rfl⟩ := written.mp ok
  exact SignerAccess.accepted.mpr ⟨len,fun p m b sel => FragmentGuard.original (all p m b sel),rfl⟩

theorem increasing (ok : write c qs line = some out) (more : ∀ b ∈ ps, b ∈ qs) :
    write c ps line = some out := by
  obtain ⟨len,all,rfl⟩ := written.mp ok
  exact written.mpr ⟨len,fun p m => all p (more p m),rfl⟩

theorem checked (ok : write c ps line = some out) (member : p ∈ ps) (field : raw ∈ views out) :
    FragmentGuard.check (codecs c) (inventory p) raw = true := by
  obtain ⟨_,all,rfl⟩ := written.mp ok
  exact all _ member _ field

theorem diagnostic (ok : startup c ps msg = some out) (member : p ∈ ps)
    (field : raw ∈ views out) :
    out = msg ++ "\n" ∧ ProfileGuard.Clean c (inventory p) (.plain raw) := by
  have guard := checked ok member field
  exact ⟨(written.mp ok).2.2,ProfileGuard.clean (by simp [ProfileGuard.inspect,ProfileGuard.layers,guard])⟩

theorem login (ok : write c ps line = some out) (member : p ∈ ps) {u pass : String}
    (auth : p.basic = some (u,pass)) (nonempty : pass ≠ "")
    (field : raw ∈ views out) (sub : List.IsInfix part raw) (reading : Reading part view) :
    ¬ List.IsInfix (utf8 pass) view := by
  have safe := FragmentGuard.protectedPart (checked ok member field) sub
  exact (safe.1.2 view reading).1 _ ⟨nonempty,pass,.password auth,.inl rfl⟩

theorem signer (ok : write c ps line = some out) (member : p ∈ ps)
    (source : p.secret = some s) (bound : SignerWire.Bound s key) (field : raw ∈ views out)
    (sub : List.IsInfix part raw) (reading : Reading part view) :
    PrincipalPrivacy.Hidden key view := by
  obtain ⟨t,norm,parsed⟩ := bound
  have mem : ClientEcho.Projection.signerKey s ∈
      ClientEcho.Projection.original (codecs c) (inventory p) := by
    simp [ClientEcho.Projection.original,inventory,source,norm]
  have sel : ClientEcho.Seed (codecs c) (inventory p) t := .normalized mem norm
  -- This fragment lemma takes an already parsed key. Its conclusion
  -- is independent of the derivation function and enrollment policy.
  exact PrincipalPrivacy.signer (a := ⟨id,c,inventory p,[],[]⟩) (checked ok member field)
    (PrivateCoverage.includes_iff.mpr ⟨t,sel,parsed⟩) sub reading

theorem startup_blocked {u pass : String} (member : p ∈ ps) (auth : p.basic = some (u,pass))
    (nonempty : pass ≠ "") (field : raw ∈ views (msg ++ "\n"))
    (sub : List.IsInfix part raw) (reading : Reading part view)
    (matchFound : List.IsInfix (utf8 pass) view) : startup c ps msg = none := by
  apply Option.eq_none_iff_forall_not_mem.mpr
  intro out ok
  obtain rfl := (written.mp ok).2.2
  exact login ok member auth nonempty field sub reading matchFound

end SoraSwap.ProfileRecords
