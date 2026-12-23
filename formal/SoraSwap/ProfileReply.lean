/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ProfileGuard
import SoraSwap.DecodedReply

/-! The upstream JSON gate combines request-specific credentials with
the Basic credentials of every registered account. It checks the full
pair tree before duplicate keys are collapsed for browser display. -/
namespace SoraSwap.ProfileReply

open Privacy (Bytes Tree)
open ResponseTokens (Auth Codecs Headers tokens)
open DecodedReply (Json gate pairTree wireGate)
open ProfileGuard
open SignerAccess (Binding)
open CurlRelease.Projection (codecs)
open ClientEcho (utf8)

variable {c : Codecs} {a : Auth} {hs : Headers} {payload : Tree} {ps : List Binding}
  {p : Binding} {ts us : List String} {body : String} {ct : Option String} {j : Json}

theorem subset (smaller : ∀ x ∈ us, x ∈ ts)
    (ok : gate ts body ct j = some false) : gate us body ct j = some false := by
  unfold gate at *
  rw [DecodedReply.iterative] at ok ⊢
  split at ok
  · contradiction
  · rename_i clear
    have clean : ∀ x ∈ ts, ¬ DecodedReply.Contains body x ∧ ¬ DecodedReply.Contains (ct.getD "") x := by
      simpa [List.any_eq_false] using clear
    split
    · rename_i bad
      obtain ⟨x,h,hit⟩ := List.any_eq_true.mp bad
      simp [clean x (smaller x h)] at hit
    · split
      · rfl
      · rename_i nonempty
        split at ok
        · rename_i empty
          simp only [List.isEmpty_iff] at empty nonempty
          apply False.elim
          apply nonempty
          exact List.eq_nil_iff_forall_not_mem.mpr (fun x mem => by simpa [empty] using smaller x mem)
        · simp only [Option.some.injEq,DecodedReply.hit,List.any_eq_false] at ok ⊢
          intro text present bad
          obtain ⟨token,member,hit⟩ := List.any_eq_true.mp bad
          exact ok text present (List.any_eq_true.mpr ⟨token,smaller _ member,hit⟩)

theorem narrow (smaller : ∀ x ∈ us, x ∈ ts)
    (ok : wireGate ts body ct j = some false) : wireGate us body ct j = some false := by
  rw [DecodedReply.stages] at ok ⊢
  exact ⟨subset smaller ok.1,fun word h => ok.2 word (smaller _ h)⟩

def words (c : Codecs) (ps : List Binding) (a : Auth) (hs : Headers) (payload : Tree) :=
  tokens c a hs payload ++ ((logins ps a).filter (fun pair => some pair != a)).flatMap
    (fun pair => tokens c (some pair) [] .empty)

def fields (body : String) (ct : Option String) :=
  [Field.json (utf8 body),Field.plain (utf8 (ct.getD ""))]

def accept (c : Codecs) (ps : List Binding) (a : Auth) (hs : Headers) (payload : Tree)
    (body : String) (ct : Option String) (j : Json) :=
  decide (wireGate (words (codecs c) ps a hs payload) body ct (pairTree j) = some false) &&
    (fields body ct).all (publicField c ps a)

theorem accepted : accept c ps a hs payload body ct j = true ↔
    wireGate (words (codecs c) ps a hs payload) body ct (pairTree j) = some false ∧
    ∀ field ∈ fields body ct, publicField c ps a field = true := by
  simp [accept]

theorem active (ok : accept c ps a hs payload body ct j = true) :
    wireGate (tokens (codecs c) a hs payload) body ct (pairTree j) = some false :=
  narrow (fun _ h => List.mem_append_left _ h) (accepted.mp ok).1

theorem protected_fields (ok : accept c ps a hs payload body ct j = true) (mem : p ∈ ps) :
    Safe c p (.json (utf8 body)) ∧ Safe c p (.plain (utf8 (ct.getD ""))) := by
  have all := (accepted.mp ok).2
  exact ⟨protected_profile (all _ (by simp [fields])) mem,
    protected_profile (all _ (by simp [fields])) mem⟩

variable {pair : Login} {token seed text : String} {matched : Option String} {space : Char → Bool}

theorem registered (ok : accept c ps a hs payload body ct j = true)
    (login : pair ∈ logins ps a) :
    wireGate (tokens (codecs c) (some pair) [] .empty) body ct (pairTree j) = some false := by
  apply narrow _ (accepted.mp ok).1
  intro word hit
  by_cases same : some pair = a
  · apply List.mem_append_left
    obtain ⟨ne,x,src,form⟩ := (ResponseTokens.tokens_iff ..).mp hit
    have bit := (ResponseTokens.seeds_iff ..).mpr src
    simp [ResponseTokens.seeds,ResponseTokens.headerSeeds,ResponseTokens.signingSeeds,
      ResponseTokens.visit] at bit
    refine (ResponseTokens.tokens_iff ..).mpr ⟨ne,x,(ResponseTokens.seeds_iff ..).mp ?_,form⟩
    simp [ResponseTokens.seeds,← same,bit]
  · exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨pair,List.mem_filter.mpr ⟨login,by simpa using same⟩,hit⟩)

theorem selected_request (ok : accept c ps a hs payload body ct j = true)
    (src : ResponseTokens.Origin (codecs c) a hs payload seed)
    (form : token ∈ ResponseTokens.forms (codecs c) seed) (ne : token ≠ "") :
    DecodedReply.Protected body ct j token :=
  (DecodedReply.wire_iff (fun _ => Iff.rfl)).mp (active ok) seed src token form ne

theorem password_echo {user pass : String} (ok : accept c ps a hs payload body ct j = true)
    (mem : p ∈ ps) (auth : p.basic = some (user,pass))
    (form : token ∈ ResponseTokens.forms (codecs c) pass) (ne : token ≠ "") :
    DecodedReply.Protected body ct j token := by
  have checkedPair := registered ok (login_iff.mpr (.inr ⟨p,mem,auth⟩))
  exact (DecodedReply.wire_iff (fun _ => Iff.rfl)).mp checkedPair pass
    (.inl ⟨user,pass,rfl,.inl rfl⟩) token form ne

theorem browser (ok : accept c ps a hs payload body ct j = true)
    (login : pair ∈ logins ps a)
    (fallback : ∀ code, matched = some code → DecodedReply.Contains body code)
    (found : text ∈ DecodedReply.selected space (DecodedReply.collapse j) matched)
    (src : ResponseTokens.Origin (codecs c) (some pair) [] .empty seed)
    (form : token ∈ ResponseTokens.forms (codecs c) seed) (ne : token ≠ "") :
    ¬ DecodedReply.Contains text token :=
  DecodedReply.wire_selected (fun _ => Iff.rfl) (registered ok login) fallback found src form ne

theorem standalone {status : Nat} (ok : accept c ps a hs payload body ct j = true) (mem : p ∈ ps) :
    let reply : SignerWire.Reply := ⟨status,utf8 body,ct.map utf8⟩
    SignerWire.release c p.secret reply = some reply := by
  have good := (accepted.mp ok).2
  refine SignerWire.released.mpr ⟨?_,?_,rfl⟩
  · exact wire (Bool.and_eq_true_iff.mp (good (.json (utf8 body)) (by simp [fields]))).1 mem
      (by simp [layers])
  · have mime := wire (Bool.and_eq_true_iff.mp
      (good (.plain (utf8 (ct.getD ""))) (by simp [fields]))).1 mem
      (raw := utf8 (ct.getD "")) (by simp [layers])
    cases ct <;> exact mime

theorem set_iff (same : ∀ x, x ∈ ts ↔ x ∈ us) :
    wireGate ts body ct j = some false ↔ wireGate us body ct j = some false :=
  ⟨narrow (fun x => (same x).mpr),narrow (fun x => (same x).mp)⟩

theorem registered_set {qs : List Binding}
    (same : ∀ pair, pair ∈ logins ps a ↔ pair ∈ logins qs a) :
    token ∈ words c ps a hs payload ↔ token ∈ words c qs a hs payload := by
  simp only [words,List.mem_append,List.mem_flatMap,List.mem_filter,same]

theorem resolve_iff {r : Registry} {env : String} :
    accept c (resolve r env :: members r) a hs payload body ct j =
      accept c (members r) a hs payload body ct j := by
  rw [Bool.eq_iff_iff,accepted,accepted]
  simp only [resolution]
  exact and_congr (set_iff fun _ => registered_set fun _ => resolved_logins) Iff.rfl

end SoraSwap.ProfileReply
