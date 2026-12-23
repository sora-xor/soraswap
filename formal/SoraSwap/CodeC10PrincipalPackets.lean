/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeC10PrincipalLedger
import SoraSwap.CodeC10DlmmPackets

/-!
Read all dereferenced principal arguments from the service cuts. Preserve
call order and repetitions. Registration flags and the transfer's null
scope are validated by the ABI check and do not point at envelopes.
-/
namespace SoraSwap.CodeC10PrincipalPackets
open CodeC10PrincipalTree (Visit Live)
open CodeC10PrincipalBatch (Policy Checked frame)
open CodeC10PrincipalFrame (fields inputs)
open CodeC10PrincipalValue (Context)
open CodeC10HostFrame (Request Value)
open CodeC10GuestConfidentiality (handles)
open CodeC10GuestQueue (Settings)
open CodeC10HostQueue (Origin)
open CodeC10Guest (State)
open CodeC10DeliveryPacket (state)
open CodeC10ArgumentBytes (envelope)
open CodeC10DlmmPackets (Field observed)
open SigningFiles (Bytes)

variable {n : Nat}

def values (r : Request n) : Option (List (Value n)) :=
  let asset := Value.asset r.op.asset
  match r.op.action with
  | .registerOnce => r.home.map fun d => [asset,.blob "SALE",.domain d]
  | .mint i q | .burn i q => some [.account i,asset,.amount q]
  | .transfer x y q => some [.account x,.account y,asset,.amount q]

def slots (a : Visit) := handles a.window.id a.window.regs

def fetch (a : Visit) (s : State) (i : Nat) :=
  envelope s.space.mem (a.event.regs i).toNat

def read (a : Visit) : Option (List Bytes) := do
  let s ← state a.guest a.event.cut
  (slots a).mapM (fetch a s)

inductive Spells (c : Context n) (a : Visit) (s : State) :
    List Nat → List (Value n) → List Bytes → Prop where
  | nil : Spells c a s [] [] []
  | cons {i v raw is vs rs} : Field c a s i v raw → Spells c a s is vs rs →
      Spells c a s (i::is) (v::vs) (raw::rs)

variable {c : Context n} {a : Visit} {m : Policy} {s : State} {r : Request n}
    {is : List Nat} {vs : List (Value n)} {row : List Bytes}

theorem exact (proof : Spells c a s is vs row) :
    is.mapM (fetch a s) = some row ∧ row.length = vs.length ∧ is.length = vs.length := by
  induction proof with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨got,count,slots⟩ := ih
    refine ⟨?_,by simp [count],by simp [slots]⟩
    rw [List.mapM_cons]
    exact Option.bind_eq_some_iff.mpr ⟨_,h.1,Option.bind_eq_some_iff.mpr ⟨_,got,rfl⟩⟩

theorem encoded (ok : fields c (frame a m s) a.window r) :
    ∃ vs row, values r = some vs ∧ Spells c a s (slots a) vs row := by
  obtain ⟨_,typed⟩ := ok
  unfold values slots
  cases kind : r.op.action <;> simp only [kind] at typed ⊢
  · obtain ⟨id,asset,name,_,_,d,home,domain⟩ := typed
    obtain ⟨_,x⟩ := observed asset
    obtain ⟨_,y⟩ := observed name
    obtain ⟨_,z⟩ := observed domain
    rw [id,home]
    exact ⟨_,_,rfl,.cons x (.cons y (.cons z .nil))⟩
  · obtain ⟨id,_,src,dst,asset,amount,global⟩ := typed
    obtain ⟨_,x⟩ := observed src
    obtain ⟨_,y⟩ := observed dst
    obtain ⟨_,z⟩ := observed asset
    obtain ⟨_,q⟩ := observed amount
    simp only [id,handles,global,↓reduceIte]
    exact ⟨_,_,rfl,.cons x (.cons y (.cons z (.cons q .nil)))⟩
  all_goals
    obtain ⟨id,_,actor,asset,amount⟩ := typed
    obtain ⟨_,x⟩ := observed actor
    obtain ⟨_,y⟩ := observed asset
    obtain ⟨_,z⟩ := observed amount
    rw [id]
    exact ⟨_,_,rfl,.cons x (.cons y (.cons z .nil))⟩

variable {us : List Visit} {ms : List Policy} {os : List Origin} {ds : List (Settings n)}
    {rs : List (Request n)} {rows : List (List Bytes)}

structure Captured (c : Context n) (us : List Visit) (ms : List Policy)
    (rs : List (Request n)) (rows : List (List Bytes)) : Prop where
  all : us.mapM read = some rows
  requests : rows.length = rs.length
  visits : rows.length = us.length
  indexed : ∀ (i : Nat) r, rs[i]? = some r →
    ∃ a m s vs row, us[i]? = some a ∧ ms[i]? = some m ∧ rows[i]? = some row ∧ Live a ∧
      state a.guest a.event.cut = some s ∧ inputs (frame a m s) a.window ∧
      fields c (frame a m s) a.window r ∧ values r = some vs ∧
      read a = some row ∧ Spells c a s (slots a) vs row

theorem complete (checked : Checked c us ms os ds rs) : ∃ rows, Captured c us ms rs rows := by
  induction checked with
  | nil => exact ⟨[],rfl,rfl,rfl,by simp⟩
  | @cons a m o us ms os ds r rs s live atCut safe typed _ ih =>
    obtain ⟨rows,got,requests,visits,each⟩ := ih
    obtain ⟨vs,row,meaning,proof⟩ := encoded typed
    have head : read a = some row := Option.bind_eq_some_iff.mpr ⟨s,atCut,(exact proof).1⟩
    refine ⟨row::rows,?_,by simp [requests],by simp [visits],?_⟩
    · rw [List.mapM_cons]
      exact Option.bind_eq_some_iff.mpr ⟨_,head,Option.bind_eq_some_iff.mpr ⟨_,got,rfl⟩⟩
    · intro i req hit
      cases i with
      | zero =>
        cases Option.some.inj hit
        exact ⟨a,m,s,vs,row,rfl,rfl,rfl,live,atCut,safe,typed,meaning,head,proof⟩
      | succ i => exact each i req hit

theorem captured (checked : Checked c us ms os ds rs) (pass : us.mapM read = some rows) :
    Captured c us ms rs rows := by
  obtain ⟨_,proof⟩ := complete checked
  cases Option.some.inj (proof.all.symm.trans pass)
  exact proof

end SoraSwap.CodeC10PrincipalPackets
