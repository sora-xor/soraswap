/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeSeedHistory
import SoraSwap.CodeSeedLink
import SoraSwap.CodeSeedAdmin

/-! Relate access registry entries to the host checks for all nine methods.
A grant for an outer sale does not imply a nested AssetOps grant. -/
namespace SoraSwap.CodeSeedGate
open CodePolicy (Loaded)
open CodeSeedBlocks (Action owner)
open AssetAccess (Entry Role)
open CodeSeedAdmin (Store Host Request)
open SeedPosted (Manager State)
open CodeImage (File)
open CodeSeedRuntime (execute)

variable {n : Nat} {α : Type} {files : List Loaded} {entries : List Entry}
  {image : Loaded} {dir : CodeTargets.Directory}

def selected (entries : List Entry) (m : Action) :=
  (entries.filter fun e => e.name == owner ++ "." ++ m.name).map fun e => (e.mutable,e.role)

def access : Action → Bool × Role
  | .initSeed => (false,.initializer)
  | .permission | .pause => (true,.admin)
  | .seed => (true,.assetOps)
  | _ => (false,.anyone)

theorem registry (h : CodeSeedImage.Bundle files entries) (m : Action) :
    selected entries m = [access m] := by
  cases m <;> exact h.roles _

theorem roots (h : CodeSeedImage.Checked image) :
    CodeImage.Complete image.file ⟨"seed_liquidity",2196,17⟩ ∧
    CodeImage.Complete image.file ⟨"set_nested_transfer_permission",3236,16⟩ ∧
    CodeImage.Complete image.file ⟨"set_paused",3628,0⟩ ∧
    CodeImage.Complete image.file ⟨"hajimari",536,0⟩ :=
  ⟨h.declared .seed,h.declared .permission,h.declared .pause,h.declared .initSeed⟩

def authorize (entries : List Entry) (m : Action) (permit : Role → Bool) :=
  match selected entries m with
  | [(_,role)] => permit role
  | _ => false

def management (file : File) (entries : List Entry) (s : Store n)
    (h : Host n α) (q : Request α) (permit : Role → Bool) :=
  let m := match q with
    | .pause _ => Action.pause
    | .permission .. => .permission
  CodeSeedAdmin.run file s {h with admin := authorize entries m permit} q

theorem admin (bundle : CodeSeedImage.Bundle files entries) (ok : CodeSeedImage.Checked image)
    (s : Store n) (h : Host n α) (q : Request α) (permit : Role → Bool) :
    management image.file entries s h q permit =
      some (CodeSeedAdmin.expected s {h with admin := permit .admin} q) := by
  cases q <;> simp only [management,CodeSeedAdmin.exactCall ok,authorize,registry bundle,access]

def invoke (file : File) (entries : List Entry) (c : Manager n) (s : State n)
    (sender : Fin n) (now u w : Nat) (left right : List (Ledger.Op n))
    (auth : Ledger.Admit n) (permit : Fin n → Role → Bool) :=
  if authorize entries .seed (permit sender) then
    execute file c s sender now u w left right auth
  else none

theorem gated (bundle : CodeSeedImage.Bundle files entries) (file : File) (c : Manager n)
    (s : State n) (sender : Fin n) (now u w : Nat) (left right : List (Ledger.Op n))
    (auth : Ledger.Admit n) (permit : Fin n → Role → Bool) :
    invoke file entries c s sender now u w left right auth permit =
      if permit sender .assetOps then execute file c s sender now u w left right auth else none := by
  simp only [invoke,authorize,registry bundle,access]

def Consistent (c : Manager n) (s : State n) (store : Store n) :=
  store.initialized = true ∧ store.paused = c.paused ∧
  store.config.factory = c.allowedFactory ∧ store.config.executor = c.executor ∧
  store.config.base = c.base ∧ store.config.quote = c.quote ∧
  store.totals = s.totals ∧ store.slot = s.slot

def applyOutput (store : Store n) (o : CodeSeedRuntime.Output n) :=
  {store with totals := o.totals,slot := o.slot}

theorem written {c : Manager n} {s v : State n} {store : Store n}
    {u w : Nat} {m : Liquidity.Terms} (before : Consistent c s store) (mint : SeedPosted.Mint c s v u w m) :
    let update := applyOutput store (CodeSeedRuntime.receipt c s v.slot u w m)
    Consistent c v update ∧
    CodeSeedAdmin.storage update = (CodeSeedAdmin.storage store).take 9 ++
      [(18,13,.integer (store.totals.count+1)),(21,20,.quantity (store.totals.base+u)),
       (22,20,.quantity (store.totals.quote+w)),(23,20,.quantity (store.totals.shares+m.minted)),
       (24,13,.integer v.slot)] := by
  obtain ⟨init,paused,factory,exec,base,quote,totals,_⟩ := before
  exact ⟨⟨init,paused,factory,exec,base,quote,mint.counters.symm,rfl⟩,by rw [totals]; rfl⟩

end SoraSwap.CodeSeedGate
