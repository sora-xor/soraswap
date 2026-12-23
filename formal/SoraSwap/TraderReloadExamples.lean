/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.TraderReload

/-!
A synthetic shared tab, stale reminders after a failed removal and
a successful retry. The compact codec covers this fixture alone.
-/
namespace SoraSwap.TraderReloadExamples

open StorageHistory (Scope Row pack matching)
open TraderReload
open Privacy.Source (sessionKey)

def alice : Scope := ⟨"dev","chain-a","https://one.invalid","alice"⟩
def bob : Scope := {alice with authority := "bob"}
def labels := ["Buy Quote","Sell Quote"]
def hash := String.ofList (List.replicate 64 'b')
def zero := String.ofList (List.replicate 64 '0')

def item (s : Scope) (name h : String) : Row :=
  (s.key,[("hash",h),("label",name),("startedAtMs","12"),("note","discarded"),
    ("request","private fixture"),("outcome","Applied")])
def stamp (s : Scope) (time : String) : Row :=
  (s.key,[("label","Sell Quote"),("startedAtMs",time)])

def rows := [item alice "unknown" hash,stamp bob "8640000000000000",stamp alice "12",
  item alice "Buy Quote" zero,stamp bob "0",item alice "unknown" hash]

def expected : List Row :=
  [rowOf (alice,.hashed "Trade" hash),stamp alice "12",
   rowOf (alice,.hashed "Trade" hash),stamp bob "8640000000000000"]

theorem grouped :
    pack (load labels rows) = expected ∧
    matching bob (pack (load labels rows)) = [stamp bob "8640000000000000"] ∧
    pack (load labels expected) = expected := by
  decide +kernel

theorem controls :
    admit labels (item alice "Buy Quote" zero) = none ∧
    admit labels (item alice "Buy Quote" (String.ofList (List.replicate 64 'A'))) = none ∧
    admit labels (item alice "Buy Quote" (hash ++ "a")) = none ∧
    admit labels (stamp alice "0") = none ∧
    admit labels (stamp alice "1.5") = none ∧
    admit labels (stamp alice "8640000000000001") = none ∧
    admit labels (item alice "unknown" hash) = some (alice,.hashed "Trade" hash) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> rfl

def reminder (hidden : String) : Privacy.Receipt :=
  ⟨alice.read,fun field => match field with
    | "label" => "Sell Quote"
    | "startedAtMs" => "12"
    | _ => hidden,false,false⟩

def visits (hidden : String) : List Visit :=
  [⟨alice,true,[.save [reminder hidden]]⟩,
   ⟨alice,false,[.clear alice]⟩,
   ⟨alice,true,[.clear alice]⟩,
   ⟨alice,true,[]⟩]

def empty : StorageFailures.Observation := ⟨fun _ => none,[]⟩

def config : Config where
  labels := labels
  lower := String.toLower
  console := fun _ => ""
  encode := fun xs => if xs = [stamp alice "12"] then "one" else "other"
  decode := fun text => if text = "one" then [stamp alice "12"] else []
  policy := fun past op => !(past.log.length == 1 && op == (.tab sessionKey,none))

theorem hidden (cfg : Config) (first second : String) :
    history cfg empty (visits first) = history cfg empty (visits second) :=
  identical cfg _ ⟨rfl,rfl,⟨.save rfl,trivial⟩,
    rfl,rfl,⟨.clear _,trivial⟩,rfl,rfl,⟨.clear _,trivial⟩,rfl,rfl,trivial,trivial⟩

/-- An unreadable slot gives no reminders on the second visit. The
    failed clear still permits the saved reminder to reappear on the
    third. Successful removal then empties the fourth session. -/
theorem retry :
    let result := history config empty (visits "local detail")
    result.1.map (fun b => pack b.sessions) = [[],[],[stamp alice "12"],[]] ∧
    result.2.log.map StorageFailures.Attempt.accepted =
      [true,false,true,true,true,true,true,true,true] ∧
    result.2.store (.tab sessionKey) = none := by
  decide +kernel

end SoraSwap.TraderReloadExamples
