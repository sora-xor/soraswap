/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Completion

/-! Synthetic marker paths, scalar data, and ordinary tentative effects. -/
namespace SoraSwap.NativeC10CompletionExample
open NativeC10Completion
open NativeC10Lifecycle (Marker)

def install : Hook := ⟨"lc/a",.hajimari,42,.hajimari 1 42⟩
def upgrade : Hook := ⟨"lc/a",.kaizen,42,.kaizen 2 41 42⟩

def start (x : Hook) : World Bool :=
  ⟨fun k => if k = "lc/a" then x.expected else .hajimari 7 22,
    some 42,fun _ => some [5],true⟩

inductive Effect where
  | move
  | replace
  | revoke
  | reject

def host : Hooks Bool Effect where
  root := fun w => w.context
  durable := fun _ => true
  overlay := fun _ => none
  added := fun _ old current =>
    if old = 41 ∧ current = 42 then some [⟨"price",3⟩] else none
  wellTyped := fun ty bs => ty == 3 && bs == [5]
  effectAuth := fun w _ => w.context
  step := fun w action =>
    match action with
    | .move => some w
    | .replace => some {w with markers := fun _ => .kaizen 9 41 42}
    | .revoke => some {w with context := false}
    | .reject => none
  publish := fun _ => true

def installed : Markers := commit host install .success (start install) []

theorem noEffects : installed "lc/a" = .absent ∧ installed "lc/b" = .hajimari 7 22 := by
  decide +kernel

theorem once :
    (run host install .success {start install with markers := installed} []).isSome = false := by
  decide +kernel

theorem rejected :
    commit host install .returnedError (start install) [] "lc/a" = install.expected ∧
    commit host install .trap (start install) [.move] "lc/a" = install.expected ∧
    commit host install .noOp (start install) [] "lc/a" = install.expected ∧
    commit host install .success (start install) [.move,.reject] "lc/a" = install.expected ∧
    commit host install .success (start install) [.revoke] "lc/a" = install.expected := by
  decide +kernel

theorem tentative :
    commit host upgrade .success (start upgrade) [.move] "lc/a" = .absent ∧
    commit host upgrade .success (start upgrade) [.replace] "lc/a" = upgrade.expected ∧
    commit {host with publish := fun _ => false} upgrade .success (start upgrade) [.move]
      "lc/a" = upgrade.expected ∧
    commit {host with durable := fun _ => false} upgrade .success (start upgrade) []
      "lc/a" = upgrade.expected := by
  decide +kernel

theorem scalars :
    commit {host with overlay := fun _ => some none} upgrade .success (start upgrade) []
      "lc/a" = upgrade.expected ∧
    commit {host with overlay := fun _ => some (some [6])} upgrade .success (start upgrade) []
      "lc/a" = upgrade.expected ∧
    commit {host with overlay := fun _ => some (some [5])} upgrade .success
      {start upgrade with stored := fun _ => none} [] "lc/a" = .absent ∧
    commit {host with added := fun _ _ _ => none} upgrade .success (start upgrade) []
      "lc/a" = upgrade.expected := by
  decide +kernel

theorem malformed :
    commit host install .success {start install with markers := fun _ => .invalid} []
      "lc/a" = .invalid ∧
    commit host install .success {start install with active := some 41} [] "lc/a" = install.expected ∧
    commit host {install with kind := .kotoage} .success (start install) []
      "lc/a" = install.expected := by
  decide +kernel

end SoraSwap.NativeC10CompletionExample
