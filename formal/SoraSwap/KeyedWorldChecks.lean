/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.KeyedRows

/-! Private synthetic originals only. The companion Rust test computes
the same two roots with KeyedStateTreeV1 and verifies the same pages. -/
namespace SoraSwap.KeyedWorldChecks
open KeyedWorld (World Row Position root)
open StateRoot (Bytes Word)
open KeyedImage (storage encode Extract)
open KeyedRank (Proof)
open KeyedRange (Item Boundary Range)
open KeyedPages (Page)
open StateJournal (Event)

set_option maxRecDepth 32768
set_option maxHeartbeats 20000000

def schema : Word := ⟨List.replicate 32 23,by simp⟩
def a := encode storage ([97],[1,2,3])
def b := encode storage ([98],[])
def c := encode storage ([99],[])
def single : World := some (.leaf a)
def both : World := some (.node 259 (.leaf a) (.leaf b))
def left : Proof := ⟨some a.opening,[⟨259,b.opening.summary⟩]⟩
def right : Proof := ⟨some b.opening,[⟨259,a.opening.summary⟩]⟩
def first : Page := ⟨some b.pos.key,⟨0,2,none,[⟨a,left⟩],some ⟨b.pos,right⟩⟩⟩
def last : Page := ⟨none,⟨1,2,some ⟨a.pos,left⟩,[⟨b,right⟩],none⟩⟩
def one : Extract := ⟨[⟨none,⟨0,1,none,[⟨a,⟨some a.opening,[]⟩⟩],none⟩⟩],[([97],[1,2,3])]⟩
def two : Extract := ⟨[first,last],[([97],[1,2,3]),([98],[])]⟩

theorem rust :
    ArgumentHash.hex (root schema single).val =
      "9ab3751fc78407a383788bd1103ca5e52f3bc84a38aa866aa4199bd12b8fefd3" ∧
    ArgumentHash.hex (root schema both).val =
      "41851caa6c5473cd4f7b73e9c62e6be27e772b32b798dc0c2f6908dc0fd01b07" := by
  decide +kernel

theorem insert :
    KeyedDelta.check schema (root schema single) (root schema both) storage one two
      [.get [98] none,.set [98] [],.get [98] (some [])] = true := by decide +kernel

theorem absent :
    KeyedPoint.verify schema (root schema both) c.pos none right = true ∧
    KeyedPoint.verify schema (root schema both) c.pos (some c.data) right = false ∧
    KeyedPoint.verify schema (root schema single) c.pos none right = false := by decide +kernel

theorem truncated :
    KeyedPages.check schema (root schema both) storage.table [] [first] = false ∧
    KeyedPages.check schema (root schema both) storage.table [] [last] = false ∧
    KeyedPages.check schema (root schema both) storage.table []
      [{first with upper := none}] = false := by decide +kernel

theorem wrong :
    KeyedDelta.matchesAt one two [] = false ∧
    KeyedDelta.matchesAt one one [.set [98] []] = false ∧
    KeyedDelta.matchesAt two one [.delete [98]] = true ∧
    KeyedDelta.matchesAt two one [.delete [97]] = false ∧
    KeyedDelta.matchesAt two two [.set [97] [0],.set [97] [1,2,3]] = true := by decide +kernel

def cut : KeyedReceipt.Cut :=
  ⟨⟨List.replicate 32 4,5,schema,schema⟩,true,root schema single,root schema both⟩

def bundle : KeyedRows.Bundle :=
  ⟨5,schema,schema,[⟨a.pos,some a.data,left⟩,⟨c.pos,none,right⟩]⟩

theorem selected :
    KeyedRows.check cut (fun _ => true) [a.pos,c.pos] bundle = true ∧
    KeyedRows.check cut (fun _ => false) [a.pos,c.pos] bundle = false ∧
    KeyedRows.check cut (fun _ => true) [c.pos,a.pos] bundle = false ∧
    KeyedRows.check cut (fun _ => true) [a.pos] bundle = false ∧
    KeyedRows.check cut (fun _ => true) [a.pos,c.pos] {bundle with height := 6} = false ∧
    KeyedRows.check {cut with global := false} (fun _ => true) [a.pos,c.pos] bundle = false := by
  decide +kernel

end SoraSwap.KeyedWorldChecks
