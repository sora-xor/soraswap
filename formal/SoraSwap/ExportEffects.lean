/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExportList
import SoraSwap.QuantitySource

/-! Preserve original quantity, commitment and balance bytes. A missing
statement is distinct from an empty statement. Transfer, mint and burn
use separate tags with different fixed field orders. -/
namespace SoraSwap.ExportEffects
open StateRoot (Bytes)
open ExportCodec (Codec bytes nat pair adapt parse)
open ExportList (many optional)
open QuantityFact (Fact Grant Change Balance)
open QuantitySource (Entry Statement)

def balance : Codec (Balance Bytes) :=
  adapt (pair bytes (pair bytes bytes))
    (fun x => (x.id,x.prior,x.result)) (fun (k,p,q) => ⟨k,p,q⟩) (fun _ => rfl)

def supply := pair balance (pair bytes bytes)

def change : Codec (Change Bytes) where
  put
    | .transfer l r => 0 :: (pair balance balance).put (l,r)
    | .mint b p q => 1 :: supply.put (b,p,q)
    | .burn b p q => 2 :: supply.put (b,p,q)
  get
    | 0 :: xs => ((pair balance balance).get xs).map fun p =>
        (.transfer p.1.1 p.1.2,p.2)
    | 1 :: xs => (supply.get xs).map fun p => (.mint p.1.1 p.1.2.1 p.1.2.2,p.2)
    | 2 :: xs => (supply.get xs).map fun p => (.burn p.1.1 p.1.2.1 p.1.2.2,p.2)
    | _ => none
  inverse x bs := by cases x <;> simp [Codec.inverse]

def grant : Codec Grant :=
  adapt (pair bytes bytes) (fun g => (g.authority,g.context))
    (fun (actor,scope) => ⟨actor,scope⟩) (fun _ => rfl)

def effect : Codec (Fact Bytes) :=
  adapt (pair nat (pair grant (pair bytes (pair bytes (pair bytes change)))))
    (fun f => (f.ordinal,f.grant,f.definition,f.incarnation,f.amount,f.change))
    (fun (j,g,key,token,amount,op) => ⟨j,g,key,token,amount,op⟩) (fun _ => rfl)

def statement : Codec Statement :=
  adapt (pair nat (pair nat (pair bytes (pair bytes (pair bytes (many effect))))))
    (fun s => (s.index,s.roots.slot,s.roots.permissionRoot,s.roots.transactions,s.digest,s.effects))
    (fun (i,slot,root,tx,digest,items) => ⟨i,⟨slot,root,tx⟩,digest,items⟩) (fun _ => rfl)

def entry : Codec Entry :=
  adapt (pair nat (pair bytes (pair bytes (pair bytes (optional statement)))))
    (fun e => (e.index,e.identity,e.route.lane,e.route.dataspace,e.statement))
    (fun (i,id,lane,space,st) => ⟨i,id,⟨lane,space⟩,st⟩) (fun _ => rfl)

theorem entryOnly {xs ys : List Entry} :
    (many entry).put xs = (many entry).put ys ↔ xs = ys :=
  ExportCodec.unique _

theorem effectOnly {x y : Fact Bytes} {rest tail : Bytes}
    (same : effect.put x ++ rest = effect.put y ++ tail) :
    x = y ∧ rest = tail :=
  ExportCodec.injective _ same

theorem noSupplySwap (a b : Balance Bytes) (x y p q l r : Bytes) :
    change.put (.mint a x y) ++ l ≠ change.put (.burn b p q) ++ r := by
  intro same
  cases (ExportCodec.injective change same).1

end SoraSwap.ExportEffects
