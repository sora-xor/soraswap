/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ExportEffects
import SoraSwap.LifeClock

/-! Bind the exact block cut, payloads and signatures, six complete
ordered table images, event originals, shared clock and grant paths.
The code and both headers use length-framed, full-width bytes. -/
namespace SoraSwap.ExportFields
open StateRoot (Bytes Word)
open ExportCodec (Codec adapt bytes nat pair bool word)
open ExportList (optional many)
open KeyedReceipt (Cut Pin)
open KeyedImage (Cell)
open LifeClock (Site Seed Trace Capture)

def pin : Codec Pin :=
  adapt (pair bytes (pair nat (pair word word)))
    (fun p => (p.network,p.height,p.header,p.schema))
    (fun (net,h,final,schema) => ⟨net,h,final,schema⟩) (fun _ => rfl)

def cut : Codec Cut :=
  adapt (pair pin (pair bool (pair word word)))
    (fun c => (c.pin,c.global,c.parent,c.result))
    (fun (p,g,a,b) => ⟨p,g,a,b⟩) (fun _ => rfl)

def row : Codec KeyedCoverage.Row :=
  adapt (pair nat (pair bytes (pair bytes nat)))
    (fun r => (r.transaction.index,r.transaction.payload,r.transaction.signature,r.output))
    (fun (i,p,s,j) => ⟨⟨i,p,s⟩,j⟩) (fun _ => rfl)

def transactions : Codec KeyedCoverage.Capture :=
  adapt (pair nat (pair nat (many row)))
    (fun t => (t.inputCount,t.outputCount,t.rows))
    (fun (i,j,rs) => ⟨i,j,rs⟩) (fun _ => rfl)

structure Tables where
  funds : List Cell
  definitions : List Cell
  closingFunds : List Cell
  closingDefinitions : List Cell
  tokens : List Cell
  closingTokens : List Cell

def cells : Codec (List Cell) := many (pair bytes bytes)

def tables : Codec Tables :=
  adapt (pair cells (pair cells (pair cells (pair cells (pair cells cells)))))
    (fun t => (t.funds,t.definitions,t.closingFunds,t.closingDefinitions,t.tokens,t.closingTokens))
    (fun (a,b,c,d,e,f) => ⟨a,b,c,d,e,f⟩) (fun _ => rfl)

def site : Codec Site :=
  adapt (pair nat bytes) (fun s => (s.host,s.key)) (fun (i,k) => ⟨i,k⟩) (fun _ => rfl)

def seed : Codec Seed :=
  adapt (pair nat (optional site)) (fun s => (s.ordinal,s.registration))
    (fun (n,r) => ⟨n,r⟩) (fun _ => rfl)

def trace : Codec Trace :=
  adapt (pair bytes (many seed)) (fun t => (t.identity,t.seeds))
    (fun (id,xs) => ⟨id,xs⟩) (fun _ => rfl)

def clock : Codec Capture :=
  adapt (pair word (many trace)) (fun b => (b.header,b.traces))
    (fun (h,ts) => ⟨h,ts⟩) (fun _ => rfl)

structure Frame where
  address : Bytes
  subject : Bytes
  caller : Bytes
  code : Word
  revision : Nat
  entry : Bytes
  permission : Option Bytes
  deriving DecidableEq

abbrev Paths := List (List (List Frame))

def frame : Codec Frame :=
  adapt (pair bytes (pair bytes (pair bytes (pair word (pair nat (pair bytes (optional bytes)))))))
    (fun f => (f.address,f.subject,f.caller,f.code,f.revision,f.entry,f.permission))
    (fun (a,b,c,d,e,f,g) => ⟨a,b,c,d,e,f,g⟩) (fun _ => rfl)

def paths : Codec Paths := many (many (many frame))

theorem pathOnly {xs ys : Paths} : paths.put xs = paths.put ys ↔ xs = ys :=
  ExportCodec.unique _

theorem clockOnly {a b : Capture} {l r : Bytes}
    (eq : clock.put a ++ l = clock.put b ++ r) : a = b ∧ l = r :=
  ExportCodec.injective _ eq

end SoraSwap.ExportFields
