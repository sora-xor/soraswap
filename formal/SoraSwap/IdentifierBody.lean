/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.Identifier
import SoraSwap.CompactField

/-! Identifier payloads under the selected Norito layouts. Domain names are nested strings, UUID octets are individually length-prefixed and accounts carry an eight-byte count. -/
namespace SoraSwap.IdentifierBody

open IdSyntax (Profile)
open Identifier (Id Kind Valid kind)
open NoritoChecksum (Bytes little)
open CompactField (pack split)
open ClientEcho (utf8)

def octets (bs : Bytes) : Bytes := bs.flatMap fun byte => [1,byte]

def strip : Bytes → Bytes
  | 1 :: x :: more => x :: strip more
  | _ => []

def body : Id → Bytes
  | .name s => pack (utf8 s)
  | .domain a b => pack (pack (utf8 a)) ++ pack (pack (utf8 b))
  | .asset bs => octets bs
  | .account bs => little 8 bs.length ++ bs

def string (bs : Bytes) := String.fromUTF8? ⟨(split bs).1.toArray⟩

def extract (bs : Bytes) : Kind → Option Id
  | .name => (string bs).map Id.name
  | .domain => do
    let fields := split bs
    let a ← string fields.1
    let b ← string (split fields.2).1
    return .domain a b
  | .asset => some (.asset (strip bs))
  | .account => some (.account (bs.drop 8))

variable {p : Profile} {x : Id} {a b : String}

theorem uuid (bs : Bytes) : strip (octets bs) = bs ∧ (octets bs).length = 2*bs.length := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    change strip (1 :: x :: octets xs) = x :: xs ∧
      (1 :: x :: octets xs).length = 2*(x :: xs).length
    rw [strip,ih.1,List.length_cons,List.length_cons,List.length_cons,ih.2]
    exact ⟨rfl,by omega⟩

theorem unpack {bs : Bytes} (ok : bs.length < 16384) : split (pack bs) = (bs,[]) := by
  simpa only [List.append_nil] using CompactField.separated ok []

theorem decoded (ok : (utf8 a).length < 16384) : string (pack (utf8 a)) = some a := by
  rw [string,unpack ok]
  simp [utf8,String.fromUTF8?]
  exact a.isValidUTF8

theorem labels (one : IdSyntax.Label p a) (two : IdSyntax.Label p b) :
    extract (body (.domain a b)) .domain = some (.domain a b) := by
  have first := one.2.1
  have last := two.2.1
  have len (s : String) (h : (utf8 s).length ≤ 63) : (pack (utf8 s)).length < 16384 :=
    Nat.lt_of_le_of_lt (CompactField.short _) (by omega)
  simp only [body,extract,CompactField.separated (len _ first),unpack (len _ last),
    decoded (a := a) (by omega),decoded (a := b) (by omega),Option.bind_eq_bind,
    Option.bind_some,pure]

theorem recovered (ok : Valid p x) : extract (body x) (kind x) = some x := by
  cases x with
  | name s =>
    have limit := (show IdSyntax.Name p s from ok).2.1
    rw [body,kind,extract,decoded (by omega)]; rfl
  | domain a b =>
    change IdSyntax.Label p a ∧ IdSyntax.Label p b at ok
    exact labels ok.1 ok.2
  | asset bs => rw [body,kind,extract,(uuid bs).1]
  | account bs => rw [body,kind,extract,List.drop_left' (NoritoChecksum.length ..)]

theorem bounds (ok : Valid p x) : (body x).length ≤ 257 := by
  cases x with
  | name s =>
    have limit := (show IdSyntax.Name p s from ok).2.1
    exact Nat.le_trans (CompactField.short _) (by omega)
  | domain a b =>
    change IdSyntax.Label p a ∧ IdSyntax.Label p b at ok
    have bound (s : String) (h : IdSyntax.Label p s) :
        (pack (pack (utf8 s))).length ≤ 65 := by
      have short := h.2.1
      have once := CompactField.short (utf8 s)
      have size {bs : Bytes} (small : bs.length < 128) : (pack bs).length = 1 + bs.length := by
        rw [pack,List.length_append,CompactField.size,ite_eq_left small]
      rw [size (by omega),size (by omega)]
      omega
    rw [body,List.length_append]
    exact Nat.le_trans (Nat.add_le_add (bound _ ok.1) (bound _ ok.2)) (by decide)
  | asset bs =>
    rw [body,(uuid bs).2,(show AssetAddress.uuid bs from ok).1]; decide
  | account bs =>
    rw [body,List.length_append,NoritoChecksum.length,(I105.bounds ok).1]; decide

end SoraSwap.IdentifierBody
