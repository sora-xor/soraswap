/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ManifestReceipt

/-!
One argument per quoted flag in the trader API publication script.
Assume faithful zsh strings, path expansion, UTF-8 argv and subcommand
dispatch. Other flag values may contain spaces, equals signs and text
resembling a flag. Only key selection is interpreted here.
-/
namespace SoraSwap.ManifestArgs

open ManifestCustody (Session Ready captures stage)
open ManifestSigning (Tools Job Post submit)
open ManifestReceipt (Output attempt waiting waitForPin)
open SigningFiles (Bytes)

structure Public where
  manifest : String
  torii : String
  network : String
  discriminant : String
  plan : String
  authority : String
  summary : String
  response : String

abbrev Flag := String × String

def flags (p : Public) (path : String) : List Flag :=
  [("--manifest",p.manifest),("--torii-url",p.torii),("--network-id",p.network),
   ("--network-prefix",p.discriminant),("--chunk-plan",p.plan),("--authority",p.authority),
   ("--private-key-file",path),("--summary-out",p.summary),("--response-out",p.response)]

def encode (f : Flag) := f.1 ++ "=" ++ f.2

def argv (p : Public) (path : String) := ["manifest","submit"] ++ (flags p path).map encode

def split (arg : String) : Option Flag :=
  let key := arg.toList.takeWhile (· != '=')
  match arg.toList.drop key.length with
  | [] => none
  | _ :: value => some (String.ofList key,String.ofList value)

def parse : List String → Option (List Flag)
  | "manifest" :: "submit" :: fields => fields.mapM split
  | _ => none

def allowed (resolve : String → String) (path : String) :=
  !path.isEmpty && path.startsWith "/" && resolve path == path

def collect (resolve : String → String) (paths : List String) (f : Flag) :=
  if f.1 == "--private-key" || f.1 == "--api-token" then none
  else if f.1 == "--private-key-file" then
    if allowed resolve f.2 then some (paths ++ [f.2]) else none
  else some paths

def scanner (resolve : String → String) (args : List String) :=
  (parse args).bind fun fs => fs.foldlM (collect resolve) []

inductive Selection where
  | unset | file (path : String) | inlineKey

def select (state : Selection) (f : Flag) : Option Selection :=
  if f.1 == "--private-key-file" then
    match state with
    | .inlineKey => none
    | _ => some (.file f.2)
  else if f.1 == "--private-key" then
    match state with
    | .file _ => none
    | _ => some .inlineKey
  else some state

def publisher (args : List String) : Option String := do
  let fields ← parse args
  let .file path ← fields.foldlM select .unset | none
  return path

theorem decode (f : Flag) (clean : ∀ c ∈ f.1.toList, c ≠ '=') : split (encode f) = some f := by
  have ok : ∀ c ∈ f.1.toList, (c != '=') = true := by simpa using clean
  have eq : (encode f).toList = f.1.toList ++ '=' :: f.2.toList := by
    rw [encode,String.toList_append,String.toList_append,List.append_assoc]; rfl
  simp [split,eq,List.takeWhile_append_of_pos ok]

variable {resolve : String → String} {path : String} {p : Public}

theorem decode_all (fs : List Flag) (clean : ∀ f ∈ fs, ∀ c ∈ f.1.toList, c ≠ '=') :
    (fs.map encode).mapM split = some fs := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    rw [List.forall_mem_cons] at clean
    simp [List.mapM_cons,decode f clean.1,ih clean.2]

theorem parsed (p : Public) (path : String) : parse (argv p path) = some (flags p path) := by
  change ((flags p path).map encode).mapM split = _
  apply decode_all
  intro f hf
  simp only [flags,List.mem_cons,List.not_mem_nil,or_false] at hf
  suffices h : '=' ∉ f.1.toList by rintro _ mem rfl; exact h mem
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> dsimp only <;> decide

theorem selected (p : Public) (path : String) :
    publisher (argv p path) = some path := by
  rw [publisher,parsed]
  rfl

theorem collected (p : Public) (path : String) (resolve : String → String) :
    scanner resolve (argv p path) =
      if allowed resolve path then some [path] else none := by
  rw [scanner,parsed]
  change ((if allowed resolve path then some [path] else none).bind fun files =>
    (flags p path |>.drop 7).foldlM (collect resolve) files) = _
  cases h : allowed resolve path <;> rfl

def launch (resolve : String → String) (args : List String) : Option (String × List String) := do
  let paths ← scanner resolve args
  let path ← publisher args
  return (path,paths)

theorem launch_iff {chosen : String} {files : List String} :
    launch resolve (argv p path) = some (chosen,files) ↔
    path ≠ "" ∧ path.startsWith "/" = true ∧ resolve path = path ∧
      chosen = path ∧ files = [path] := by
  simp [launch,collected,selected,allowed]
  split <;> grind

/-- A read at each consumer is separate. The caller must connect both
    reads to the staged object. Equality of path strings alone is weaker. -/
def calls (resolve : String → String) (args : List String)
    (first next : String → Option Bytes) (t : Tools) (j : Job) (q : ManifestFees.Quote)
    (o : Output) : Option (Option Post × Bool) := do
  let (path,[scan]) ← launch resolve args | none
  return ((first path).bind (fun raw => submit t j raw q),waitForPin o (next scan))

theorem handoff {s : Session} {xs : List FileCustody.Action}
    {first next : String → Option Bytes} (allowedPath : allowed resolve path = true)
    (one : first path = (captures s (stage s xs)).1)
    (two : next path = (captures s (stage s xs)).2)
    (p : Public) (t : Tools) (j : Job) (q : ManifestFees.Quote) (o : Output) :
    calls resolve (argv p path) first next t j q o =
      some (attempt s xs t j q,waiting s xs o) := by
  simp [calls,launch,collected,allowedPath,selected,one,two,attempt,waiting]

theorem confirmed {a : KeyCustody.Staged} {k : SigningBoundary.Seed}
    {pubFd scanFd cleanupFd : Nat} {t : Tools} {j : Job} {q : ManifestFees.Quote}
    {o : Output} {post : Post} {first next : String → Option Bytes}
    (stored : KeyCustody.Stored k a)
    (ready : Ready (ManifestReceipt.session a pubFd scanFd cleanupFd) a.key a.file a.events)
    (one : first path = some (KeyContinuity.written a.file))
    (two : next path = some (KeyContinuity.written a.file))
    (observed : calls resolve (argv p path) first next t j q o = some (some post,true)) :
    allowed resolve path = true ∧ ManifestReceipt.Linked t j q post k a o := by
  have ok : allowed resolve path = true := by
    apply Classical.byContradiction
    intro bad
    simp [calls,launch,collected,bad] at observed
  have same := ManifestCustody.same_bytes ready
  rw [handoff ok (one.trans (congrArg Prod.fst same).symm)
    (two.trans (congrArg Prod.snd same).symm)] at observed
  obtain ⟨sent,waited⟩ := Prod.mk.inj (Option.some.inj observed)
  exact ⟨ok,ManifestReceipt.linked stored ready sent waited⟩

end SoraSwap.ManifestArgs
