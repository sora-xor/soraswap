/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeReferralRead
import SoraSwap.CodeReferralBatch

/-!
A fresh deployment supplies a nonnegative quantity and two *signed*
share rates. The host controls store admission, initialization only once
on fresh storage and the reward asset scale used by later calls. The
constructor never requests an asset transfer or changes member records.
-/
namespace SoraSwap.CodeReferralDeployment
open CodeReferralMachine (Cell Result Init Path)
open CodeReferralSelect (Frame base select setup unit)
open CodeReferralDecode (inspect actual writes packets)
open CodeReferralSpec (spec validate installed success)
open CodeReferralHistory (Attempt Funded)
open CodeReferralBatch (run)
open CodePolicy (Loaded)
open ReferralExecution (Config Registry valid initial Sound Ranked)

variable {n m : Nat}

structure Args (n : Nat) where
  asset : Ledger.Asset
  treasury : Fin n
  threshold : Nat
  direct : Int
  parent : Int

def Allowed (a : Args n) :=
  0 < a.threshold ∧ 0 ≤ a.direct ∧ a.direct ≤ 10000 ∧
  0 ≤ a.parent ∧ a.parent ≤ 10000 ∧ a.direct + a.parent = 10000

instance (a : Args n) : Decidable (Allowed a) := by unfold Allowed; infer_instance

def config (a : Args n) (digits : Option Nat) : Config n :=
  ⟨a.asset,a.treasury,a.threshold,a.direct.toNat,a.parent.toNat,unit digits⟩

inductive Stored (n : Nat) where
  | asset (id : Ledger.Asset)
  | account (who : Fin n)
  | quantity (q : Nat)
  | integer (v : Int)
  deriving DecidableEq

structure Host (n : Nat) where
  store : Nat → Stored n → Bool

def stores (a : Args n) : List (Nat × Stored n) :=
  [(3,.asset a.asset),(6,.account a.treasury),(21,.quantity a.threshold),
    (11,.integer a.direct),(27,.integer a.parent)]

def accepts (h : Host n) (a : Args n) :=
  (stores a).all fun item => h.store item.1 item.2

structure Installed (n m : Nat) where
  config : Config n
  state : Registry n m

/-- Initialization has no member input. A single unused name suffices
for the symbolic frame, independently of the eventual book size. -/
def constructor (a : Args n) : Frame n 1 :=
  {base none (config a none) (fun _ => ReferralExecution.blank) a.treasury 0 .init with
    directArg := a.direct, parentArg := a.parent}

/-- Demand the complete ordered constructor transcript before resolving
the five typed values. Use the signed arguments before any conversion. -/
def decode (f : Frame n m) (r : Result) : Option (Args n) :=
  if r = success (validate ++ installed) then
    some ⟨f.config.asset,f.config.treasury,f.config.threshold,f.directArg,f.parentArg⟩
  else none

def request (file : CodeImage.File) (a : Args n) :=
  (inspect file (constructor a)).bind (decode (constructor a))

def deploy (file : CodeImage.File) (digits : Option Nat) (h : Host n) (a : Args n)
    (l : Ledger.State n) (m : Nat) : Option (Installed n m) := do
  let args ← request file a
  if accepts h args then return ⟨config args digits,initial l m⟩ else none

variable {x : Loaded} {a : Args n} {h : Host n} {digits : Option Nat}
  {l : Ledger.State n} {d : Installed n m}

theorem validation (a : Args n) : setup (constructor a) = .valid ↔ Allowed a := by
  unfold setup Allowed
  repeat' split
  all_goals simp_all [constructor,base,config] <;> omega

theorem settings (good : Allowed a) (digits : Option Nat) :
    valid (config a digits) ∧ ((config a digits).direct : Int) = a.direct ∧
      ((config a digits).parent : Int) = a.parent := by
  have positive : 0 < unit digits := Nat.pow_pos (by decide)
  unfold Allowed at good
  simp only [valid,config]
  omega

theorem traced (ok : CodeReferralImage.Checked x) (a : Args n) :
    inspect x.file (constructor a) = some (spec (.init (setup (constructor a)))) := by
  rw [actual ok]; rfl

def code : Init → Nat
  | .zero => 1
  | .directLow | .directHigh => 2
  | .parentLow | .parentHigh => 3
  | .total => 4
  | .valid => 0

theorem effects (ok : CodeReferralImage.Checked x) (a : Args n) :
    ∃ r, inspect x.file (constructor a) = some r ∧ packets r.log = [] ∧
      if Allowed a then r.final = .returned [.raw 0] ∧
        writes r.log = [(.lit 3,.encoded 4 .asset),(.lit 6,.encoded 7 .treasury),
          (.lit 21,.encoded 18 .threshold),(.lit 11,.encoded 12 .direct),
          (.lit 27,.encoded 12 .upstream)]
      else r.final = .aborted 2 (code (setup (constructor a))) ∧ writes r.log = [] := by
  refine ⟨_,traced ok a,?_⟩
  cases path : setup (constructor a) <;>
    simp only [← validation,path,reduceCtorEq,ite_false,ite_true] <;> exact ⟨rfl,rfl,rfl⟩

theorem decoded (ok : CodeReferralImage.Checked x) (a : Args n) :
    request x.file a = if Allowed a then some a else none := by
  rw [request,traced ok,Option.bind_some]
  cases path : setup (constructor a) <;>
    simp only [← validation,path,reduceCtorEq,ite_false,ite_true] <;> rfl

theorem admitted (ok : CodeReferralImage.Checked x) :
    deploy x.file digits h a l m = some d ↔
      Allowed a ∧ accepts h a ∧ d = ⟨config a digits,initial l m⟩ := by
  by_cases good : Allowed a <;> cases seen : accepts h a <;>
    simp [deploy,decoded ok,good,seen]
  exact eq_comm

theorem started (ok : CodeReferralImage.Checked x)
    (ready : deploy x.file digits h a l m = some d) :
    valid d.config ∧ d.config.asset = a.asset ∧ d.config.treasury = a.treasury ∧
      d.config.threshold = a.threshold ∧ (d.config.direct : Int) = a.direct ∧
      (d.config.parent : Int) = a.parent ∧ d.config.tick = unit digits ∧
      d.state.ledger = l ∧ ∀ i, d.state.book i = ReferralExecution.blank := by
  obtain ⟨good,_,rfl⟩ := (admitted ok).mp ready
  obtain ⟨cfg,direct,parent⟩ := settings good digits
  exact ⟨cfg,rfl,rfl,rfl,direct,parent,rfl,rfl,fun _ => rfl⟩

def keyed : Cell → Bool
  | .key .. => true
  | _ => false

set_option maxRecDepth 32768 in
private theorem excludes (p : Path) (later : p.action ≠ .init) :
    (writes (spec p).log).all (fun row => keyed row.1) = true := by
  have all : CodeReferralSpec.paths.all (fun q => q.action == .init ||
      (writes (spec q).log).all (fun row => keyed row.1)) = true := by decide +kernel
  simpa [later] using List.all_eq_true.mp all p (CodeReferralSpec.exhaustive p)

theorem noEdit (ok : CodeReferralImage.Checked x) {f : Frame n m} {r : Result}
    (later : f.method ≠ .init) (seen : inspect x.file f = some r)
    {k v : Cell} (hit : (k,v) ∈ writes r.log) (slot : Nat) : k ≠ .lit slot := by
  rw [actual ok] at seen
  cases seen
  have all := excludes (select f) (by rw [CodeReferralSelect.entry]; exact later)
  have yes := List.all_eq_true.mp all _ hit
  intro eq
  subst k
  contradiction

def observed (file : CodeImage.File) (frames : List (Frame n m)) :=
  (frames.filterMap (inspect file)).flatMap fun r => writes r.log

theorem immutable (ok : CodeReferralImage.Checked x) (frames : List (Frame n m))
    (later : ∀ f ∈ frames, f.method ≠ .init) (slot : Nat) (v : Cell) :
    (.lit slot,v) ∉ observed x.file frames := by
  intro hit
  obtain ⟨r,seen,mem⟩ := List.mem_flatMap.mp hit
  obtain ⟨f,frame,result⟩ := List.mem_filterMap.mp seen
  exact noEdit ok (later f frame) result mem slot rfl

structure Maintained (file : CodeImage.File) (c : Config n) (l : Ledger.State n)
    (xs : List (Attempt n m)) (t : Registry n m) (bits : List Bool) (ops : List (Ledger.Op n)) : Prop where
  valid : ReferralExecution.valid c
  sound : Sound c (l.balance c.asset c.treasury) t
  ranked : Ranked t.book
  supply : t.ledger.supply = l.supply
  funded : Funded c t
  decisions : bits.length = xs.length
  custody : t.ledger.balance c.asset c.treasury =
    l.balance c.asset c.treasury + ReferralExecution.due t.book
  replay : CodeReferralHistory.replay c l (CodeReferralHistory.journal c (initial l m) xs) =
    some t.ledger
  users : ∀ coin who, t.ledger.balance coin who + Accounting.sumFor coin (Ledger.debit who) ops =
    l.balance coin who + Accounting.sumFor coin (Ledger.credit who) ops
  reads : ∀ actor i, let f := base none c t.book actor i .mirror
    CodeReferralRead.query file {f with method := .config} = some (CodeReferralRead.config c) ∧
    CodeReferralRead.query file f = some (CodeReferralRead.publicRow c t.book i)

theorem batch (ok : CodeReferralImage.Checked x)
    (ready : deploy x.file digits h a l m = some d) (backed : Ledger.Backed l)
    (xs : List (Attempt n m)) :
    let y := run x.file digits d.config d.state xs
    Maintained x.file d.config l xs y.1 y.2.1 y.2.2 := by
  obtain ⟨good,_,rfl⟩ := (admitted ok).mp ready
  have cfg := (settings good digits).1
  have safe : Sound (config a digits) (l.balance a.asset a.treasury) (initial l m) :=
    ReferralExecution.started m backed
  obtain ⟨sound,ranked,supply,funded⟩ := CodeReferralBatch.fresh ok rfl cfg backed xs
  obtain ⟨_,_,_,custody,count,replay⟩ := CodeReferralBatch.accounting ok rfl cfg safe xs
  refine ⟨cfg,sound,ranked,supply,funded,count,custody,replay,
    CodeReferralBatch.wallet ok rfl cfg safe xs,?_⟩
  intro actor i f
  exact ⟨(CodeReferralRead.fixed ok f).2,CodeReferralRead.read ok f⟩

theorem verified {files : List Loaded} {roles : List AssetAccess.Entry}
    (bundle : CodeReferralImage.Bundle files roles) (member : x ∈ files)
    (owner : x.file.owner = CodeReferralBlocks.owner)
    (good : Allowed a) (saved : accepts h a) (digits : Option Nat)
    (backed : Ledger.Backed l) (m : Nat) :
    ∃ d, deploy x.file digits h a l m = some d ∧ d.config = config a digits ∧
      d.state = initial l m ∧ ∀ xs, let y := run x.file digits d.config d.state xs
        Maintained x.file d.config l xs y.1 y.2.1 y.2.2 := by
  have ok := bundle.all x member owner
  let d : Installed n m := ⟨config a digits,initial l m⟩
  have installed : deploy x.file digits h a l m = some d := (admitted ok).mpr ⟨good,saved,rfl⟩
  exact ⟨d,installed,rfl,rfl,batch ok installed backed⟩

end SoraSwap.CodeReferralDeployment
