/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.CodeRwaImage

/-! The six read-only entrypoints and shared settlement-window helper. -/
namespace SoraSwap.CodeRwaViews
open CodeImage (File text)
open CodeFillBlocks (slice)
open CodeRouteRecord (callable)
open CodePolicy (Loaded)
open AssetAccess (Entry Role)
open CodeRwaBlocks (owner)

inductive View where
  | main | subject | market | window | state | terms
  deriving Repr, DecidableEq

def views : List View := [.main,.subject,.market,.window,.state,.terms]

def View.name : View → String
  | .main => "main"
  | .subject => "execution_account"
  | .market => "rwa_market_state"
  | .window => "settlement_window_slots"
  | .state => "redemption_state"
  | .terms => "redemption_terms"

def View.entry : View → Nat
  | .main => 672
  | .subject => 469
  | .market => 1985
  | .window => 2903
  | .state => 777
  | .terms => 942

def View.width : View → Nat
  | .market | .state => 4
  | .terms => 3
  | _ => 1

structure Program where
  subject : List Nat
  main : List Nat
  state : List Nat
  terms : List Nat
  market : List Nat
  period : List Nat
  window : List Nat
  deriving DecidableEq

def known : Program :=
  ⟨[0x201f1ff0,0x311f0c08,0x62010027,0x20160a00,0x301d1f08,0x311d1600,0x200a1d00,
   0x350b0000,0x201f1f10,0x48000100],
   [0x201f1ff0,0x311f0c08,0x301d1f08,0x341b000c,0x311d1b00,0x200a1d00,0x350b0000,
   0x201f1f10,0x48000100],
   [0x201f1fb0,0x311f0c08,0x311f0610,0x311f0718,0x311f0820,0x311f0928,0x311f1730,
   0x311f1838,0x201b0a00,0x30181b00,0x311f1840,0x340a0001,0x200b1f40,0x200c0001,
   0x62010035,0x200b0a00,0x340a000d,0x60000056,0x60000050,0x20160a00,0x20150000,
   0x0f141615,0x41140002,0x4600006e,0x3417000c,0x311f1840,0x340a0001,0x200b1f40,
   0x200c0001,0x62010035,0x200b0a00,0x340a0010,0x60000056,0x60000050,0x20090a00,
   0x20160000,0x0f150916,0x41150002,0x46000061,0x200b0900,0x340a0011,0x62010036,
   0x30090a08,0x20080010,0x200a0800,0x600000f0,0x20160a00,0x20150001,0x31161500,
   0x31160908,0x20151600,0x30161500,0x41160002,0x4600005a,0x30161508,0x20091600,
   0x311f1840,0x340a0001,0x200b1f40,0x200c0001,0x62010035,0x200b0a00,0x340a001f,
   0x60000056,0x60000050,0x20080a00,0x20160000,0x0f140816,0x41140002,0x4600004c,
   0x200b0800,0x340a0011,0x62010036,0x30080a08,0x20070010,0x200a0700,0x600000f0,
   0x20160a00,0x20140001,0x31161400,0x31160808,0x20141600,0x30161400,0x41160002,
   0x46000045,0x30161408,0x20081600,0x311f1840,0x340a0001,0x200b1f40,0x200c0001,
   0x62010035,0x200b0a00,0x340a000a,0x60000056,0x60000050,0x20070a00,0x20160000,
   0x0f130716,0x41130002,0x46000037,0x200b0700,0x340a000b,0x62010036,0x30070a08,
   0x20060010,0x200a0600,0x600000f0,0x20160a00,0x20130001,0x31161300,0x31160708,
   0x20131600,0x30161300,0x41160002,0x46000030,0x30161308,0x20121600,0x301d1f08,
   0x311d1700,0x311d0908,0x311d0810,0x311d1218,0x200a1d00,0x350b0020,0x30061f10,
   0x30071f18,0x30081f20,0x30091f28,0x30171f30,0x30181f38,0x201f1f50,0x48000100,
   0x34170015,0x4600ff93,0x20070010,0x200a0700,0x600000f0,0x20160a00,0x20110000,
   0x31161100,0x20151600,0x4600ffa5,0x34090017,0x4600ffa8,0x20070010,0x200a0700,
   0x600000f0,0x20160a00,0x20150000,0x31161500,0x20141600,0x4600ffba,0x34080017,
   0x4600ffbd,0x20180010,0x200a1800,0x600000f0,0x20160a00,0x20150000,0x31161500,
   0x20131600,0x4600ffcf,0x34120015,0x4600ffd2],
   [0x201f1fc0,0x311f0c08,0x311f0710,0x311f0818,0x311f0920,0x311f1728,0x311f1830,
   0x201b0a00,0x30181b00,0x311f1838,0x340a0001,0x200b1f38,0x200c0001,0x62010035,
   0x200b0a00,0x340a0021,0x60000056,0x60000050,0x20170a00,0x20160000,0x0f151716,
   0x41150002,0x4600005d,0x200b1700,0x340a001b,0x62010036,0x30170a08,0x20090010,
   0x200a0900,0x600000f0,0x20160a00,0x20150001,0x31161500,0x31161708,0x20151600,
   0x30161500,0x41160002,0x46000056,0x30161508,0x20171600,0x311f1838,0x340a0001,
   0x200b1f38,0x200c0001,0x62010035,0x200b0a00,0x340a001f,0x60000056,0x60000050,
   0x20090a00,0x20160000,0x0f140916,0x41140002,0x46000048,0x200b0900,0x340a0011,
   0x62010036,0x30090a08,0x20080010,0x200a0800,0x600000f0,0x20160a00,0x20140001,
   0x31161400,0x31160908,0x20141600,0x30161400,0x41160002,0x46000041,0x30161408,
   0x20091600,0x311f1838,0x340a0001,0x200b1f38,0x200c0001,0x62010035,0x200b0a00,
   0x340a0022,0x60000056,0x60000050,0x20080a00,0x20160000,0x0f130816,0x41130002,
   0x46000033,0x200b0800,0x340a000b,0x62010036,0x30080a08,0x20070010,0x200a0700,
   0x600000f0,0x20160a00,0x20130001,0x31161300,0x31160808,0x20131600,0x30161300,
   0x41160002,0x4600002c,0x30161308,0x20121600,0x301d1f08,0x311d1700,0x311d0908,
   0x311d1210,0x200a1d00,0x350b0023,0x30071f10,0x30081f18,0x30091f20,0x30171f28,
   0x30181f30,0x201f1f40,0x48000100,0x20080010,0x200a0800,0x600000f0,0x20160a00,
   0x20110000,0x31161100,0x20151600,0x4600ffa9,0x34170016,0x4600ffac,0x20080010,
   0x200a0800,0x600000f0,0x20160a00,0x20150000,0x31161500,0x20141600,0x4600ffbe,
   0x34090017,0x4600ffc1,0x20180010,0x200a1800,0x600000f0,0x20160a00,0x20150000,
   0x31161500,0x20131600,0x4600ffd3,0x34120015,0x4600ffd6],
   [0x201f1fb0,0x311f0c08,0x311f0610,0x311f0718,0x311f0820,0x311f0928,0x311f1730,
   0x311f1838,0x201b0a00,0x30181b00,0x311f1840,0x340a0001,0x200b1f40,0x200c0001,
   0x62010035,0x200b0a00,0x340a0002,0x60000056,0x60000050,0x20160a00,0x20150000,
   0x0f141615,0x41140002,0x4600006e,0x3417000c,0x311f1840,0x340a0001,0x200b1f40,
   0x200c0001,0x62010035,0x200b0a00,0x340a001a,0x60000056,0x60000050,0x20090a00,
   0x20160000,0x0f150916,0x41150002,0x46000061,0x200b0900,0x340a001b,0x62010036,
   0x30090a08,0x20080010,0x200a0800,0x600000f0,0x20160a00,0x20150001,0x31161500,
   0x31160908,0x20151600,0x30161500,0x41160002,0x4600005a,0x30161508,0x20091600,
   0x311f1840,0x340a0001,0x200b1f40,0x200c0001,0x62010035,0x200b0a00,0x340a001c,
   0x60000056,0x60000050,0x20080a00,0x20160000,0x0f140816,0x41140002,0x4600004c,
   0x200b0800,0x340a0011,0x62010036,0x30080a08,0x20070010,0x200a0700,0x600000f0,
   0x20160a00,0x20140001,0x31161400,0x31160808,0x20141600,0x30161400,0x41160002,
   0x46000045,0x30161408,0x20081600,0x311f1840,0x340a0001,0x200b1f40,0x200c0001,
   0x62010035,0x200b0a00,0x340a001d,0x60000056,0x60000050,0x20070a00,0x20160000,
   0x0f130716,0x41130002,0x46000037,0x200b0700,0x340a000b,0x62010036,0x30070a08,
   0x20060010,0x200a0600,0x600000f0,0x20160a00,0x20130001,0x31161300,0x31160708,
   0x20131600,0x30161300,0x41160002,0x46000030,0x30161308,0x20121600,0x301d1f08,
   0x311d1700,0x311d0908,0x311d0810,0x311d1218,0x200a1d00,0x350b0020,0x30061f10,
   0x30071f18,0x30081f20,0x30091f28,0x30171f30,0x30181f38,0x201f1f50,0x48000100,
   0x34170015,0x4600ff93,0x20070010,0x200a0700,0x600000f0,0x20160a00,0x20110000,
   0x31161100,0x20151600,0x4600ffa5,0x34090016,0x4600ffa8,0x20070010,0x200a0700,
   0x600000f0,0x20160a00,0x20150000,0x31161500,0x20141600,0x4600ffba,0x34080017,
   0x4600ffbd,0x20180010,0x200a1800,0x600000f0,0x20160a00,0x20150000,0x31161500,
   0x20131600,0x4600ffcf,0x34120015,0x4600ffd2],
   CodeRwaBlocks.periodWords,
   [0x201f1fd0,0x311f0100,0x311f0c10,0x201b0a00,0x30161b00,0x311f1618,0x200a1f18,
   0x350b0000,0x200c1f20,0x350d0000,0x4601ffbd,0x30151f20,0x301d1f10,0x311d1500,
   0x200a1d00,0x350b0000,0x30011f00,0x201f1f30,0x48000100]⟩

def load (f : File) : Program :=
  ⟨slice f 469 10,
   slice f 672 9,
   slice f 777 165,
   slice f 942 145,
   slice f 1985 165,
   slice f 2846 57,
   slice f 2903 19⟩

def Program.fetch (b : Program) (pc : Nat) : Option Nat :=
  if 2903 ≤ pc then b.window[pc-2903]?
  else if 2846 ≤ pc then b.period[pc-2846]?
  else if 1985 ≤ pc then b.market[pc-1985]?
  else if 942 ≤ pc then b.terms[pc-942]?
  else if 777 ≤ pc then b.state[pc-777]?
  else if 672 ≤ pc then b.main[pc-672]?
  else if 469 ≤ pc then b.subject[pc-469]?
  else none

def signatures (f : File) :=
  callable f ⟨469,16,0,1⟩ [] [[5,7]] &&
  callable f ⟨672,16,0,1⟩ [] [[5,0]] &&
  callable f ⟨777,80,1,5⟩ [[5,6]] [[1,4,0,0,0],[5,0],[5,2],[5,2],[5,0]] &&
  callable f ⟨942,64,1,4⟩ [[5,6]] [[1,3,0,0,0],[5,1],[5,2],[5,0]] &&
  callable f ⟨1985,80,1,5⟩ [[5,6]] [[1,4,0,0,0],[5,0],[5,1],[5,2],[5,0]] &&
  callable f ⟨2903,48,1,1⟩ [[5,6]] [[5,0]]

def constants (f : File) :=
  decide (CodeBinding.scalar f 32 = some 4 ∧ CodeBinding.scalar f 35 = some 3)

def root (m : View) : CodeImage.Root := ⟨m.name,4*m.entry,0⟩

def named (x : Loaded) (m : View) :=
  x.directory.any fun r => r.method == (root m).method && r.address == (root m).address &&
    r.mask == (root m).mask

def access (bundle : List Entry) (m : View) :=
  ((bundle.filter fun e => e.name == owner ++ "." ++ m.name).map fun e => (e.mutable,e.role)) =
    [(false,Role.anyone)]

instance (bundle : List Entry) (m : View) : Decidable (access bundle m) := by
  unfold access; infer_instance

def scan (x : Loaded) := x.file.owner != owner ||
  (views.all (named x) && decide ((text x.file).size = 2922) &&
    signatures x.file && constants x.file && decide (load x.file = known))

structure Checked (x : Loaded) : Prop where
  writers : CodeRwaImage.Checked x
  declared : ∀ m, CodeImage.Complete x.file (root m)
  bound : (text x.file).size = 2922
  callable : signatures x.file = true
  data : constants x.file = true
  code : load x.file = known

structure Bundle (files : List Loaded) (bundle : List Entry) : Prop where
  present : ∃ x ∈ files, Checked x
  all : ∀ x ∈ files, x.file.owner = owner → Checked x
  roles : ∀ m, access bundle m

theorem rooted {m : View} {x : Loaded} (ok : named x m = true) :
    CodeImage.Complete x.file (root m) := by
  simp only [named,List.any_eq_true,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨s,pc,mask⟩,mem,⟨a,b⟩,c⟩ := ok
  have h := x.proof.all _ mem
  change s = _ at a
  change pc = _ at b
  change mask = _ at c
  subst s pc mask
  exact h

theorem verified {files : List Loaded} {bundle : List Entry}
    (writers : CodeRwaImage.Bundle files bundle)
    (ok : files.all scan = true)
    (roles : views.all (fun m => decide (access bundle m)) = true) :
    Bundle files bundle := by
  have all (x : Loaded) (mem : x ∈ files) (name : x.file.owner = owner) : Checked x := by
    have yes := List.all_eq_true.mp ok x mem
    simp only [scan,name,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
      List.all_eq_true,decide_eq_true_eq] at yes
    obtain ⟨⟨⟨⟨names,bound⟩,sig⟩,data⟩,program⟩ := yes
    exact ⟨writers.all x mem name,fun m => rooted (names m (by cases m <;> decide)),
      bound,sig,data,program⟩
  obtain ⟨x,mem,hit⟩ := writers.present
  exact ⟨⟨x,mem,all x mem hit.market⟩,all,
    fun m => of_decide_eq_true (List.all_eq_true.mp roles m (by cases m <;> decide))⟩

end SoraSwap.CodeRwaViews
