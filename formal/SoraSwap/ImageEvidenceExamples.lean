/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.ImageImports
import SoraSwap.ImageHeader

/-! A synthetic two-hop view call. Each router selects its own pool
even though the routers share a file. Addresses and bytes are fixtures. -/
namespace SoraSwap.ImageEvidenceExamples
open ImageCatalog (Spec)
open ImageEvidence (Instance Reply)
open ImageData (Capture Row snapshot verify)
open ImageImports (Port Target)
open AssetAccess (Entry)
open ComparedImages (Image Report)

def pool : Spec := ⟨⟨"dex","pool"⟩,[]⟩
def router : Spec := ⟨⟨"dex","router"⟩,[pool.key]⟩
def hook : Spec := ⟨⟨"dex","hook"⟩,[router.key]⟩
def plan := [pool,router,hook]

def files : List Image := [⟨pool.path,"00"⟩,⟨router.path,"01"⟩,⟨hook.path,"02"⟩]
def reports : List Report :=
  [⟨⟨pool.path,"00"⟩,[]⟩,⟨⟨router.path,"01"⟩,[⟨pool.path,"00"⟩]⟩,
    ⟨⟨hook.path,"02"⟩,[⟨router.path,"01"⟩]⟩]

theorem catalog : ImageCatalog.Catalog plan files reports :=
  ImageCatalog.certify (by decide +kernel) rfl
    (ComparedImages.closed [0,1] (by decide +kernel) rfl rfl rfl)

def quote : Port := ⟨pool.name,"quote"⟩
def viewRoute : Port := ⟨router.name,"price"⟩
def submit : Port := ⟨hook.name,"run"⟩
def ports := [quote,viewRoute,submit]
def readPool : Entry := ⟨quote.name,false,.anyone,.none⟩
def readRouter : Entry := ⟨viewRoute.name,false,.anyone,.via quote.name .none⟩
def runHook : Entry :=
  ⟨submit.name,true,.entry,.both (.via viewRoute.name readRouter.plan) (.write .transfer)⟩
def entries := [readPool,readRouter,runHook]

def first : Row := ⟨⟨"P1",pool.name,2,⟨"p","abi"⟩⟩,[]⟩
def second : Row := ⟨⟨"P2",pool.name,2,⟨"p","abi"⟩⟩,[]⟩
def left : Row := ⟨⟨"R1",router.name,2,⟨"r","abi"⟩⟩,[(pool.name,"P1")]⟩
def right : Row := ⟨⟨"R2",router.name,2,⟨"r","abi"⟩⟩,[(pool.name,"P2")]⟩
def start : Row := ⟨⟨"H",hook.name,5,⟨"h","abi"⟩⟩,[(router.name,"R2")]⟩
def p : Reply := ⟨[24],2,"p","00"⟩
def r : Reply := ⟨[24],2,"r","01"⟩
def h : Reply := ⟨[24],5,"h","02"⟩
def observed : Capture := ⟨[24],[first,second,left,right,start],[p,r,h]⟩

theorem checked : ImageData.Verified plan files observed :=
  ImageData.verify_iff.mp (by decide +kernel)

theorem methods : ImageImports.Checked plan files reports ports entries :=
  ImageImports.verified catalog (by decide +kernel)

theorem transitive :
    ∃ s image, ImageEvidence.Bound plan files (snapshot observed) start.instanceInfo s image ∧
      Target plan files reports (snapshot observed) ports start.instanceInfo image quote.name := by
  have ok := ImageEvidence.check_iff.mpr checked.accepted
  obtain ⟨f,mem,name,_,each⟩ := methods.2 _ ok runHook (by simp [entries])
  have owner : f.owner = hook.name := by
    simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> first | rfl | contradiction
  obtain ⟨s,image,bound,imports⟩ :=
    each start.instanceInfo (by simp [snapshot,observed]) owner.symm
  exact ⟨s,image,bound,imports _ (.left (.nested (.direct _ _)))⟩

theorem routing :
    (snapshot observed).imported "H" router.name = some "R2" ∧
    (snapshot observed).imported "R1" pool.name = some "P1" ∧
    (snapshot observed).imported "R2" pool.name = some "P2" := by decide +kernel

theorem rejected :
    verify plan files { observed with network := [25] } = false ∧
    verify plan files { observed with artifacts := [{p with hex := "01"},r,h] } = false ∧
    verify plan files { observed with artifacts := [p,r,{h with space := 2}] } = false ∧
    verify plan files { observed with artifacts := [p,p,r,h] } = false ∧
    verify plan files { observed with bindings := first :: observed.bindings } = false ∧
    verify plan files { observed with bindings := [first,left,right,start] } = false ∧
    verify plan files { observed with bindings :=
      [first,second,left,{right with slots := [(pool.name,"R1")]},start] } = false ∧
    ImageImports.check plan [viewRoute,submit] [readRouter,runHook] = false ∧
    ImageHeader.check (snapshot observed) = false := by decide +kernel

end SoraSwap.ImageEvidenceExamples
