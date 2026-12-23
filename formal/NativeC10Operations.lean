/- SPDX-License-Identifier: Apache-2.0 -/
import NativeC10Issuance
import NativeC10HistoryApproval

/-!
Every principal operation in a chronological history has a source
binding, an authenticated writer and an approving browser release. The
index is determined by all earlier batches and the offset within this
batch. This includes issuance and registration without any payer.
-/
namespace SoraSwap.NativeC10Operations
open CodeC10Policy (Loaded)
open NativeC10Consent (Users)
open NativeProgram (Store)
open NativeOwnerRules (Encoding)
open NativeScale (Layout)
open PostedHistory (Batch)
open MultiSigner (ledger Step)
open SignerTimeline (Population)
open CodeC10Privacy (Packet)
open SigningFiles (Bytes)
open NativePosting (Tagged full selected extras)
open NativeC10History (Span)
open NativeC10Series (entries)
open Native (debit)
open NativeWallet (volume)
open Iroha (AssetKey LedgerEvent)

variable {n : Nat} {files : List Loaded} {codes : List Nat} {bundle : List AssetAccess.Entry}
  {table : CodeC10Dispatch.Table} {messages : List Bytes} {enc : Encoding} {chain : UInt16}
  {m : Layout n} {users : Users} {strict : Bool} {network : Bytes} {p : Population}
  {s : Ledger.State n} {w v : Store} {steps : List (Step p n)}
  {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
open NativeC10Package (Record)
open NativeC10Payment (configured)
open NativeC10History (verify)
open NativeC10HistoryApproval (Signer)
open NativeC10DebitPosition (principal)
open NativeC10EdPublisher (both)
open NativeC10Delegated (Writer)
open NativeC10Approval (Approved)
open MultiSigner (journal)
open PostedHistory (batch)
open ClientEcho (Credentials)
open ResponseTokens (Codecs)

variable {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String}
  {pre post : List LedgerEvent} {e : LedgerEvent} {b : Batch n}
  {tables : List CodeC10Selectors.Table}

theorem split (cut : entries m bs = pre ++ e :: post) :
    ∃ first b rest left right,
      bs = first ++ b :: rest ∧ b.ops.map m.event = left ++ e :: right ∧
      pre = entries m first ++ left ∧ post = right ++ entries m rest := by
  induction bs generalizing pre with
  | nil => simp [entries] at cut
  | cons item more ih =>
    have join (front : List LedgerEvent) (order : pre = item.ops.map m.event ++ front)
        (tail : entries m more = front ++ e :: post) :
        ∃ first b rest left right,
          item :: more = first ++ b :: rest ∧ b.ops.map m.event = left ++ e :: right ∧
          pre = entries m first ++ left ∧ post = right ++ entries m rest := by
      obtain ⟨l,b,r,x,y,path,atRow,before,after⟩ := ih tail
      exact ⟨item :: l,b,r,x,y,by rw [path]; rfl,atRow,
        by rw [order,before]; simp [entries],after⟩
    rw [entries,List.flatMap_cons,List.map_append] at cut
    rcases List.append_eq_append_iff.mp cut with ⟨suffix,path,tail⟩ | ⟨suffix,path,tail⟩
    · exact join suffix path tail
    · cases suffix with
      | nil =>
        rw [List.append_nil] at path
        exact join [] (by rw [List.append_nil,path]) tail.symm
      | cons event rest =>
        rw [List.cons_append,List.cons.injEq] at tail
        obtain ⟨rfl,after⟩ := tail
        exact ⟨[],item,more,pre,rest,rfl,path,rfl,after⟩

theorem source (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (inside : b ∈ bs) :
    ∃ ctx hist states i limit d start finish r xs tr captures names lit cs rs log call a req,
      Record files codes bundle table messages ctx hist states i enc chain m users limit strict
        d start finish r xs tr captures names lit cs rs log call a req ∧
      r.p = p ∧ r.d.network = network ∧ b = batch call := by
  induction runs with
  | nil => contradiction
  | cons record net _ ih =>
    rcases List.mem_cons.mp inside with same|later
    · exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,record,rfl,net,same⟩
    · exact ih later

def Explained (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) (enc : Encoding) (chain : UInt16)
    (m : Layout n) (users : Users) (strict : Bool) (network : Bytes) (p : Population)
    (s : Ledger.State n) (steps : List (Step p n)) (bs : List (Batch n)) (ps : List Packet)
    (c : Codecs) (secrets : Credentials) (pre : List LedgerEvent) (e : LedgerEvent)
    (post : List LedgerEvent) : Prop :=
  ∃ ctx hist states i limit d start finish r xs tr captures names lit cs rs log call a req
    first rest left row right event eff nativeCall native x y parents leaf,
    Record files codes bundle table messages ctx hist states i enc chain m users limit strict
      d start finish r xs tr captures names lit cs rs log call a req ∧
    r.p = p ∧ r.d.network = network ∧ bs = first ++ batch call :: rest ∧
    journal r.s r.xs = left ++ row :: right ∧
    pre = entries m first ++ principal m left ∧ post = principal m right ++ entries m rest ∧
    m.event row.op = e ∧ (NativeDirect.Row.segment native).operation = e ∧
    Signer chain p s steps ps c secrets (batch call) a.ticket.key req ∧
    Approved i enc chain r call a req left.length row ∧
    Writer files codes messages (both hist) (configured files codes ctx enc hist) states
      i enc chain m d start r tr cs rs left row right event eff nativeCall native x y parents leaf

theorem every (ok : CodeC10Coverage.Verified files bundle table)
    (archive : NativeC10Archive.Verified files codes tables messages)
    (runs : Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps)
    (pass : verify enc s steps c secrets idle texts ps = true)
    (cut : entries m bs = pre ++ e :: post) :
    Explained files codes bundle table messages enc chain m users strict network p
      s steps bs ps c secrets pre e post := by
  obtain ⟨first,b,rest,before,after,path,within,head,tail⟩ := split cut
  have member : b ∈ bs := by rw [path]; simp
  obtain ⟨ctx,hist,states,i,limit,d,start,finish,r,xs,tr,captures,names,lit,cs,rs,log,call,a,req,
    record,pop,net,rfl⟩ := source runs member
  have receipt := record.receipt
  have browser := receipt.browser
  have localOrder : principal m (journal r.s r.xs) = before ++ e :: after := by
    rw [principal,← CodeC10Exposure.ops,browser.operations]
    exact within
  rw [principal,List.map_map] at localOrder
  obtain ⟨left,next,part,front,last⟩ := List.map_eq_append_iff.mp localOrder
  obtain ⟨row,right,rfl,op,back⟩ := List.map_eq_cons_iff.mp last
  change m.event row.op = e at op
  have tag : (batch call).tag = some (a.ticket.key,req.val) := by simp [batch,browser.identified]
  have user := NativeC10HistoryApproval.signer runs pass member tag
  have approval := NativeC10Approval.line record.checked browser part
  obtain ⟨event,eff,nativeCall,native,x,y,parents,leaf,link,_⟩ := NativeC10Delegated.writer archive ok
    receipt.publication receipt.native receipt.admission receipt.grants part
  exact ⟨ctx,hist,states,i,limit,d,start,finish,r,xs,tr,captures,names,lit,cs,rs,log,call,a,req,
    first,rest,left,row,right,event,eff,nativeCall,native,x,y,parents,leaf,
    record,pop,net,path,part,by rw [principal,List.map_map,front,head],
    by rw [principal,List.map_map,back,tail],op,link.position.operation.2.2.trans op,user,approval,link⟩

def Sound (files : List Loaded) (codes : List Nat) (bundle : List AssetAccess.Entry)
    (table : CodeC10Dispatch.Table) (messages : List Bytes) :=
  ∀ {n : Nat} {enc : Encoding} {chain : UInt16} {m : Layout n} {users : Users} {strict : Bool}
    {network : Bytes} {p : Population} {s : Ledger.State n} {w v : Store}
    {steps : List (Step p n)} {ts : List Tagged} {bs : List (Batch n)} {ps : List Packet}
    {c : Codecs} {secrets : Credentials} {idle : List Nat} {texts : List String},
    Span files codes bundle table messages enc chain m users strict network p s w v steps ts bs ps →
    verify enc s steps c secrets idle texts ps = true →
    (∀ pre e post, entries m bs = pre ++ e :: post →
      Explained files codes bundle table messages enc chain m users strict network p
        s steps bs ps c secrets pre e post) ∧
    (∀ left flag e right, ts = left ++ (flag,e) :: right →
      if flag then
        Explained files codes bundle table messages enc chain m users strict network p
          s steps bs ps c secrets (selected left) e (selected right)
      else NativeAuxiliary.Allowed e) ∧
    (∀ (k : AssetKey) pre e post u, users k.account = true → full ts = pre ++ e :: post →
      Iroha.replay pre w.numeric.ledger = .ok u → 0 < debit u k e →
      NativeC10HistoryApproval.Authorized files codes bundle table messages enc chain m users strict
        network p s w steps bs ps c secrets pre k e u) ∧
    (∀ ch raw, List.IsPrefix raw (CodeC10Privacy.stream ch ps) →
      NativeC10Output.Safe c (MultiSigner.events steps) idle texts raw) ∧
    (bs ≠ [] → NativeC10Conservation.Closing m w v ts (ledger s steps)) ∧
    ∀ d spec before after, entries m bs = before ++ .define d spec :: after →
      volume (NativeProgram.mintAt d) after ≤ 1 ∧
      (volume (NativeProgram.mintAt d) after = 1 → v.numeric.fam.mintability d = .never)

theorem sound (ok : CodeC10Coverage.Verified files bundle table)
    (archive : NativeC10Archive.Verified files codes tables messages) :
    Sound files codes bundle table messages := by
  intro n enc chain m users strict network p s w v steps ts bs ps c secrets idle texts runs pass
  obtain ⟨history,_,_,_,safe,_⟩ := NativeC10History.checked runs pass
  refine ⟨fun _ _ _ cut => every ok archive runs pass cut,?_,?_,safe,NativeC10Conservation.closing runs,?_⟩
  · intro left flag e right cut
    cases flag
    · apply NativeC10Conservation.extra runs
      rw [cut]
      simp [extras]
    · apply every ok archive runs pass
      rw [← history.ordered,cut,NativePosting.selected_append]
      rfl
  · intro k pre e post u guard cut prior positive
    exact NativeC10HistoryApproval.authorized runs pass guard cut prior positive
  · intro d spec before after created
    obtain ⟨once,last,_⟩ := NativeC10Issuance.installed runs created
    exact ⟨once,last⟩

end SoraSwap.NativeC10Operations
