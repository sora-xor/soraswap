/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.StorageFailures

/-!
Synthetic console fields and trader receipts. The two histories differ
before redaction. The concrete encoders below distinguish a public route
and trade label. The agreement theorem allows any common encoders.
-/
namespace SoraSwap.StorageFailureExamples
open ConsoleStorage
open StorageFailures
open Privacy.Source (sessionKey)

def scope : StorageHistory.Scope := ⟨"local","chain","endpoint","account"⟩
def browser : StorageHistory.Browser := ⟨scope,[],fun _ => none⟩

def original : Fields :=
  [("Private-Key",.leaf "alpha"),
   ("payload",.object [("route",.leaf "west"),("Authorization",.leaf "beta")]),
   ("items",.array [.object [("Token",.leaf "gamma")]])]

def revised (route : String) : Fields :=
  [("payload",.object [("pass_phrase",.array [.leaf "delta"]),("route",.leaf route)]),
   ("items",.array [.object []]),("api-Key",.object [])]

def console (args pending : Fields) : Snapshot :=
  ⟨[⟨"submitted",some "tx",args⟩,⟨"awaiting",none,pending⟩],"{}","bookmarks","lookups"⟩

def receipt (details : String) (resolved : Bool) : Privacy.Receipt :=
  ⟨fun _ => "",fun key => if key = "label" then "swap" else if key = "hash" then "h" else details,
    true,resolved⟩

def actions (s : Snapshot) (rs : List Privacy.Receipt) : List Action :=
  [.select scope,.console s,.save rs,.clearConsole s,.clear scope]

def left := actions (console original [("public",.leaf "unsaved")]) [receipt "first" false]
def right := actions (console (revised "west") []) [receipt "resolved" true,receipt "second" false]

private theorem names :
    normalize String.toLower "Private-Key" = "privatekey" ∧
    normalize String.toLower "payload" = "payload" ∧
    normalize String.toLower "route" = "route" ∧
    normalize String.toLower "items" = "items" ∧
    normalize String.toLower "Authorization" = "authorization" ∧
    normalize String.toLower "Token" = "token" ∧
    normalize String.toLower "pass_phrase" = "passphrase" ∧
    normalize String.toLower "api-Key" = "apikey" := by
  decide +kernel

theorem projected :
    Persistence.history (normalize String.toLower) original =
      (["payload","items"],.object [("payload",.object [("route",.leaf "west")]),
        ("items",.array [.leaf "{...}"])]) := by
  simp [Persistence.history,original,Privacy.Source.previewDepth,Persistence.preview,Persistence.visible,names,
    Privacy.Source.previewFields,Privacy.Source.previewItems,Privacy.Source.historyKeys,Privacy.Source.consoleKeys]

theorem equivalent : Aligned String.toLower left right := by
  refine ⟨.select _,.console ?_,.save rfl,.clearConsole rfl rfl,.clear _,trivial⟩
  simp only [Snapshot.erase,console,Record.erase,publicFields,original,revised,List.map,
    Option.isSome_none,Option.isSome_some,↓reduceIte,strip]
  simp [Persistence.visible,names,Privacy.Source.consoleKeys]

theorem same_observations (policy : Policy) (encode : Serialize) (trades : StorageHistory.Encode) :
    execute policy trades browser [] (left.map (event String.toLower encode)) =
      execute policy trades browser [] (right.map (event String.toLower encode)) :=
  identical _ _ _ _ ⟨rfl,rfl,rfl⟩ equivalent

def routeName : Serialize
  | (_,some (_,_,.object [(_, .object [(_, .leaf route)]),_])) :: _ => route
  | _ => ""

def tradeLabel : StorageHistory.Encode
  | (_, [_,(_,label)]) :: _ => label
  | _ => ""

def bookmarks := Persistence.Slot.persistent "soraswap.contractConsole.bridgeBookmarks.v1"
def lookups := Persistence.Slot.persistent "soraswap.contractConsole.proofLookups.v1"
def recent := Persistence.Slot.persistent "soraswap.contractConsole.recentRequests.v1"

/-- Refuse only the final bookmark overwrite and the tab removal. -/
def partialClear : Policy := fun past op =>
  !(past.log.length == 11 && op.1 == bookmarks) && !(op == (.tab sessionKey,none))

def observed (policy : Policy) (xs : List Action) :=
  execute policy tradeLabel browser [] (xs.map (event String.toLower routeName))

theorem incomplete :
    observed partialClear left = observed partialClear right ∧
    (observed partialClear left).log.length = 17 ∧
    (observed partialClear left).store bookmarks = some "bookmarks" ∧
    (observed partialClear left).store lookups = some "[]" ∧
    (observed partialClear left).store (.tab sessionKey) = some "swap" := by
  exact ⟨same_observations _ _ _,by decide +kernel⟩

theorem complete :
    (observed allow left).store bookmarks =
      some "{\"assetKeys\":[],\"routes\":[],\"transfers\":[],\"messageIds\":[]}" ∧
    (observed allow left).store (.tab sessionKey) = none := by
  decide +kernel

/-- Public route values are retained. Their changes are observable prior
    to any subsequent reset. -/
theorem public_route :
    (observed allow [.console (console original [])]).store recent = some "west" ∧
    (observed allow [.console (console (revised "east") [])]).store recent = some "east" ∧
    ¬ Same String.toLower (.console (console original [])) (.console (console (revised "east") [])) := by
  have west : (observed allow [.console (console original [])]).store recent = some "west" := by decide +kernel
  have east : (observed allow [.console (console (revised "east") [])]).store recent = some "east" := by
    decide +kernel
  refine ⟨west,east,?_⟩
  intro same
  have eq := identical tradeLabel allow String.toLower routeName
    (s := browser) (t := browser) (xs := [.console (console original [])])
    (ys := [.console (console (revised "east") [])]) ⟨rfl,rfl,rfl⟩ ⟨same,trivial⟩
  have impossible : some "west" = some "east" :=
    west.symm.trans ((congrArg (fun x => x.store recent) eq).trans east)
  contradiction

end SoraSwap.StorageFailureExamples
