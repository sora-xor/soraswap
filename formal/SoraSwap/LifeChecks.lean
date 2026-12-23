/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.LifeSamples

/-! Negative cases for interleaved clocks, stale or unregistered
definitions and tokens, proof omissions and payment ordering. -/
namespace SoraSwap.LifeChecks
open StateRoot (Bytes)
open LifeSamples
open LifeRun (run)
open LifeClock (Trace Capture Seed)
open QuantityVectors (key token keys table)
open KeyedImage (Extract)

set_option maxRecDepth 65536
set_option maxHeartbeats 60000000

def check (seeds : List Seed) :=
  LifeBlock.check keys rules [call] [entry] ⟨header,[⟨identity,seeds⟩]⟩

theorem clockOrder :
    check [⟨0,some ⟨0,key⟩⟩] = false ∧
    check (pending ++ [⟨259,some ⟨0,key⟩⟩]) = false ∧
    check (pending ++ [⟨257,some ⟨0,key⟩⟩]) = false ∧
    check (pending ++ [⟨258,some ⟨1,key⟩⟩]) = false ∧
    check (pending ++ [⟨258,some ⟨0,key.reverse⟩⟩]) = false ∧
    check (pending ++ [registration,⟨259,some ⟨0,key⟩⟩]) = false ∧
    check pending = false := by decide +kernel

theorem binding :
    LifeBlock.check keys rules [call] [entry] ⟨header,[]⟩ = false ∧
    LifeBlock.check keys rules [call] [entry] ⟨header,[trace,trace]⟩ = false ∧
    LifeBlock.check keys rules [call] [entry] ⟨header,[⟨[],trace.seeds⟩]⟩ = false ∧
    LifeBlock.check keys rules [call] [entry] ⟨⟨List.replicate 32 3,by simp⟩,[trace]⟩ = false ∧
    LifeClock.matchesCall keys [] [] ⟨[],[]⟩ = false ∧
    LifeClock.matchesCall keys [] identity ⟨identity,[]⟩ = true := by decide +kernel

def wrong : Extract := ⟨[],[(key,token.reverse)]⟩

theorem replay :
    run context empty.image [money 0,first] = false ∧
    run context empty.image [first,first] = false ∧
    run context table.image [first] = false ∧
    run context wrong.image [money 0] = false ∧
    run context empty.image [first,{money 0 with action := .payment 0 token.reverse}] = false ∧
    run context empty.image [{first with action := .birth (256^8-1)}] = false ∧
    run context empty.image [{first with action := .missing}] = false := by decide +kernel

theorem endpoints :
    LifeInventory.finish context ⟨empty,empty⟩ [first] = false ∧
    LifeInventory.finish context ⟨empty,wrong⟩ [first] = false ∧
    LifeInventory.finish context ⟨table,empty⟩ [] = false ∧
    LifeInventory.finish context ⟨empty,table⟩ [] = false ∧
    LifeInventory.finish context ⟨table,table⟩ [] = true ∧
    LifeCodec.endpoint empty table = false ∧ LifeCodec.endpoint table empty = false := by
  decide +kernel

theorem invalid :
    LifeCodec.uuid (2 :: key.tail) = false ∧
    LifeCodec.uuid (List.replicate 32 1) = false ∧
    LifeCodec.token (token ++ [1]) = false ∧ LifeCodec.token (31 :: token.tail) = false ∧
    LifeCodec.token (32 :: List.replicate 32 2) = false ∧
    LifeCodec.token (32 :: List.replicate 31 0 ++ [1]) = false ∧
    LifeCodec.token (32 :: List.replicate 31 0 ++ [3]) = true := by decide +kernel

end SoraSwap.LifeChecks
