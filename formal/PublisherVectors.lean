/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherDecision

/-! Exhaust the command, diagnostic read, scanner and bounded cleanup
outcomes for each consumer. Binding successes use a valid JSON object. -/
open SoraSwap.PublisherDecision

private def outcomes : List (Nat × Outcome) :=
  [(0,classify true false),(1,classify false true),(2,classify false false)]

def main : IO Unit := do
  let routes : List (String × Route) :=
    [("raw",.raw),("submit",.submit),("binding",.binding),("anonymous",.anonymous)]
  for (label, r) in routes do
    for c in [false,true] do
      for b in [false,true] do
        for s in [false,true] do
          for (di,d) in outcomes do
            for (ki,k) in (if hasCredential r then outcomes else outcomes.take 1) do
              let x := evaluate r c b s d k
              let result := [c.toNat,b.toNat,s.toNat,di,ki,x.diagnostics,x.credentials,
                x.output.toNat,x.advance.toNat]
              IO.println (String.intercalate "\t" (label :: result.map toString))
