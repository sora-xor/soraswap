/- SPDX-License-Identifier: Apache-2.0 -/
import SoraSwap.PublisherConfig

/-! Order is key, token, binding diagnostic. Each entry can be absent,
succeed, fail once or fail twice. The report directory is separate. -/
open SoraSwap.PublisherDecision
open SoraSwap.PublisherExit
open SoraSwap.PublisherReport

private def choices : List (Option Outcome) :=
  [none,some .first,some .recovered,some .unconfirmed]

private def label : SoraSwap.PublisherReport.Status → String
  | .completed => "completed"
  | .degraded => "degraded"
  | .failed => "failed"

def main : IO Unit := do
  for a in choices do
    for b in choices do
      for c in choices do
        for report in [false,true] do
          let r := SoraSwap.PublisherExit.finish a b c report
          let flags := [r.keyAttempts,r.tokenAttempts,r.diagnosticAttempts,r.success.toNat]
          IO.println (String.intercalate "\t" (flags.map toString))
  for deploy in [false,true] do
    for snapshot in [false,true] do
      for cid in [SoraSwap.PublisherReport.Status.completed,.degraded,.failed] do
        for failed in [false,true] do
          let overall := status deploy snapshot cid failed
          IO.println s!"{label overall}\t{(success overall true true).toNat}"
  for _ in List.range 4 do
    for code in [0,17,124] do
      for o in [Outcome.first,.recovered,.unconfirmed] do
        IO.println s!"{attempts o}\t{SoraSwap.PublisherConfig.code code o}"
