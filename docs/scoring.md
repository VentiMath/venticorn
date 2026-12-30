# Measuring proof search

Use a fixed source tree, certificate store and scorer for each comparison.
Run these commands from the root of a format 27 project with checked certificates.

    venticorn check --timing -j 1
    venticorn eval --timing --skip 0 -j 1
    venticorn eval --timing --skip 0,1

The first command measures replay and never searches. The second starts
new searches on goals with nonempty proof records. The third also
withholds a preceding anonymous claim when one is available. It includes
empty proof records for that experiment, so the two denominators can
differ. A declaration or a scope boundary makes a goal ineligible for a
given skip count. Evaluation leaves the store unchanged.

## Reading the counters

Start with solved goals and the failure breakdown. Check individual
losses even when the total improves. Keep the activation limit and
timeout fixed. Compare the same eligible goals before drawing conclusions
from totals.

* Activated clauses enter the active set. Nonfactual selections consume
  the activation budget and can terminate a search immediately.
* Generated clauses are the inputs to simplification. Some are rejected
  automatically, some simplify away, and others are submitted to the
  passive queue. A contradiction can end a batch before it is fully
  processed, so these numbers need not sum to the input count.
* Peak queue size is the largest sample at search start or after a batch
  submission across all goals.
* Inference and queue insertion times accumulate across workers.
  Insertion includes scoring and indexing. These two timers cover only
  part of search and can overlap across modules.

## Experiments

Compare scorer changes on a fixed premise set. Fewer generated clauses
per solved goal can explain a speedup even if each score costs more.
Test premise selection separately by keeping the scorer fixed and
tracking any goals lost when inputs are removed. In both experiments,
replay the resulting certificates against the original sources.

## Comparing queue policies

Keep the input certificates, skip count, activation limit and worker count fixed.

    venticorn eval --policy handcrafted --skip 0 --timing -j 1
    venticorn eval --policy depth-first --skip 0 --timing -j 1
    venticorn eval --policy model-20260705-consistent-h128-l3 --skip 0 --timing -j 1
    venticorn eval --policy model --model candidate.onnx --skip 0 --timing -j 1
    venticorn eval --policy model-no-shallow --model candidate.onnx --skip 0 --timing -j 1

Depth-first gives steps the same score within each priority bucket. Newer
insertions win ties. The last command removes the depth preference from
the model ordering while preserving the contradiction priority. The
model policies require an ONNX build. The last two commands use the same
external model and its adjacent `candidate.features.json` file. Omitting the option uses the
ordinary scorer selected by the build.

## Checking a new policy

Replay the generated certificates before comparing solved counts. For a
failure, narrow the run to one module and an inclusive source range.

    venticorn eval group.laws:40-55 --skip 0 --policy handcrafted -j 1

Check the witness dependency order and the original variable numbers
of reversed equalities. A concrete result still requires a valid typed
substitution. An evaluation run never writes replacement proofs.

Evaluation counts inconsistent assumptions as a decisive search outcome
and prints their count separately. Subtract that count from the solved
total to compare successful proofs alone. Ordinary verification continues
to flag unexpected inconsistencies.

Use `--trace-out run.jsonl.zst` to record the activated clauses of successful
searches. The v2 trace stores the ordered feature names once in
`run.meta.json`. Each row records a numeric vector and whether the step
participated in the final proof. Choose a fresh name for each run.

Keep the compressed trace and its metadata together when moving a run.

## Interpreting training examples

A positive label means the activated step occurs in the final proof's
dependency closure. A negative label means it was activated but unused.
A candidate that was never selected has no label. The numeric vector
describes the selected clause. It cannot reconstruct the full search
or the other candidates that were available at selection time.

## Comparing model inputs

Select columns by the names in the trace metadata. Record the exact
order in the model contract. A wider trace may contain features a
deployed model has never seen. Hold out whole modules when testing
transfer to unfamiliar mathematics. Measure solved goals and elapsed
time on the held-out modules, including cases where a simpler queue
order wins.

## Feature catalog

The project engine exports clause shape, argument kinds, symbol counts,
source categories and rule indicators. Exporting additional columns
leaves the original nine model inputs in their existing order. The
trainer stores the ordered names in a .features.json file beside the
ONNX model. Keep both files together.

Run the comparison from the repository root with
`./scripts/eval-suite.sh`. Set VENTICORN_LIBRARY to the library under
test and use a fresh output directory for each comparison.

Use python3 scripts/eval-policy-wins.py --help for the log comparison. Compare only complete runs on identical goal sets.

Pass --policy model --model candidate.onnx for an external scorer. Keep candidate.features.json next to it. Use --case candidate=model:candidate.onnx to include it in a suite.

The project engine checks the embedded model against the catalog at load time. Custom models still require an adjacent feature contract.

Project search uses the July 5 model with three hidden layers of width 128. The feature contract includes goal overlap. Keep the original project and goal bucket selection fixed when comparing it with other policies.
