# Measuring certificate replay

Build the release CLI and run these commands from the same library on an
otherwise idle machine. Start with a complete set of saved certificates.

~~~sh
venticorn check --timing -j 1
venticorn check --timing -j 4
venticorn check --timing
~~~

Record the source and proof revisions. Rotate the order of the commands
and report median elapsed time separately from total CPU time. A worker
can shorten elapsed time even when aggregate CPU use increases.

Require identical goal counts, zero searches and unchanged proof files.
Compare the loading phase and the slowest module with the full check.
Measure peak resident memory for the entire process, including loading,
since a smaller proof queue alone may have little effect on the peak.

## Interpreting the profile

Measure loading and verification in the same invocation. Worker timings
overlap, so their sum can exceed elapsed time. Compare peak memory at
fixed concurrency and include the number of modules and certificates.

During a strict CLI check the loader skips resolved editor references.
The checker keeps the lexical environment until dependent proofs finish,
but can release consumed certificate text after logging each result.
Verification that writes proofs and callers that request proof stores
still retain those outputs. For a useful memory comparison, keep that
choice fixed too.
