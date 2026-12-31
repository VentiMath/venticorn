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

## Checking a change to the replay loop

Keep one read-only proof directory for both builds. Check its contents
before and after each run. Alternate the two binaries, including which
one runs first. Report the median of at least four runs at a fixed job
count, alongside the default worker setting.

Measure setup, loading and the slowest module separately. A worker can
finish before earlier modules report their results. Compare the observed
goal count with the expected count and require zero searches. Re-run the
negative cases for changed proofs, contradictory premises and empty types
before interpreting any speedup.

For a verification profile that searches when a saved proof is missing,
use the release build of `profile_verify --read-only`. It disables hash
skips and cache writes. Use `--reverify` for strict replay and record
search counts separately.

Measure editor initialization and two saves with `python3 -B scripts/profile-ide-save.py target/release/venticornserver path/to/src/example.ac`. The source must be in a manifest workspace. The profiler copies sources into a temporary workspace, skips saved proofs and changes only the copy. Each save reports elapsed time and completed goals, including failed goals.

## Project replay timing

Run venticorn check --timing on the same project with one worker and
again with a fixed parallel worker count. Require identical certificate
totals and zero searches. Target loading can overlap checking, so adding
these phases overstates elapsed time. Summed checker time measures
work across workers. Record wall time separately.

### Boolean reductions

Count exact duplicates before normalization separately from duplicates
discovered after normalization. A reduction may introduce new witnesses.
Only reuse evidence in the same checker context. Compare the remaining
checker cost with clause insertion and equality processing on the same
source and certificate files.

### Measuring the cost of proof display

Run a full check with timing enabled before selecting an individual
proof for inspection. Keep construction of display lines out of the
throughput measurement. Check peak memory alongside elapsed time
because each worker can retain a lowered module while the next one
loads.

## Shortening a library before distribution

Work on a clean, private copy of a format 27 project. The first command
rewrites certificate files in place. The second checks the saved result.

~~~sh
venticorn check --lib "$copy" --strict --shorten-certificates --jobs 4
venticorn check --lib "$copy" --strict --jobs 4 --timing
~~~

The first pass checks the full project without search. It tries deleting
blocks of steps, removes steps whose premises disappeared and renumbers
the remaining references. Each candidate must pass the checker against
the original goal. The pass can take substantially longer than ordinary
replay. It makes no claim to find a shortest proof.

Shortening requires a full strict check with no unused certificates.
A failed check leaves the files alone. After success the command replaces
each changed file by rename. An interruption during that phase can leave
some files shortened and others unchanged. Keep the original project
until the rewritten copy passes independent replay. The ordinary check
command never rewrites proofs.
