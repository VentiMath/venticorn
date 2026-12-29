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
