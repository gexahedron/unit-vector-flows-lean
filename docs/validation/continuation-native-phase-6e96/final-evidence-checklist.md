# Final evidence verification procedure

This procedure is prepared for the reviewed eight implementation roots and
`PhaseAuditScan`: **nine fresh compiler results, 46 public heads, 42 theorems,
four definitions, eight implementation origins, and four complete definition
bodies**. Preparation of this document is not evidence that those runs passed.

## Read-only receipt verification

Run `verify-final-evidence.py` only after the unchanged wrapper has completed,
with its original producer checkout and original run directory available:

```text
python3 docs/validation/continuation-native-phase-6e96/verify-final-evidence.py \
  --repo /absolute/path/to/original/producer/repo \
  --run /absolute/path/to/state/runs/COMPLETED_RUN
```

The script invokes Git only to bind the producer's source commit to the pinned
bytes. It invokes no Lean or Lake process, changes no source or producer file,
and writes its independent result to standard output. Its source, audit,
manifest, compiler, controller, gate, and locked-configuration pins were checked
at `9e20abac59be5891d00716bf1d2160f026786f0c`, then updated following the
independent reviews at `ffe34ddd0358824faa5e1cddf8ce57f3bc08761e` and local
`622844f0e7079d49c220d75407a8fc6c795d4afb`, whose exact tree was published as
`2167fb1d0a71b9caa2e730c5b55f38ad44959467`. The corresponding
`review-elaboration-repairs` documents describe those changes. The subsequent one-line weight-premise correction is reviewed in
`review-family-weight-premise.md`; its Attachment hash is
`fc47b980550979ac4bd111aceb95fff10194965a90b29f30ab52d262e2ac756d`.
Any later source change requires a separate review and an explicit pin update.

The check requires the complete nine-root plan and successful fresh-wrapper
summary. It verifies each exact warnings-as-errors, single-worker compiler
command, real compiler and gate bytes, source hash, full compiler log hash, and
complete recorded output inventory. Every recorded imported artifact is
rehashed. The fresh namespace's inherited map supplies the original source for
borrowed aliases that the unchanged controller deletes during normal cleanup;
owned roots are excluded from that inherited map. Both the producer's stability
flags and a second byte-level check are required. Hashing is shared across
unchanged hard-linked inode versions to avoid repeated dependency reads.

For the complete fresh audit log, the script requires exactly 46 unique PUBLIC
rows, four CONTRACT rows, eight ORIGIN rows, one TOTAL row, and all AXIOMS rows
counted by those origin summaries. Public name, actual module, declaration kind,
export status, and type fingerprint must agree across the inventories. Every
recursive axiom set must be contained in `propext`, `Classical.choice`, and
`Quot.sound`. Unsafe, partial, and new-axiom declarations are rejected. Every
public type and contract body must be present without the printer's `⋯`
omission marker. Per-origin and total private, exported, required-public,
theorem, definition, and distinct-axiom counts are recomputed from the rows.

Actual-origin and generated-helper counts are taken from the final transcript;
historical source versions are not used to guess those counts.

## Independent interpretation and publication

After successful mechanical verification, inspect the complete printed types
and the four literal definition bodies against the original contracts and the
source reviews. Check that the physical directional source, patched column,
phase-column density, and patched-column map retain their original definitions;
the common constants retain their quantifier order; and the coefficient/first
jet statements use the same tube and actual derivatives.

In both `exists_uniform_neckScaled_physicalFunctional_bound` and
`exists_uniform_physicalFunctional_decay_bound`, explicitly confirm the nonnegative-weight premise `hδ : 0 ≤ δ`, the full
family chart identity on each original ball and the family physical-pullback
identity on each original coordinate region. These are the `hδ`, `hball`, and `hpullback` premises made explicit in the
successive parameter-list repairs. None may be replaced by
an assumed norm bound or omitted from the printed theorem type. The names may
be formatted as implications by Lean; inspect their actual propositions.

Preserve the original plan, summary, strict-results, strict-inherited record,
all nine complete module logs, and output/import hash inventories. Publish the
independent verifier result with its script hash and the exact source commit.
Any hosted artifact publication should additionally bind the artifact ID/digest,
run/attempt, workflow commit, and source commit; transport metadata alone is not
a successful proof producer.

The historical records have separate scopes: cache restoration describes the
seven-root checkout `411d77e4`; later private-cache pruning describes the
eight-root checkout `9043eda2`; the failed old hosted run describes five-root
source `ba954c9d`. The local `9e20abac` and `ffe34ddd` runs stopped at
incremental failures before strict replay. They are not final fresh runs.

A temporary host disconnection interrupted evidence preparation; the host later
reconnected with the original cache and logs intact. The script was reconstructed
to the SHA-256 of its complete earlier version before the final reviewed pins
were applied. Its Python syntax and 8/46/4 inventory parser were checked on the
earlier version; it has not been run against a successful final producer.
Historical cache-restoration and failed-run packets are separate evidence.

Successful evidence for this contribution does not close the full
`continuation-maps--breaking-sliced-inverse` action, which remains Open.
