# Executable receiver preparation

The receiver implementation is `tools/lean/relative_parameter_fredholm_evidence_23c584.py`.
It implements the sibling SCOPE43.md procedure and the unchanged transport/provenance checks using Python's standard library.
It performs authenticated read-only GitHub GETs and streams the provider archive;
it invokes no subprocess, Lean compiler, cache restore, or repository write.

Execution remains disabled. The checked-in request has `enabled: false`, and
the final checkpoint/artifact identities remain null. An identified in-flight
producer does not establish successful compilation or evidence acceptance. The workflow file
`receiver.workflow.yml.template` is outside `.github/workflows`, has an
unconditional false job guard, and has no usable checkout pin. No workflow was
triggered by these controls. Enabling it requires a separately reviewed immutable receiver,
completed exact-source producer, fully bound request, and workflow checkpoint.

The receiver checks all 50 source/configuration/controller pins at the proof and
actual workflow checkout. It authenticates exact attempt membership, successful
job steps (including the exact authenticated-restore step), provider artifact
metadata/digest, and the complete checkpoint member inventory. Prior dependency
baseline authentication is established by the independently reviewed pinned
workflow and its successful restore step; this receiver does not replay or
re-download that upstream archive. This limit is explicit in the result. It verifies all43 fresh receipts and every owned output companion,
ties owned imports to earlier exact fresh output paths, and rejects borrowed
owned families. External cache digest coverage is reported honestly and is not
presented as exact source-path provenance.

The six audit formats are parsed from complete per-root native logs. Compact
TYPE messages retain their multiline body and raw byte span. JSON records can
cross64KiB transport boundaries. Full originating private/generated rows,
required type records, and the active three definition bodies are retained.
Missing records, unknown/foreign message boundaries, actual compiler diagnostic
headers, unexpected axioms, count mismatches, and capture-limit overflow fail.
Anchored diagnostics leave quoted text inside JSON/body fields untouched.

The 37 focused standard-library tests use synthetic records in the exact pinned
formats and tiny archive fixtures, and make no GitHub or Lean calls. They check all69 expected checks/66
distinct heads, complete bare native logInfo messages, long JSON records, raw
multiline spans, missing/private/body records, custom axioms, diagnostic
boundaries, cached/future/private-companion import rejection, complete48-member
archive traversal, corrupted unselected cache bytes, missing owned logs and unsafe
archive paths. The original 33 tests passed for the earlier 42-root receiver. The four added
scope checks and adapted fixtures have not yet been executed in this checkpoint
because the execution host is offline. They must pass before activation. These
tests validate receiver behavior; they are not proof or compiler acceptance evidence.

The retained-evidence budget reserves2MiB for the final small status and file
inventory, so failure reporting does not silently exceed the512MiB policy.
Temporary provider bytes are deleted only if created by this receiver. Outputs
report evidence consistency and leave mathematical acceptance pending independent
review. Diagnostics remain a separate bounded packet.

Before activating a bound receiver, the independent reviewer must inspect its
actual source and the actual completed producer. The current preparation carries
no theorem, action, or blueprint acceptance.
