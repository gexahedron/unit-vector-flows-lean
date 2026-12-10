# Geometry repair following the actual d80 hosted failure

Status: UNCOMPILED REPAIR CANDIDATE; independent source/API/delta review PASS.
No repaired compiler result or fresh-audit acceptance is claimed.

## Original immutable failure

- Proof source: d80edaa713e4a0dbf202603a4e45513301485960.
- Owner: JainFirst/Pairwise/NativeSelectedContinuationReadoutGeometry.lean.
- Original owner SHA256:
  280197d5b382295321fe57fe906a7d13a0d4f3d34e08c3c9565f74704e9b87dc.
- Actual run: 48543416483, attempt 1; job 149141145513.
- Orchestrator: 36bd2e954ea0bb0a99c764d3eac8e4173e05e2f6.
- Workflow SHA256:
  d494cc5744e7c351f31d45287abc860eafc58c063394dd0d86ff69be88bbc06c.
- Incremental log: 4,874 bytes, SHA256
  18679a3aeb58c1bbd816bf9f4d48c03e39dabe35ddacbe9e0bf3c957a1217f87.
- Full original job log: 147,956 bytes, SHA256
  180470d5bae1826e128e8db2d422eb9d97b63e2856aaaea06679109da0e377ec.

The original failed source, compiler log, plan, summary, terminal API records,
readable index and workflow are preserved separately under original/. They
are literal originals. This note and PROVENANCE.json are derived records.
The full job log is preserved as five bounded literal parts under
original/full-job-log/, with an ordered byte-count/SHA256 reconstruction
manifest. Concatenation recovers exactly the 147,956 original bytes and the
original hash above.

The actual diagnostics are unknown identifier
`C.coefficients.background_smooth.fst.congr` at 108:8, unknown identifier
`C.coefficients.background` at 140:11, the resulting tuple expected-type
failure at 140:9, and six deterministic whnf timeouts at 117:38, 124:78,
130:83, 147:87, 163:82 and 181:88. Every timeout points to the final
`x` in a `RetainedReadoutAt` application before its proof body.
The run failed incrementally and did not produce a fresh owned-root audit.
Successful cache/admission or dependency progress is not compiler acceptance.

## Exact repair

The new owner has 244 lines and 12,696 bytes. Its SHA256 is
29d3bbb60fee514a818237d243af0f9b30aed1ec394e5c1c78b6983318f45a2f.
The exact old-to-new delta is source.diff, SHA256
64db6372a889033ae4d08c2887d1dfe250a18b99fbeb5005d336809c878ab67a.

Only eight source edits are made:

1. The feature-smoothness body names the original background as a typed
   bounded continuous function. It uses the public fully qualified
   `ContinuationSectionCoefficients.background` and
   `ContinuationSectionCoefficients.background_smooth` projections on
   `RetainedNativeChart.coefficients C`, then an explicitly typed first
   projection and the unchanged original `g.background_jet`.
2. The feature-derivative bound body names that same original background.
   It retains the exact norm bound from its second component and the original
   bounded continuous function norm, with typed intermediate terms.
3. At the six failed certificate applications, all existing model, family,
   weight, boundary, end, inclusion, chart and state indices are supplied
   explicitly by their original in-scope names. This includes the same
   `(C := C)` and `(x := x)`.

Reversing those two bodies and six application annotations reconstructs every
byte of the original 280197 source. The two structure definitions, every
field, all mathematical premises, every other proof body, imports, local
instances and the 4,800,000 heartbeat limit remain unchanged. No fresh chart,
state, parameter, radius, background, frame, norm or weight is selected.
The original state type remains exactly `StripW1p δ C.planes 4`.

The field projections exist in the original public coefficient record.
Their use is an implementation repair for actual failed identifier chains.
Explicit index application addresses the observed dependent-state elaboration
site; the exact unresolved metavariable is not available in the original log.
A new compiler run must determine whether these annotations eliminate the
timeouts. This source publication itself is not evidence that they do.

## Scope and authorization

The owner is frozen. The independent source/API/delta review passed and is
copied unchanged as independent-source-review.md from
b77baf8b48408b07bbebd7054844b6bf721f7b8c, Git blob
71431566ed295f73baa32c646f9d577e9b6171a7, SHA256
ecab83d18241dfd48f7a9a36b9b60bf38fc8d61e1b6b124f81a98f93f3dcaf54.
The review binds the exact research source checkpoint
4111e30e8fc7523b334664d6412cadcf382c1eba and explicitly makes no successful
compiler-repair claim. Root authorized a direct-d80 repaired proof checkpoint
after this independent PASS; the subsequent hosted retry remains separate. No compiler was launched for this candidate.
No structure field, hypothesis, conclusion, witness, weight, norm, heartbeat,
validation control, cache gate, workflow or other proof owner was changed.
The research branch is isolated from root's residual-evidence publication.
