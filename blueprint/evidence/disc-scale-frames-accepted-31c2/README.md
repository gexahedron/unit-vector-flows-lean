# Acceptance of the original retained disc-scale frame action

This publication promotes exactly
`face-pregluing--disc-scale-continuous-frames` from Open to Formalized. The
accepted mathematical source is PR 119 head
`7c5437510c8e23d97f8fcff31157587dfa9e7c5c`. The original successful execution
checked integration `8d7c92793c2cdb32e3654ae0fea3f22507e66087`, run
`48146402132`, attempt `1`. The later merge
`c920366c05d0904ac995f808b89d850b30dac08b` preserves the reviewed sources.
This metadata publication claims no new Lean execution.

The original mathematical statement, assumptions, prerequisites, title and
identity are unchanged. The original Open record is preserved in
[original-action.json](original-action.json). The machine-readable acceptance
record is [acceptance.json](acceptance.json).

## The mathematical contract that is accepted

For the same previously retained `W`, the construction gives local bounded
linear source identifications and target isometries at every original ordinary
face and local-S face, fixed node, and positive base scale. It covers the full
retained ordinary carriers at every stage, including the registered base stage,
and the full original local-S chord, side and face-fibre carriers. It does not
select a replacement section family or a different exponential chart.

The joint theorem `DiscScaleFrames.original_disc_scale_frames` assumes the
original `StageWeight` and the local-S range `0 < εL < π`. The ordinary family
uses that same stage weight; the local-S family uses its nonnegative weight
consequence. The individual local-S construction also states the nonnegative
weight explicitly. These are the original input data reviewed for this action.

`ordinaryFrames_source_eq` and `trineFrames_source_eq` identify the source
maps literally with the named `W.ordinarySourceMap` and `W.trineSourceMap`.
The resulting `DiscScaleFrameFamily` exports the following properties of those
same maps:

- The completed source maps are continuous linear equivalences and are the
  identity at the positive base scale. Their norms and inverse norms have a
  common local bound.
- The target maps are isometries between the actual conformally measured
  `L⁴` spaces, equal to the identity at the base scale, with forward and inverse
  operator norms at most one.
- The actual boundary-plane trace constraints are preserved in both directions.
- The physical value realization after source transport is continuous in the
  continuous-linear-map norm.
- A common closed ball in the fixed completed source lies in the original
  retained regions on a scale neighborhood. Joint continuity of the same
  compact tubes then gives continuity of the literal native maps for continuous
  state families in those regions.

These are local statements at each strictly positive base scale. The statement
does not infer uniform equivalence as the scale tends to zero. Equation
continuity, preservation of a nonzero equation centre, inverse estimates,
corrections, scale-zero collar arguments and curve counts are separate actions.
In particular, `face-pregluing--disc-equation-continuity` remains Open here.
No paper change was needed for this accepted frame action.

The precise exported declarations are in
[Main.lean](../../../JainFirst/Unconditional/DiscScaleFrames/Main.lean) and
[LocalChart.lean](../../../JainFirst/Unconditional/DiscScaleFrames/LocalChart.lean).
The source-audit entry lists their exact declaration names, source hashes and
material hypotheses.

## Independent review chain

The three retained reviews serve different purposes and are all needed:

1. The original
   [full-contract review](reviews/disc-scale-continuous-frames-20261208-2b0b-contract-review.md)
   checks the original graph contract and full same-`W` carriers against the
   implementation. Its historical source-only wording predates the completed
   compiler packet and is preserved verbatim.
2. The independent
   [final source-increment and raw-packet review](reviews/prerequisite-119-review.md)
   checks the later source changes up to the accepted `7c543751` head and the
   original raw evidence. Its final addendum identifies the remaining
   provenance and exhaustive-origin checks rather than silently treating a
   successful workflow as acceptance.
3. The independent
   [completed provenance and origin review](reviews/prerequisite-119-provenance-review.md)
   completes those checks with fresh official GitHub API queries, exact Git
   integration objects, byte-for-byte source binding, all originating
   declarations and all fresh receipts. Its
   [verification record](reviews/prerequisite-119-provenance/verification.json)
   and original API snapshots are retained.

The reviewers authored none of the prerequisite mathematics or its gate and
audit controls. The completed reviews were durably published at
`6a879b3d9f0368bb209bc967acde1ac1fa12bbcb` before this metadata change.
Historical API snapshots and reviews describe their actual observation times;
their premerge status text has not been rewritten. The separate
[merged-source check](merged-source-preservation.json) verifies all 24 exported
source, control and configuration files against the subsequent actual merge.

## Authenticated compiler and audit evidence

| Identity | Value |
|---|---|
| Mathematical head | `7c5437510c8e23d97f8fcff31157587dfa9e7c5c` |
| Original executed integration | `8d7c92793c2cdb32e3654ae0fea3f22507e66087` |
| Original checked first parent | `d8dd62302ee83fb0e9c72648119048fa10d132b2` |
| Original event base | `1b600651636d01100578d5cb33d41c2c0622703d` |
| Run / attempt | `48146402132` / `1` |
| Job | `147761454531` |
| Artifact | `16209155971` |
| Later source-preserving merge | `c920366c05d0904ac995f808b89d850b30dac08b` |

All 16 owned roots were freshly compiled with the pinned native Lean 4.36.0
compiler, warnings as errors, one worker, isolated fresh outputs, exit code zero
and stable inputs. The exact receipts cover 15 implementation origins and the
Audit root. All 96 owned output files were rehashed. The inherited inventory
contains 31,785 files and no owned output basename. The import reconciliation
checks 198 earlier fresh owned-output references, 442 borrowed project-file
references and 258 external package/toolchain references.

The actual-origin audit covers all 397 originating declarations across the
15 implementation modules, including 152 private declarations and all 120
required public heads. Each required head has the correct owner, kind and
visibility. The recursive axiom union is exactly
`{propext, Classical.choice, Quot.sound}`. The audit examines actual module
origins and includes private and generated declarations; it is not restricted
to a namespace spelling.

Borrowed dependency bodies were not included by the original scoped exporter.
The reviews check their recorded stability and repeated import hashes under
the unchanged common gate. This publication does not claim an independent
rehash of unavailable borrowed bodies or a second local compilation.

Convenient extracted copies of the original
[summary](compiler/summary.json), [plan](compiler/plan.json),
[strict results](compiler/strict-results.json) and
[Audit log](compiler/Audit.log) are retained. The complete original receipts,
sources, input inventories and fresh outputs remain inside the canonical packet.

## Exact original transport packet

The durable payload is the unchanged
[original artifact ZIP](original-artifact-48146402132.zip), Git blob
`aa93ee791fe4533e26eea7f233883a479fdce468`, size `6455072` bytes. Its three
members are the exact original `evidence.tar.gz`, `manifest.json` and
`evidence.sha256`. The original inner tar has not been recompressed or duplicated
as a second large payload.

| Bytes checked | SHA-256 |
|---|---|
| Original ZIP | `03c42fa37297002de978f1d30be3535d80ce50c8d8f7b02d3097b2a6191600fc` |
| Inner tar.gz | `0c677b577625001b4f0b8d2872e2d6e290f51a377aab77ce3c6fa361b3c1ed9b` |
| Original manifest | `513c27085e385caa9fa76fef35bc0a31402ae1df7e02419903b20a867ac75dcb` |
| Official job log | `0bd73c1e1180232358c3015e20e08d9a2dd35bf739b14ff87113b40528191a81` |

The extracted [manifest](manifest.json) and [checksum](evidence.sha256) are
byte-for-byte copies of their original ZIP members. The checksum names the
inner archive inside the ZIP. The
[official job log](official-job-147761454531.log) was freshly retrieved and
matches the hash from the independent provenance review. The ZIP digest agrees
with the official artifact API. Its inner tar contains precisely 142 listed
payload files plus the manifest, with no extra, duplicate, linked or traversing
member; all sizes and hashes match.

The official log retains its twelve original timestamp-only lines with trailing
spaces. These immutable upstream bytes are recorded explicitly in the
publication checks and excluded only from the metadata whitespace check; the
log's full SHA-256 must still match. No evidence bytes were normalized.

Official references:

- [PR 119](https://github.com/gexahedron/unit-vector-flows-lean/pull/119)
- [Original successful run](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48146402132)
- [Original checked integration](https://github.com/gexahedron/unit-vector-flows-lean/commit/8d7c92793c2cdb32e3654ae0fea3f22507e66087)
- [Subsequent source-preserving merge](https://github.com/gexahedron/unit-vector-flows-lean/commit/c920366c05d0904ac995f808b89d850b30dac08b)

## Publication scope and validation

This isolated metadata contribution changes only the frame action's status,
source citations and evidence text, the matching catalogue/source-audit entries,
this evidence packet, and the normal generated blueprint. All peer actions,
claims, mathematical sources, workflow and build controls remain unchanged.
The action's original statement, assumptions and prerequisite list are preserved.

The normal `python3 blueprint/build.py` rebuilds the actual `blueprint/index.html`
using the unchanged frozen layout. No freeze or relayout option is used.
[publication-checks.json](publication-checks.json) records the observed build,
exact changed-action scope, unchanged graph, frozen geometry, header, claims,
references, protected history and source bindings. The active graph retains
791 actions and 2,332 arrows. Its counts change from 598 Formalized, 189 Open
and 4 Conditional to 599 Formalized, 188 Open and 4 Conditional.

The equation-continuity action stays Open. Its readiness border is recalculated
by the normal builder because this frame prerequisite is now Formalized; that
visual readiness is not a claim that the equation-continuity proof has passed.
