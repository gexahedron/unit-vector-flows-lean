# Repairs after the cee compiler check

This checkpoint follows proof head `cee136d977bd9c9c46adda60ca131d9a7e504fee`
and scoped run [48449489668, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48449489668).
The actual checked merge was `3ef18e361da6f544a9eff458bee1cbac8a91bb72`,
with parents `30dfdad5fc88cc08436c3f1e4a98f24134aad287` and the proof head.
The event's older base `a288d3696904c763b280d842895a7d1d955650ad` is recorded
separately. The check failed; this document does not accept its repaired successor.

## Actual compiler result

Eleven owned implementation modules built cleanly in Lake: CompactImage,
Curvature, DensityComparison, EnergyQuadratic, FamilyContract, NeckLimit,
Preglue, Readout, SpliceIntegral, VelocityL2 and WeightedL2. CompactImage,
Readout, VelocityL2 and Preglue are newly clean compared with the preceding
46ff check. The new run exposed one error in CoefficientCompact and seventeen
in PreglueEnergy. Several PreglueEnergy errors are consequences of its first
namespace-open parse error. There were no Lean warning headers.

The seven downstream implementation modules were blocked. The strict fresh
checks and exhaustive Audit were not reached. The inventory remains twenty
implementation roots plus Audit, ninety-one required public heads and eighteen
complete definition-body dumps. These counts are requirements, not successful
audit results.

## Source repairs

| File | Previous SHA256 | Repaired SHA256 |
|---|---|---|
| CoefficientCompact.lean | `0c2aa5b9980cd72760133e0349751d1052945196158daff1bde794c786cd8c45` | `fa44a2cdc2286db4499222c2ed8e1cf1692cad86cbece1160f44737d72d7b0e3` |
| PreglueEnergy.lean | `329d1baee106e55c097b9772a8de4affc88082696fe0073e790d509546dd07cf` | `c559304e6b5734441c65be56ca2303b58229647b89f604d76b26e2c912cbbb10` |

CoefficientCompact supplies the source type, target type, function and set
explicitly to `Metric.uniformContinuousOn_iff`. The exact locked Mathlib
declaration has these four argument names. This resolves the application that
otherwise leaves the metric-space parameters undetermined while comparing the
already known product and continuous-linear-map uniform spaces. It changes no
continuity statement, norm, instance or estimate.

PreglueEnergy imports the existing private `stripClosed_mem_nhds` directly from
its owning module, `JainFirst.Native.BlockF2ClosedCore`, and puts its selective
namespace opening in a separate command. The existing lemma says that the
closed strip is a neighborhood of every point of the open strip; its original
proof uses the open interval preimage under the second projection.

Four translations of limits at infinity use the locked
`tendsto_atTop_add_const_right` and `tendsto_atBot_add_const_right` APIs. The
previous dot methods apply to finite neighborhood limits. Both zero-translation
energy branches now simplify product zero explicitly. Both collar branches
prove the second-coordinate equality of the translated point explicitly and
then apply the original collar coefficient identity. No correction state,
collar, cutoff, phase, threshold, energy definition or hypothesis is replaced.

Root and independent reviewers checked both complete diffs against the actual
diagnostics and locked APIs. All eight theorem headers in PreglueEnergy are
byte-identical to the parent, and CoefficientCompact changes only the indicated
application arguments. No admission, extra hypothesis, linter suppression or
gate relaxation is introduced. These are source reviews; compilation is pending.

The producer helper changes only the two source hashes above. Its new SHA256 is
`a5f7b40932f025f4c6ea6044bf57bd920bac516650f3aad3bc9243e0c7afb58e`.
All twenty-eight entries in its pinned-source map match the current local
files. Its executable logic, the scoped workflow, common build controls,
contribution manifest and exhaustive Audit are unchanged.

## Complete original failed evidence

The original provider artifact is preserved under `hosted-cee/`, including
`original-artifact.zip`, `evidence.tar.gz`, `evidence.sha256` and `manifest.json`.
The original ZIP is 86,404 bytes, SHA256
`91eb72a660eb98f87c750bca12c4bd32039d431a92f1869ea4f42208d01dec02`.
The inner tar is 75,970 bytes, SHA256
`c25b6079117e19029635e287104427030b747d62dc093fb99c3a74711170536a`.
It contains the manifest and all thirty-four original payload files.

The full provider journal is 213,036 UTF-8 bytes, SHA256
`0c6a022914e81c507bcca85ed865d6bed431fd8a0692b61ee58c6ab3fba99a04`.
Authentic run, job, artifact and checked-merge records are preserved alongside
the journal and receipt. Readable copies of the incremental log, plan, summary
and donor receipt are included. Every original payload, including all captured
source and control bytes, remains available in the original archives.

Independent review matched the downloaded ZIP to the provider artifact digest,
the inner checksum and complete inventory, every payload hash, all thirty
captured source/control files to immutable cee Git contents, and the full
journal byte-for-byte to a fresh provider retrieval. The receipt explicitly
records failure, no strict/Audit acceptance and the action's Open status.

The runner restored the authenticated full donor after an owned-cache miss.
It saved 3,073,996,858 bytes of incremental progress at 02:18:08 UTC under the
checked-merge cache key. The cause of the cache miss is not established.
Cached progress never replaces fresh owned-root or original-contract checks.

The restored local workspace also recovered the preceding 46ff run's original
ZIP, inner archive, checksum and manifest. They are now preserved under
`hosted-46ff/`, with `original-archive-recovery.json` describing this supplemental
verification. The earlier failed journal and receipt are preserved unchanged.

## Supplier coordination and remaining boundary

The physical-equation source handoff is recorded in
[claim 144, comment 7572336505](https://github.com/gexahedron/unit-vector-flows-lean/issues/144#issuecomment-7572336505).
The peer's arbitrary-supplied-family physical-equation theorem matches our
literal map equation after unfolding the native residual. It uses the same
weight, frames, states and threshold. This is source compatibility with the
peer's recorded revision, not acceptance of that peer's original artifact.

The coherent-corrections handoff is recorded in
[claim 192, comment 7572389424](https://github.com/gexahedron/unit-vector-flows-lean/issues/192#issuecomment-7572389424).
Our universal consumer can be instantiated at the producer's actual continuous
retained family. Its final restricted family supplies the same correction
states, rate, constant, threshold, region membership and original section zeros.
Its supplied finite allowed carrier, phases and inverses remain its own
prerequisites. No finiteness of all parametrized strips is inferred.

No combined adapter is claimed compiled by these handoffs. Peer ownership is
preserved. The original action stays Open, with its original five prerequisites,
until successful exact-source checks, exhaustive audit and independent original
contract/evidence review. The blueprint and frozen layout are unchanged.
