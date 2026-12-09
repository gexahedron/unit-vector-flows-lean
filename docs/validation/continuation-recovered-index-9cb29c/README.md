# Continuation recovered index: proved reduction and remaining atlas attachment

This contribution proves full index one for the original completed continuation
derivative at sufficiently small corrections, and constructs an actual native
coefficient section whose linearization is exactly that derivative.

The original blueprint action `continuation-maps--breaking-recovered-index-one`
remains **Open**. Its requested identification with
`RetainedNativeChart.stateLinearization` is a further obligation. This
contribution does not assert completion of that action or an unconditional
proof of the paper's gluing theorem.

- Coordination: [issue #149](https://github.com/gexahedron/unit-vector-flows-lean/issues/149).
- Contribution: [PR #150](https://github.com/gexahedron/unit-vector-flows-lean/pull/150).
- Frozen source: `acebf497e0c0b448596740d74eec7d48cf442302`.
- Integrated main parent: `a6f4f2b55c2d6cd003b29fa705de8f30fc14506a`.
- Manifest: `ci/lean/contributions/continuation-recovered-index-20261209-9cb29c.json`.

## Mathematical result

Let `F` be the supplied original restored completed section, `L = DF(0)`,
`phase` its original nonzero real phase, and `Q` its original full-source right
inverse. The inputs retain

\[
LQ=\mathrm{id},\qquad \operatorname{range}(Q)=\ker(\mathrm{phase}).
\]

The code constructs the slice equivalence directly from this same `Q`.
Its inverse is `Q` with its codomain restricted to the phase kernel. Reinclusion
is literally `Q`, and the inherited operator norm is exactly unchanged.
The restriction of `phase` to `ker L` is a linear equivalence with the real
line. Full surjectivity, Fredholmness and index one follow.

For the original nonlinear remainder `N(x) = F(x) - F(0) - L x`, the existing
two-point quadratic estimate implies

\[
\|DF(b)-L\|\le 2C\|b\|.
\]

If the supplied inverse bound is `B` and `2 B C ||b|| < 1`, invertibility on
the same phase kernel persists. This derives full Fredholm index one at `b`.
`Framed.lean` obtains every nonlinear estimate from the existing fixed
coefficient data of the actual `FramedSectionAt.sectionMap`.

The supplied exponential correction bound makes these conditions hold on one
later neck. A finite collection of original family tails has a common later
neck. The frames, phase, inverse, corrections and physical recovered maps are
retained throughout.

## Actual native section at the recovered map

For the same correction value `xi`, the new physical tube is
`T_b(z, x) = T(z, xi(z) + x)`. It has the same weighted completed source and
the same moving trace planes. Its compactified maps and tangent frames are
identified with those of the original tube at `b + x`, including the full
endpoint paths.

The bounded first derivative of `xi` is derived from the native recovery's
existing full end jets, the original bounded feature jets, and compact
coercivity of the injective vertical derivative of the original readout.
There is no added bounded-coordinate-jet premise.

The actual shifted coefficients are

\[
G_b(z,x)=G(z,\xi(z)+x),\qquad
H_b(z,x)=\partial_s\xi(z)
 +G(z,\xi(z)+x)\partial_t\xi(z)+H(z,\xi(z)+x).
\]

Both derivative terms are retained. The new local index chart uses half the
remaining coordinate margin to obtain an open coefficient domain. The
original source norm, pregluing region and chosen correction are preserved.

The new completed section is the existing canonical `spatialSection` built
from these actual coefficients. Physical residual identities prove equality
with the translated original section on the smooth core; continuity and
density extend it to the whole local completed region. Thus

\[
L_{\mathrm{native}}=DF_{\mathrm{original}}(b).
\]

The main consumers in `OriginalInverse.lean` are:

- `exists_actual_native_index_one_of_original_rightInverse`;
- `exists_actual_native_index_neck_of_original_rightInverse`.

They consume the original right inverse and its norm bound directly. Their
conclusion supplies actual `RecenteredFixedCoefficients`, with its canonical
native state linearization Fredholm of index one.

## Exact remaining original obligation

The original action explicitly asks for the index of the retained continuation
atlas. `RetainedNativeChart` includes the original full Hilbert parameter
family and a homeomorphism of its full local zero set with a native
continuation neighbourhood. The new fixed-datum coefficient record does not
yet supply those data or compare its index with that retained chart.

A concrete route is to preserve the physical readout and frame-jet
certificates already emitted by the original chart constructors, build the
two actual bounded inverse `StripFibreMap`s, and prove the continuation
first-jet intertwining and exact moving trace identities. The existing
`fredholm_index_stripJetOperator_of_fibreGauge` theorem can then supply the
index comparison. The gauge bounds and intertwining must be proved from
those original data. Equality of centre maps alone does not establish them.

The phase inverse, coherent correction family, native recovery and its end
jets remain explicit inputs from their separately owned predecessor actions.
The final original paper-carrier and retained-atlas statement is not claimed.

## Review and verification

The contribution has 17 implementation roots and three audit roots. Its
exhaustive audit checks 217 actual-origin declarations, including 45 private
declarations, with 96 required public heads and nine expanded contract bodies.
The recursive axiom set is exactly `propext`, `Classical.choice`, `Quot.sound`.

Source and actual-type reviews are in `analytic-contract-review.md`,
`native-contract-review.md`, `actual-type-review.md`, and `audit-review.md`.
`integration-review.md` verifies preservation of all peer sources and all
blueprint records, including the unchanged Open status of the original action.

The unchanged common strict checker passed **20/20 fresh roots** at the frozen
source, using real Lean 4.36, one worker, warnings as errors and a 4000 MiB
budget. All measured inputs stayed stable and all 120 owned compiler facets
were produced afresh. The first 3000 MiB run had memory failures and is
excluded from accepted results; its history is preserved separately.

`evidence-independent-review.md` records the independent execution and archive
review. It verifies the original checker/gate, the compiler hash, all fresh
source/log/output bindings, and the qualified inherited inputs. The packet
also preserves 13 freshly built prerequisites and provenance for 3,082 reused
dependencies. Those 3,082 cached dependency bodies are not included or counted
as fresh outputs.

The exact 19,048,985-byte evidence archive is preserved in ten binary parts.
`publication.json` records each part's SHA-256 and Git blob identity.
The complete archive SHA-256 is:

```text
b73e6487e299bdb9e3c495021de15c7c9d903755f7d5f70567f2550714d6852f
```

Restore and verify it without executing any archived content:

```sh
python3 docs/validation/continuation-recovered-index-9cb29c/restore_evidence.py \
  --output /tmp/continuation-recovered-index-evidence.tar.gz
python3 docs/validation/continuation-recovered-index-9cb29c/verify_evidence.py \
  /tmp/continuation-recovered-index-evidence.tar.gz \
  docs/validation/continuation-recovered-index-9cb29c/certificate.json
```

To rebuild the owned contribution in an isolated checkout of the frozen source:

```sh
python3 tools/lean/ci.py plan --base a6f4f2b55c2d6cd003b29fa705de8f30fc14506a \
  --contribution ci/lean/contributions/continuation-recovered-index-20261209-9cb29c.json
python3 tools/lean/ci.py build --plan .lean-ci/plan.json --fresh \
  --jobs 1 --memory-mib 4000
```

The original pinned toolchain and dependency lock apply. Matching cached
dependencies accelerate this rebuild; all owned roots are freshly elaborated.
Compiler acceptance and source/axiom review do not close the remaining
mathematical atlas attachment.

## Separate norm mismatch found during target selection

`disc-norm-review.md` records an existing obstruction to uniform right-inverse
bounds in the original unsubtracted measured disc norm on an existing ordinary
face. Restriction to a closed normalization kernel with its inherited norm
does not remove the obstruction, since reinclusion would give a uniformly
bounded full right inverse.

The manuscript does not prescribe that norm. The review therefore identifies
a repair needed in that analytic formalization setup. It makes no claim that
the paper's geometric gluing theorem or Jain's conjecture has been refuted.
The manuscript is unchanged.
