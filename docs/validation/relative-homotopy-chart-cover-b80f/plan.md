# Retained relative homotopy: countable native zero chart cover

## Original contract and scope

Source baseline: `30dfdad5fc88cc08436c3f1e4a98f24134aad287`.
Claim: [#207](https://github.com/gexahedron/unit-vector-flows-lean/issues/207).
One action: `continuation-analysis--parameter-chart-cover`.

The goal is to select countably many of the existing local joint native zero
charts covering every positive-neck native solution, over the retained required
families, stages and complete chord pairs. Each selected chart retains the
original section, state norm, weight, trace planes and physical readout. Its
correspondence must preserve the literal compactified map, geometric neck and
both relative Hilbert directions.

The native carrier will be a subtype of
`(Real × (HilbertParameters × HilbertParameters)) × C(Square, Target)`.
Its topology is the original product and compact-open topology. Second
countability follows from the actual Hilbert parameters and compact source,
not from an assumed countable atlas. Positive source restrictions are open in
the full real parameter line. The face at zero remains a relative boundary
problem and is not included in this open-cover claim.

The local joint zero correspondences are precisely the unfinished output of
`continuation-analysis--parameter-sections`. The cover theorem will keep that
input explicit; a conditional reduction does not prove the joint chart
producer or the later transversality theorem.

## Implementation and validation

Use only additive modules under
`JainFirst/Unconditional/RelativeHomotopyChartCover/`. Separate the native
carrier topology, positive local-chart restriction, countable extraction, and
same-family application. Keep one uniquely named contribution manifest with
all implementation and exhaustive audit roots. Do not edit the umbrella or
pinned build controllers.

Use `tools/lean/local_ci.py` and a compatible verified cache. The existing
Lean 4.36.0 Linux compiler is available read-only; a large project cache is
not assumed. Inspect the exact dependency closure before any bounded local
build. Fresh owned-root checks, complete axiom/type coverage, and an
independent review against the original contract are required for acceptance.

## Coordination

The root owns integration and original native family attachment. A proof
subagent owns the generic local-chart restriction and extraction module.
Separate agents own validation and independent mathematical review. Existing
joint-section claim #170, identity-face claim #204 and other continuation
gluing claims retain their ownership.

No Lean compilation, proof acceptance, or blueprint status change is claimed
by this initial checkpoint.
