# Source-contract review: original continuation physical phase slices

## Scope and verdict

This review is pinned to source commit `8e4387faff138bb0e49f86b512a3f37aca1b938e` in `gexahedron/unit-vector-flows-lean`, dated 2026-12-09. It concerns action `continuation-maps--breaking-phase-slice` and the 22 implementation roots / 186 declared public heads listed by that commit's contribution manifest.

The proposed generic signed construction matches the mathematical phase-slice contract at source level. It constructs a fixed physical test and reference chart, and then compares every later member of the same original family to that reference. It does not merely take a normalized physical covector or a smooth original frame field as an additional hypothesis.

**This is not final action acceptance.** Full fresh compilation and exhaustive axiom checks of the final integration are pending. The exact all-nine, same-selected-family attachment remains pending at this source pin. The blueprint action must remain open on the strength of this review alone.

Reviewer: `/root/paper_gap_audit`. Contributor disclosure: I authored `ComponentTest`, `ReferenceFrame`, `ReferenceCovector`, `ReferenceComponentTest`, and `CompactReference`. This is a separate review of the parent's integration and its relationship to the original action and manuscript. It is not an independent non-author acceptance review of my own five modules.

The companion [JSON record](source-contract-8e4387f.json) pins the Git blob and SHA-256 of every manifest root, the audit, manifest, toolchain/dependency files, manuscript, and blueprint. It records acceptance limits in machine-readable form. Later commits, including compiler repairs, require their own exact validation and are not silently included in this pin.

## Original mathematical target

The recorded action asks for a phase slice for each allowed nonstationary end component of an actual continuation breaking. One must choose a smooth physical covector along the end strip, with compact support in the open strip and pairing integral one against its longitudinal derivative. A fixed tubular inverse then gives a continuous physical phase near the strip. For every sufficiently long neck, this phase must pull back on the full original coordinate region to a nonzero continuous linear functional on that neck's original restored source. Its kernel is closed of codimension one. The functionals must vary continuously in dual norm after using the exact same source gauges already selected for the equation family.

The original weight, pregluing, coefficient/frame family, source planes, radius, strip data, full chords, boundary tracks and signs are retained. Thresholds may increase. Replacing the selected family by a new convenient family would not satisfy the action.

The manuscript passage reviewed is the local phase construction in `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, around lines 2883–2896 at this pin. Its smooth compact physical covector and inverse-tube phase are the relevant mathematical objects. The following claims about derivatives under translation, positivity, uniqueness of a phase-correcting shift and other analysis have their own obligations; this contribution does not certify them merely by establishing a phase slice.

## Construction and faithfulness checks

| Original obligation | Source mechanism | Assessment |
|---|---|---|
| A nonzero interior longitudinal derivative | `ComponentTest.exists_native_longitudinal_ne_zero` derives it from the actual native nonstationary strip's positive energy and its energy-density identity. | Genuine analytic reduction. No nonzero derivative point is inserted as an unexplained extra input. |
| A normalized scalar test in the actual fibre | The nonzero derivative is read by the supplied frame; the existing component bump/test construction gives nonnegative cutoff and pairing integral one. | Uses the same model fibre and actual derivative. |
| Smoothness of the supplied reference-frame reading | `ReferenceFrame` differentiates the actual spatial tube in its fibre direction and uses the ambient embedding's smooth left inverse. | Frame smoothness is proved from the original tube, not postulated as a free `hframe`. The ambient space is used in the proof and does not replace the physical test. |
| A smooth physical covector, rather than only smoothness on one tangent vector | `ReferenceCovector` proves recovery on every tangent vector and then intrinsic cotangent-bundle smoothness. | This all-vector step is essential. Smoothness of only the longitudinal evaluated field would not suffice. |
| Extension across the boundary of the reference window | The compact cutoff is supported inside the open window. The ambient covector is multiplied by the cutoff and extended smoothly; outside support it is zero. | The stronger proposed intrinsic statement is on the closed strip. No frame-centre identification outside the retained window is used. |
| Exact original signed centre | Compact and moving reference constructions use the original preglue plateau and the actual original tube centre. | Negative end uses `z.1 - R`; positive end uses `z.1 + R`. The transverse coordinate is unchanged. |
| A fixed physical phase for all large necks | Choose a derivative point, bounded open window, then one reference neck `R0` and its actual augmented tube chart. | The quantifier order is correct: one reference test/chart is fixed before quantifying over later necks. |
| Full original coordinate radius | Reference chart existence is applied to the actual original tube and its original coefficient radius. | There is no unrecorded shrinking of the original coordinate region in the proposed conclusion. |
| Exact nonlinear pullback | Signed comparisons and full-fibre readout naturality identify every original fibre point with the fixed reference chart. | A first-order or zero-section identity would be insufficient; the current generic statement correctly exposes the stronger nonlinear premise. |
| A nonzero linear functional and codimension-one slice | `ReferencePhase`, `CompactPhase`, and `MovingPhase` use the normalized test and the weighted source component API. | Normalization supplies a real nonzero witness; the kernel result is substantive. |
| Continuity on the original local source gauges | The actual frame comparison is shown continuous from retained feature continuity, then transported through a supplied continuous weighted source-gauge family. | The remaining attachment must use the exact gauges already selected for the original equation family. |

The tube chosen at `R0` is centred on the preglue globally, and agrees with the physical end strip on the translated bounded window. This is sufficient: the test and inverse-chart evaluation use only that window. It does not require the entire preglue to equal the component strip.

The reference covector is a section of the original strip's cotangent bundle. It is not just a scalar functional on a frozen fibre. The all-tangent recovery identity is what identifies the smooth ambient construction with this literal physical covector on the support. The generic `OriginalReferencePhase` then retains the actual test, chart, centre relation, normalization and compact support.

## Assumptions that are still explicit

The generic construction takes one fixed original compact or moving frame family. Its nonlinear comparison step still requires full-fibre readout naturality. In the compact case this is represented by clock-independent displacement readout; in the moving case the law says that matching the relevant time, position and frame-vector data produces the same physical base readout. The law is needed throughout the original admissible ball, not merely for the derivative at zero.

Dual-norm continuity still requires continuity of the actual retained feature/background fields. The current generic statements also take a continuous weighted source-gauge family. These assumptions are appropriate interfaces, but the action is only discharged when the precise equation-continuity selected data supply them without changing any witness.

Nonstationarity is an explicit assumption on the actual native end strip. It matches the allowed isolated autonomous end component used in the manuscript. A raw generic `BreakingIndex` may contain stationary strips; the final all-nine theorem must not silently interpret every raw index as an allowed nonstationary breaking. The assumed nonnegative weight is implied by the intended original small positive weight.

## Compilation and evidence limits

At review time the exact `ReferenceFrame` source with SHA-256
`929556419edab2e31c1858a00e2d529613703de6c55459881b96c424b4636104`
passed an actual Lean 4.36 diagnostic with warnings as errors, stable original dependency receipts and all six fresh outputs. The receipt directory was
`/home/agent/jain-0b33-validation/diagnostics/1796816308727771787`.

This is useful evidence for the analytic core, but it does not certify every root at the pinned integration. `ReferenceCovector` and the full consumers still require exact compiler checks. A successful inherited cache load, a valid cache receipt, a declaration count, or this source review alone does not establish mathematical acceptance.

Final acceptance needs all of the following:

1. Fresh checks of every exact implementation root and the exhaustive actual-origin/public-head/recursive axiom audit on the final source revision.
2. Actual full-fibre naturality and retained background/feature continuity for the exact equation-continuity selected compact and moving families.
3. Instantiation on every required actual allowed breaking, with the original weight, radius, families and the exact local source gauges retained.
4. An independent non-author acceptance review, with the source commit, CI run and attempt, cache/checkpoint provenance, and stable input/output receipts published together.

## Manuscript recommendation

No manuscript change is justified by this source review. The normalized physical-covector and local inverse-tube construction follows the paper's intended objects, and the reference-neck choice has the required fixed-before-all-later-necks quantifier order.

The contribution must be described as a reduction of the physical phase-slice gap to explicit original-family compatibility and continuity interfaces, until those interfaces are attached and the final compiler/audit gates pass. It must not be presented as a proof of the paper's separate weighted translation-kernel, translation-derivative positivity, local phase-orbit uniqueness, Fredholm, regularity, or correction claims.
