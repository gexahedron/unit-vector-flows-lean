# Independent original-contract and manuscript source review

## Decision and immutable scope

**Source review accepted; compiler and executable evidence acceptance pending.**

Reviewer: independent `gap_review` subagent in session `400cb0731480`.
Published reviewed proof commit: `60eda3ea38c68bd4ac5229eb0c868a0899e0c2eb`
in [PR #138](https://github.com/gexahedron/unit-vector-flows-lean/pull/138).
Original action read from claim base `15b84f3128d3928a8d1b982f52c0acd09f445df1`.
Action: `face-pregluing--disc-coherent-finite-energy`.

The initial local review used commit
`906a28b4f0ebed4e766e8518b605b59d99c25078`. Independent `git rev-parse`
and `git diff` checks confirmed that this local commit and the published
commit above have exactly the same tree
`3882d93fa976d1204496f0ab7b3ef00188c1610f`, with an empty diff. The source
review and hashes therefore bind the published immutable proof directly;
the different commit identity does not substitute different source bytes.

This review covers all five new implementation modules, the reused unchanged
local-S implementation, the exhaustive audit source, and the single-action
contribution manifest. Each reviewed working-tree source matched the named
proof commit byte for byte. It does not claim that Lean has compiled these
sources, that the audit has executed, or that a blueprint status is accepted.

## Original contract

The original statement is:

> For the coherent disc correction family C, for every face of the complete
> face carrier of Q and every 0 < ε ≤ ε_C, the original energy density of the
> tube map g_ε of the zero x_ε is integrable on the open strip.

Its original assumptions are:

> Use the same literal tube maps of C, with the smoothness and original
> physical equation supplied by the two recovery children, the original
> positive end-weight rate and both full chord paths. Integrability is for
> the original stripDensity. Native Strip membership, finite energy and a
> different completion are not additional premises.

The three unchanged prerequisite IDs are:

- `face-pregluing--disc-coherent-corrections`
- `face-pregluing--disc-coherent-smooth-recovery`
- `face-pregluing--disc-coherent-physical-equation`

The complete original node record has canonical JSON SHA256
`3f3071c0f38d5d172f3cfa9fe35b88124e418755d852ce3f1d6d1ff59ac9e69a`.
Canonicalization is UTF-8 JSON with `ensure_ascii=False`, `sort_keys=True`,
and `separators=(',', ':')`. The record was read before any status promotion.

## Mathematical implementation

### Ordinary stages, including the empty stage

`ordinary_measured_finiteEnergy` proves a stronger implication than needed:
every state in the original measured region whose literal physical map is
smooth on the closed strip and solves the original pointwise equation has
integrable original energy density. Once those two recovery conclusions are
supplied, this implication does not need the nonlinear-zero hypothesis.

The proof has four substantive steps.

1. `ordinary_preglue_longitudinal_memLp_two` proves that the original
   preglue's actual ambient longitudinal derivative lies in L². The map
   equals the full original stationary Hamiltonian chord outside the
   insertion window. The argument correctly compares with that
   time-dependent chord; it does not assert that the physical map is
   constant in transverse time. The remaining insertion window is compact.
2. `ordinary_tube_value_smooth_of_physicalSmooth` derives smoothness of the
   same weighted coordinate from physical-map smoothness. The actual
   `compactTube` equality supplies its finite ambient readback. The original
   tube-frame inverse proves vertical injectivity throughout the retained
   radius. No smaller fibre ball or extra coordinate-regularity premise is
   introduced.
3. `ordinary_native_longitudinal_memLp_two` uses the original positive
   weighted W¹,⁴ state to obtain unweighted L² coordinate values and
   longitudinal derivatives. The original bounded feature derivative is
   controlled by `exists_ordinaryDisc_native_background`. Subtracting the
   centre before differentiating the finite ambient readout makes the
   bounded background term multiply the displacement. There is no positive
   constant error being integrated over an infinite strip.
4. `sphereProduct_stripFiniteEnergy_of_longitudinal_memLp` turns this
   actual longitudinal L² statement, physical smoothness, and the original
   equation into integrability of the original `stripDensity`.

The measured-to-native step uses `Q.sourceEquiv.symm` for the supplied state
and the exact `Q.native.map_eq`. It does not choose another state or physical
map. The original rate δ remains unchanged. The final integral uses the
original restricted Lebesgue measure on `Floer.openStrip`, not the measured
target norm or conformal measure.

Every finite ordinary stage is quantified, including `s = ∅`. The explicit
`StageWeight` is the original retained-weight hypothesis, and
`retainedNativeDiscAxes_hamiltonian` handles the existing base-axis branch
and the nonempty-stage branch without a new proper-stage hypothesis.
Auxiliary stationary strips are used only to estimate the preglue centre;
native membership of the unknown corrected map is never assumed.

### Local-S datum

The contribution credits and reuses the unchanged existing theorem
`RetainedJointOriginalDiscW.actual_trine_measured_zero_finite_energy` from
`CompletedTrineFaceWMeasuredZeroFiniteEnergy.lean`. It applies to every
supplied regional zero of the same original measured local-S section.
The original range assumptions `0 < εL < π` are preserved.

No alternate disc representative, frame, completion, scale, node, endpoint,
or weight is selected. The local-S implementation derives its own smoothness
and physical equation from the original zero and therefore needs fewer
recovery hypotheses than the ordinary consumer.

### Direct consumers for the original per-datum families

`Family.lean` contains only four transparent source/family abbreviations.
`OrdinaryState` and `TrineState` name the exact original measured sources.
`OrdinaryStateFamily` and `TrineStateFamily` quantify over the entire
corresponding original face carrier at an arbitrary supplied scale bound,
with the attaching-node assignment fixed before the scale.

`ordinaryFamily_finiteEnergy` and `trineFamily_finiteEnergy` apply the
individual theorems to each supplied state verbatim. Each datum has its own
scale and nodes; there is no obligation to construct states of other
required data or to find a common scale across all ordinary and local-S
families. The state selection is never replaced. A coherent correction
family supplies these functions and hypotheses by forgetting unused
inverse, uniqueness, size, slice, and continuity information.

The consumers quantify over all `0 < ε ≤ scale`; they do not prove existence
of a correction family. Allowing an arbitrary real scale in these
implications is harmless: the positive scale of the original coherent
family is a specialization. The result asserts finite energy at each fixed
positive scale, with no uniform-in-scale energy estimate claimed.

## Manuscript review

Reviewed manuscript:
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256
`f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.

The §3 Floer discussion, around lines 768–834 of this exact source, uses
the equation `u_s + J(u_t - X_H) = 0`, ordinary broken/disc boundaries, and
fixed-index energy. The weighted-chart argument around lines 2884–2914
uses positive exponential W¹,ᵖ coordinates with p > 2 and invokes elliptic
regularity plus the weighted end estimates to conclude that nearby zeros
define finite-energy strips.

The present contribution implements the finite-energy part on the concrete
original disc-face tubes. It preserves the manuscript's Hamiltonian and
energy conventions. No manuscript amendment is indicated by this action.
This conclusion is scoped to the finite-energy implication and is not an
acceptance of the remaining correction, collar, compactification, or full
Jain-conjecture arguments.

## Audit and build-manifest source review

The contribution manifest names exactly the claimed action and seven fresh
roots: six implementation roots and the separate Audit root. The six actual
implementation origins are the five new modules and the credited existing
local-S energy module. No source/control configuration or peer proof was
changed by proof commit `60eda3ea38c68bd4ac5229eb0c868a0899e0c2eb`.

`Audit.lean` requires direct public and import-all visibility of every
origin. It checks actual module ownership, public export visibility,
declaration kind, and closed elaborated types for 14 required public heads:
ten theorems and four definitions. All 13 explicit new public declarations
in the five new implementation sources occur in this inventory, together
with the credited existing local-S theorem.

The audit prints the complete elaborated types of those 14 heads with a
large rendering budget and rejects the finite-budget omission marker.
It also prints and checks the closed bodies of all four source/family
abbreviations. These body audits expose the literal W, datum, source,
carrier, node, scale and state quantifiers relevant to the contract.

For recursive axiom checking, the audit enumerates all declarations whose
actual originating module is one of the six origins, including private and
generated declarations. Each declaration's recursive axioms must be confined
to `propext`, `Classical.choice` and `Quot.sound`. Empty or duplicate origin
inventories and duplicate required heads are rejected. This is a review of
the audit's source policy; actual declaration counts and successful audit
results remain unknown until it executes.

The inspected proof sources contain no `sorry`, `admit`, new axiom, or unsafe
declaration. Source inspection does not replace recursive axiom execution.

## Reviewed source inventory

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscFiniteEnergy/OrdinaryCentre.lean` | `bac68bf77902c60153dd292cb931590d234e6cc027ae59fd0960a97900f9ac12` |
| `JainFirst/Unconditional/DiscFiniteEnergy/OrdinaryGeometry.lean` | `220e26d62dfca9def33f521f2a3c76e6cc156cd7324dbfc155f1333b1c8cbdf0` |
| `JainFirst/Unconditional/DiscFiniteEnergy/OrdinaryEnergy.lean` | `89e8346929f60bd046145be4a03192da9d069c0b4466db5b27690e0394431433` |
| `JainFirst/Unconditional/DiscFiniteEnergy/Family.lean` | `0892fd23cbf05b73b086adf019bc6e1fc7a0ef77c0f8d2310f0b5fbb1e39126a` |
| `JainFirst/Unconditional/DiscFiniteEnergy/Consumer.lean` | `3e4f6e7c45a6a9bcc3a8962a248cacc81b2ffe5164f63196c2c8a9f72b35d973` |
| `JainFirst/Unconditional/DiscNonlinear/CompletedTrineFaceWMeasuredZeroFiniteEnergy.lean` | `073a45a0a7a2e4c3be6a55db343bb25ab72bac79811bdc44e1c1437e3f7a56ae` |
| `JainFirst/Unconditional/DiscFiniteEnergy/Audit.lean` | `c7d2f14afeb939868c359b2e2b0e6bccb0ca12c4b7567dcabd72e459164347a4` |
| `ci/lean/contributions/disc-finite-energy-20261209-400c.json` | `7c8fd05909fcbcc9ae78b285b85a12b571e92c572e384c2a255f8ccf5b67d10a` |

## Remaining acceptance boundary

The original-contract, manuscript, consumer-interface and audit-policy
source reviews pass for the exact saved revision above. The action stays
Open while fresh strict checks, the exhaustive audit transcript, and
independent executable-evidence review are pending. Any compiler repair
must be checked against this immutable source inventory before this review
is carried forward. Compatible dependency-cache reuse grants no proof
acceptance and does not permit borrowing the owned fresh-root outputs.

Correction-family existence, physical/smooth recovery prerequisites,
uniform inverse construction, energy convergence, native collars and the
full theorem remain separate obligations.

## Namespace elaboration repair reviewed after the initial snapshot

The next source revision adds exactly `open JainFirst.Analysis` to
`Family.lean` and `Consumer.lean`. Both files name `HilbertParameters` from
that existing namespace in their section variables. Independent diff
inspection found no statement, hypothesis, conclusion, proof-body, import,
audit-policy or manifest edit. Removing the single added line from each
file reconstructs its exact source bytes at
`60eda3ea38c68bd4ac5229eb0c868a0899e0c2eb`.

This namespace-only source repair is accepted. It is not a compiler pass,
and the complete elaborated types must still be inspected in the executed
audit. The initial immutable inventory above is preserved as the original
review baseline. The repaired current source identities are:

| Source | Repaired SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscFiniteEnergy/Family.lean` | `95eb3400260f3f66d46a241724d0049a032aec99cfa8fd7fb5f51f45b25bee38` |
| `JainFirst/Unconditional/DiscFiniteEnergy/Consumer.lean` | `22be5005855550e265d1f2276d9baef776d3111dc8f448e3c27a7affc81a329f` |

For this namespace-only repair phase, all other implementation, audit and
contribution-manifest hashes remain those of the original reviewed
snapshot. The additional section-variable repair below updates the
geometry hash separately. A subsequent published commit must be bound to
the complete repaired inventory before executable acceptance.

## Explicit section-variable types reviewed after the namespace repair

`OrdinaryGeometry.lean` expands exactly three section-variable declaration
types to their literal existing definitions:

- `Fibre` becomes `Dart E → EuclideanSpace ℝ (Fin 2)` in `planes`.
- `Iₛ` becomes `sphereProductModel (Dart E)` in the supplied tube `S`.
- `Planes` becomes `mixedStageCompatibleCoreSpatialPlanes G φ axes m T`
  in the equality `hplanes`.

Independent diff inspection found no theorem-body, import, option, radius,
domain or mathematical hypothesis change. Replacing those three explicit
types by their original local notation reconstructs the exact geometry
source at `60eda3ea38c68bd4ac5229eb0c868a0899e0c2eb`. This source repair is
accepted; the intended mathematical types and all proof arguments are
preserved. The repaired geometry SHA256 is
`6c3ed898250446ad99fecdef667d9076db89609d630f5bee6a8189daed6871bd`.

The saved tiny diagnostic is
`docs/validation/disc-finite-energy-400c/notation-diagnostic.json`, SHA256
`b8152b8ee5500ba6f55ce3fc243ca1f16570be2978d3fa415aceb16a84c5e6c2`.
The reviewer independently hashed the compiler binary and both diagnostic
sources, then reran both recorded commands with the pinned compiler,
`-j1 -M256 -DwarningAsError=true --stdin`. Exit codes and complete stdout
and stderr matched the saved record exactly: captured section-local
notation produced `declaration uses sorry` and `sorryAx`, while the
identical explicit section type succeeded and had no axioms. The compiler
SHA256 was
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

This diagnostic verifies the declaration-hygiene issue and proposed form
of repair. It checks no project proof root and grants no proof or audit
acceptance. The original source scan for explicit `sorry` remains true;
this diagnostic explains why a clean source scan alone is insufficient.
Fresh strict compilation and recursive axiom audits are still required.
