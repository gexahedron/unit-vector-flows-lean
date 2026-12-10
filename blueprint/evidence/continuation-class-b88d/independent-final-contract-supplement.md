# Independent mathematical contract review: continuation level classes

Review date: 2026-12-10. Scope: the sixteen implementation roots listed by `ConservationB88dAudit.lean`. This is a source-contract and paper-fidelity review, not a build result. Compiler acceptance, exhaustive actual-origin axiom output, and exact-source fingerprints must be read from the separate executable evidence. The action `continuation-maps--level-class-conservation` remains Open.

## Paper obligation

The reference is `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` at main commit `9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec` (paper blob `989aa144cb30cfc23a40119ad34f10212b403f1c`). Lines 653–661 define compactified-strip labelled classes and their addition under sewing and disc attachment. Lines 1236–1250 place the moving comparisons in one compact window and explicitly use the fixed lower coefficient label `ℂ × P′`. Lines 1437–1449 use compactness, breaking and multiplicativity to obtain the weighted continuation identities.

The new moving theorem therefore uses the paper's actual full-plane coefficient label. That label is not asserted to be Lagrangian. The original moving analytic boundary remains in every native equation, convergence argument and residual estimate; widening occurs only in the labelled class. The separately collared strip on the fixed Lagrangian, used for the index/area argument in lines 1333–1355, is a different construction and is not identified with a class by the concentration-free theorem.

## Sixteen roots and their precise contribution

All module names below are in `JainFirst.Unconditional.ContinuationLevelClass`.

| Root | Discharged part of the obligation | Scope retained in the actual type |
| --- | --- | --- |
| `CompactReferenceSquareHomotopy` | Derives uniform homotopy tolerances from a compact reference image in a locally compact target. | The second comparison map need not be separately confined. The square version preserves both labels and every identical full column; the ambient version preserves shared marked values. |
| `EmbeddedBoundaryNodeContraction` | Constructs an arbitrarily small ambient contraction at a node of the actual smooth embedded support. | The contraction preserves that literal support. It requires a smooth embedding, without a Lagrangian or compact-support hypothesis. |
| `BoundaryDiscContinuousExcision` | Produces a controlled seam and continuous complement with exact lower-disc class subtraction. | Unpunctured local convergence, eventual positive scale and scale tending to zero are hypotheses. Original complete end paths and the opposite boundary are preserved. |
| `BoundaryDiscUpperExcision` | Produces the upper-disc analogue with positive complex orientation. | Half-turn corrections cancel in the difference because both squares retain the same full end paths. It has the same unpunctured local-convergence scope. |
| `ConfinedBubbleFreeMatchedClass` | Proves class conservation for a matched chain in a compact carrier inside a possibly noncompact ambient target. | Same original source sequence, full chords and chosen completed levels; central and escaping puncture sets must be empty. A further strict subsequence is explicit. |
| `MovingCoefficientRetracts` | Constructs the required ambient and two boundary retractions for the actual cylindrical pair. | The lower embedding has range exactly `movingCoefficientLower`, including the entire complex plane; the upper support is the original upper brane. Nonemptiness is supplied by the actual endpoint chord. |
| `MovingBubbleFreeClassReadout` | Instantiates concentration-free conservation with the paper's selected moving data and existing confinement, ends, chord and geometry results. | It preserves the same ordered refinement and chosen matched chain. Empty puncture sets remain hypotheses. Its conclusion is an integral coefficient `PolygonClass` identity. |
| `ActualParentReadbackAfterApproximatePatches` | Shows that child modifications of vanishing width and vanishing exterior error preserve original parent convergence. | The result is locally uniform only off the parent's recorded attachments. The patched squares are continuous; no PDE for them is assumed or inferred. |
| `NativeBoundaryDiscLeaf` | Reads local lower/upper excision directly from the actual original packing and its frozen disc payload. | The class removed is precisely the same `fixedPairNodeClass`. It requires `P.attachment i = ∅`, literal signed edge geometry and the stated scale limit. |
| `ActualForestSlowRadiusDiagonal` | Produces one strict diagonal making all finitely many prescribed weighted child widths tend to zero while retaining every eventual certificate. | The same forest, roots, maps, parents and payloads are retained. The final patched-parent conclusion is still off attachments. |
| `InteriorLeafHomotopy` | Identifies the actual signed cap with the reference sphere from core convergence and tail control. | Local compactness replaces the previous compact-target use; the cap needs no separate compact-image containment hypothesis. |
| `InteriorLeafActualSurgery` | Performs exact original-square spherical class excision with a controlled continuous remainder. | Local compactness, actual whole-plane convergence and geometric clearance are explicit. The exterior equality is exact. |
| `InteriorFixedSphericalLeaf` | Identifies that spherical contribution with the same frozen payload's labelled class. | The original affine readback is unpunctured and the payload equality is explicit. |
| `InteriorActualForestSphericalLeaf` | Attaches the spherical excision to the actual original forest and derives clearance from its native tests. | It removes precisely the same `fixedPairNodeClass` at an actual node with `P.attachment i = ∅`. |
| `OriginalMovingVacantPaddedMass` | Derives whole padded native-mass bounds for actual moving vacant adjacent bands and retains the same ordered readout and selector. | Every fixed sufficiently deep cut is eventually small; its time threshold may depend on the cuts. The original clean-ring producer is used for every strict intermediate scale. This is an analytic local result, not a class-zero assertion. |
| `OriginalMovingOccupiedUniform` | Upgrades actual pointwise occupied ghost values to locally uniform convergence on each complete clean relative half-plane, including its real edge. | It preserves the same readout, original maps, widths and clock, with no new subsequence. The finite old sites remain excluded. |

The local boundary theorems obtain local compactness from the finite-dimensional manifold. The spherical changes remove the global compact-target requirement from the three actual excision theorems. The standalone cap-homotopy helper trades its old cap-containment assumption for local compactness; its signature is not a pure weakening for arbitrary non-locally-compact spaces. The earlier helper comparing two already confined maps remains available.

## Residual-estimate producer audit

The `hres` parameter in `selectedMoving_eventually_coefficientClass_of_no_punctures` is exactly the residual clause of `OrderedNativeSelectedContinuationLevels`:

```lean
∀ V' : Set R2, IsCompact V' → V' ⊆ closedStrip →
  ∀ a' : ℕ → ℝ,
    (∀ j, Tendsto (fun n ↦ |a' n - S.centre j n|) atTop atTop) →
    Tendsto (fun n ↦ continuationNativeWindowMass u V'
      (S.subsequence n) (a' n)) atTop (𝓝 0)
```

This is native mass of the original strips, for every compact closed-strip test and every translation escaping all the same centres. No positive-end restriction, bounded translation restriction, alternative density, or coefficient-view equation is introduced.

`retained_cylindrical_ordered_levels` in `ContinuationCentralEquationPassage/OrderedSelectedCylinder.lean` proves this output and discharges the vertical estimate used by its internal `_of_vertical` helper. `cylindricalMatchedOrderedLevels_of_ordered` in `ContinuationChordMatching/Cylindrical.lean` destructures that output and forwards its identical refinement and residual estimate while adjoining the matched completed levels. `selectedMoving_matchedOrderedLevelsFor` in `ContinuationChordMatching/Producers.lean` invokes exactly this pair of results. Thus the residual assumption is a previously proved producer output, not a new unproved analytic bridge.

The new theorem is stated per chosen matched chain. Each of its completed levels already carries an actual profile on that same sequence and centre; it does not identify a different profile by name. Its emptiness assumptions concern the puncture sets of those very chosen levels. These emptiness assumptions are not outputs of the general producer. `Matched` asserts full chord equalities and does not hide any class-conservation statement.

## New moving vacant-band source result

The fifteenth root is source blob `2d79cdadd9fefda8b777d82400d7baf62a1fd8ad`. Its two public theorem contracts and proofs have been independently reviewed; compiler acceptance remains pending. The separate review `47223f413eaac90061e4c9d2fe7f94637fa0bbe7` checks original source, gauge, density, charge conversion and producer applicability.

`cylindrical_selected_vacant_padded_half_annuli_small_mass` proves that, for every positive tolerance theta, there are positive A0 and b0 such that every fixed A >= A0 and 0 < b < b0 eventually gives small original native mass plus source area on the whole padded annulus with radii `epsilon(n)*A/2` and `2*rho(n)*b`. The time threshold is allowed to depend on A and b; the theorem does not exchange these quantifiers to assert a single uniform time over all cuts.

Its proof derives a uniform positive native probe from failure of that bound, removes the vanishing geometric source-area charge by the existing charge-subsequence result, and contradicts the actual zero-ring test on a strict intermediate scale. The full quantifier over every strict original refinement is essential. The original map, signed source affine map, native density and inverse-gauge boundary trace are retained throughout.

`cylindrical_selected_boundary_ordered_readout_with_vacant_padded_mass` calls the already proved ordered-readout producer once and returns the same readout R and strict selector tau together with the padded-mass bounds for every vacant adjacent band. It derives the outer anchor, confinement and actual frozen label from `R.outer`, `R.confined` and `R.label`, and composes the existing clean-ring tests with tau. It assumes no total residual-energy limit and no small image conclusion. The current actual root/band producers supply these compact-test and clean-ring inputs from the retained maximal packing.

This analytic step can feed the existing graph-area comparison and annulus localization or transverse-oscillation estimates. It has not yet been assembled into compatible cap homotopies or exact zero residual classes.

## New occupied clean-lens source result

The sixteenth root is source blob `14f53eb0878662667ed9d62cd36023be36fd5f69`. Its source contract and proof have been independently reviewed; compiler acceptance remains pending.

`cylindrical_selected_occupied_boundary_lens_locally_uniform` proves locally uniform convergence of the actual moving values on `HP \ Z`, including boundary points, from the existing pointwise ghost values and the original native mass limits on every compact test there. Exact positive affine half-ball identities preserve the complete closed and open relative test sets. The physical source area is `d(n)^2 * volume(T)`, which tends to zero; the native mass does too by the given producer output. The original signed half-disc estimate and the pointwise inverse-gauge anchor then give an eventual uniform half-radius neighbourhood. No image estimate is assumed and no equation is applied to a surgically changed map.

`cylindrical_selected_ordered_ghosts_locally_uniform` applies this result to the same R through `R.confined` and `R.ghost`. It chooses no new ghost or selector. Together, the two new modules provide vacant-band quantitative mass and occupied clean-lens uniform values on one original readout clock. They still do not cover the excluded Z points, which may be approached at changing scales.

## Remaining bridge for the current route, and an alternative

For the current recursive-convergence strategy, a sufficient next-step input is uniform control throughout a sufficiently small parent attachment neighbourhood after removing the expanding child cores, on the same chosen sequence and cuts. It places every original source point outside the child cores close to the parent's filled mark; controlled replacements supply corresponding control inside the cores and transitions. This is the input used by that strategy, not a logically necessary condition for exact class conservation.

Existing whole-mark convergence results consume that neighbourhood control. Existing native half-disc estimates obtain it from a small total original density and an anchor. Existing maximality results exclude charged probes on admissible clean tests, and existing annulus localization supplies adapted chart control. The new mathematically reviewed source theorems supply whole padded-mass control on actual vacant bands and locally uniform readback on occupied clean lenses off their finite old sites; their compilation remains pending. For this route, the missing assembly is the same-sequence geometric classification/cover that accounts for excluded occupied sites and every child transition, followed by the finite forest induction and the moving frozen-label/collar attachment.

The original full half-disc can contain a positive-energy child, so small residual energy outside a child does not establish its total small-energy hypothesis. Conversely, the surgically patched continuous map has no continuation equation, so the original-map analytic theorem cannot be applied to that map. Off-puncture convergence and equality of marks alone do not imply whole-neighbourhood control.

An alternative direct-cutting strategy can identify each punctured component's capped class from convergence on fixed regular seams, without restoring convergence of the patched parent through its marks. Exact finite additivity then leaves explicit neck and junction classes. Fixed-seam closeness alone does not kill those classes: constant boundary values can enclose a nonzero sphere contribution.

Uniform small oscillation of every transverse neck circle or half-circle could instead give a contraction to a radial path, using compact-reference retractions. The path need not stay near a single mark. The boundary version must retain the SAME actual label on the two sides of the local half-annulus, with compatible artificial caps. The new vacant-band source theorem supplies a quantitative analytic input for the empty adjacent bands. Occupied clean-lens convergence is now supplied by the second source theorem; this route still needs its excluded points accounted for, actual same-sequence junction coverage, compatible caps and the topological contraction itself. No scalar area/Maslov or selected-character injectivity shortcut is established. The bounded alternative-route analysis in `whole-mark-attachment-gap.md` records this possibility without adding source assumptions or blueprint obligations.

Two implementation details matter for either future attachment. First, `attachment = ∅` means an unpunctured node; graph leafhood alone is insufficient until marks and child sites are related. Second, a lower or upper rectangular cut of normalized half-width and height `R` is contained in the circular exclusion of radius `2 * R`; radius `R` would omit its corners. The slow-radius diagonal allows this constant enlargement.

## Acceptance scope

No mathematical contradiction with the cited paper passages was found. These changes remove concrete noncompact-target, coefficient-support, local excision, approximate-readback and numerical-diagonal obstructions, and add mathematically reviewed moving vacant-band and occupied clean-lens analytic steps pending compilation. They do not prove full bubbled continuation conservation or the entire continuation action. The unfinished recursive whole-mark route and the alternative residual-neck contraction route are formalization work; this review does not justify changing the paper's mathematical claim.

This supplement supersedes any earlier review entry that listed compactness of the entire cylindrical target as an outstanding requirement of these local excision modules. The whole-mark input remains unproved for the current recursive strategy, and the alternative direct-cutting strategy is unimplemented. Finite forest class assembly and moving collar attachment remain unfinished. It is to be combined with, never substituted for, exact-source compiler and axiom evidence.
