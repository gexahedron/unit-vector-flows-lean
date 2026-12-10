# Original-action and downstream fit of raw disc full convergence

Source checkpoint: `3f4cd63c712dabeff4ffd54984a564ac830c0130`.
Action: `collar-coverage--disc-raw-full-convergence`; coordination issue #254.
This note records source-level fit. Fresh Lean compilation, finite Audit output,
and independent original-contract evidence review are still required. It does
not change any action's status or discharge the unfinished physical-jet or
class-addition producers.

## Public original-family consumers

All new declarations below are in
`JainFirst.Unconditional.DiscRawFullConvergence`.

- `Paper.ordinaryRawSequence_fullConverges` covers every ordinary stage,
  including the empty stage, every face of the original complete retained
  carrier, and both original boundary sides.
- `Paper.trineRawSequence_fullConverges` covers every face and both sides of
  the same retained local-S datum. The fixed retained `P.local_pos` and
  `P.local_lt_pi` supply its existing local scale restrictions.
- `ContractAudit.ordinaryOriginalContract` and
  `ContractAudit.trineOriginalContract` independently spell out the original
  family inputs and full-building conclusions and apply those two public
  consumers. Their physical-jet and equation inputs are expanded independently,
  through `OriginalPhysicalJets` and
  `OriginalEquationsAtPhysicalWindows`, with explicit equivalence theorems.

The `Paper.` prefix above identifies the source file, not an extra namespace.
The final declaration names are
`JainFirst.Unconditional.DiscRawFullConvergence.ordinaryRawSequence_fullConverges`
and
`JainFirst.Unconditional.DiscRawFullConvergence.trineRawSequence_fullConverges`.

Each consumer quantifies one retained original state family, then specializes
that same family to an arbitrary sequence of positive physical scales tending
to zero inside the original common correction/class-addition range. There is
no extraction, reindexing, second correction family, collar construction,
positive-scale injectivity assumption, or assumed native convergence.

## Exact input and derivation map

| Original data or producer | Where it enters | What this contribution derives |
| --- | --- | --- |
| Same retained `W`, ordinary weight, complete face carrier, state family, node function, positive physical scales and common range | `ordinaryRawStripSequence`, `trineRawStripSequence` | Actual strips whose maps are the literal `Q.map (C face epsilon ...)`; the two `*_map` theorems give exact readback. |
| Original regional membership, ordinary smoothness and physical equation; local measured zero | `ordinaryRecoveredStrip`, `trineRecoveredStrip` | Full boundary and end conditions, actual native strip membership, and finite energy using the unchanged original-W consumers. |
| Same original signed labelled class-addition identity | `ordinaryFace_energy_of_class`, `trineFace_energy_of_class` | Energy exactly $2\pi$, hence positive energy and nonstationarity. Native configuration membership is a conclusion. |
| Same raw strip and original marked unary domain | `recoveredConfiguration_readback`, `recoveredSequence_strip`, `recoveredSequence_energy`, `recoveredSequence_class` | Exact whole-strip equality after native conversion, unchanged energy, and the full labelled polygon class. |
| Root physical jets off the original singleton node | `stripJetConvergesOff_of_eqOn`, `root_node_avoid`, existing `puncturedVertexMapClause` | The native all-chart root map clause on the actual building locus, without adding an absence-of-concentration or native map-convergence premise. |
| Literal physical rescaled-disc values, all chart jets and their existing smoothness | `allChartMapConverges_of_physicalDiscJets` | The native all-chart disc clause through the existing witness-free moving-coordinate theorem and exact boundary-window readback. |
| Original root and disc equation limits at the same fixed gauges | `OriginalFaceEquationClauses` | These are retained equation inputs only. They contain no map, energy, class, collar or full-convergence conclusion. |
| Same original marked disc and its Maslov-two class | `ordinaryStationaryFace_*`, `trineStationaryFace_*` | Correct physical side and attaching flag, original marked-disc readout, disc area $2\pi$, and exact full labelled limiting class. |
| Existing face-building and gauge-clause producers | `PhysicalFaceSequence.parametrizedConverges`, `PhysicalFaceSequence.fullConverges` | All six gauge groups, both smooth clauses, total-energy convergence, eventual full class, all eleven parametrized-convergence groups, and equality with the assigned full-building quotient point. |

The three additional analytic inputs still visible in the final original-family
theorem are the original corrected root jets, original corrected disc jets,
and the original equation limits at their same gauges. The class-addition
identity is likewise explicit. Finite energy is derived by applying the
existing finite-energy consumer to its unchanged regional/smooth/equation
inputs; it is not assumed of an already supplied native strip.

The action's seven original dependencies remain the correct producer boundary:

1. `ordinary-low-dimensional-compactification--disc-face-buildings`;
2. `ordinary-low-dimensional-compactification--disc-gauge-clauses`;
3. `ordinary-low-dimensional-compactification--disc-vertex-map-clauses`;
4. `equation-convergence--punctured-level-clauses`;
5. `collar-coverage--disc-physical-jets`;
6. `collar-coverage--disc-class-addition`;
7. `face-pregluing--disc-coherent-finite-energy`.

In the reviewed action snapshot, the first four were Proved, physical jets and
class addition were Open, and the finite-energy application was Conditional.
This contribution assembles their original outputs; it does not promote any
of those dependencies.

## Coordinate, representative and class fidelity

The original physical center is
`originalNode side node = node + i * (if side then 1 else 0)`.
The source flag `originalNodeFlag d side node` is proved to lie on the
correct original side even when the two brane labels coincide, including
empty-stage cases.

Writing $t_0\in\{0,1\}$ for that original side and
$\kappa=2t_0-1$, the physical rescaling is
$
  z_0-\kappa\varepsilon\zeta.
$
It is `node + epsilon*zeta` on the lower side and
`node + i - epsilon*zeta` on the upper side.
`originalRescaling_eq` identifies this expression with the literal
`NativeDiscFacePreglue.rescaledPoint`.

The native boundary-window width is $\pi\varepsilon$.
This is the established coordinate identity
`DiscVertexMapClauses.solution_boundaryWindow_eq`, not a change to the
original physical gluing parameter. The moving-coordinate argument derives
native jets from the physical jets at the supplied sequence itself.

The normalized limit reads the original chosen disc as
$
  u_{\rm original}\!\left(
     {\rm mark}\;\frac{\zeta-i}{\zeta+i}
  \right).
$
`faceHalfPlaneMap_faceRepOut` and the two
`*StationaryFace_markedReadout` theorems preserve this original mark factor.
No new disc automorphism or disc representative is chosen by the consumer.

The original class is kept as a full signed labelled polygon class.
The ordinary consumer uses the existing stage class transport; the local
consumer uses the literal trine class transport. The original Maslov-two
area laws identify the same normalized disc's area with $2\pi$.
Together with the recovered strips' exact energy, this yields the energy
convergence and eventual class clauses. The limiting root is the stationary
filled polygon with zero energy; it is not incorrectly introduced as a
positive-energy native configuration.

## Fit with the active proper-ray route

The reviewed active graph has two direct consumers of this action.

### `collar-coverage--disc-collar`

This action constructs an open embedded cofinal ray in the same fixed-class,
full-index-two native stratum. Its original-family limit input can now be
supplied by the two raw-sequence consumers above: after fixing a face and the
retained family, every sequence of its original physical scales tending to
zero has the designated full-building limit. The actual ray construction,
the stratum topology, coverage and uniqueness remain the downstream action's
own obligations.

No theorem here claims that the original physical scale is injective, has a
continuous inverse, or directly parametrizes an embedded collar. This
matches the active proper-ray route's pointwise old-time readback.

### `collar-coverage--parameter-full-convergence`

For the forward disc implication, a sequence of new ray times
$r_m\to\infty$ has old-time readback $\theta(r_m)\to\infty$.
Its original physical scales
$
  \varepsilon_m=\varepsilon_0/(\theta(r_m)+1)
$
therefore tend to zero. Once positivity and the original common-range bound
are supplied by that same readback, the raw-sequence consumer gives
`FullConverges` to the same designated face. Whole-strip readback allows
the native configuration representatives to be identified literally.

The reverse implication remains the downstream quantitative reading,
same-C value uniqueness and strict-tail image argument. No reverse
parameter-limit conclusion is assumed or proved by this contribution.

## Finite audit boundary

The strict contribution manifest lists eight implementation roots and two
separate audit roots. `Audit.lean` requires every actual declaration from
the eight implementation origins plus `ContractAudit`, including private
and generated declarations; it requires exactly 73 named public heads in
those nine origins. It rejects owned axioms, unsafe/partial declarations
and sorry expressions, and restricts recursive axioms to
`propext`, `Classical.choice` and `Quot.sound`.

Four finite contract-certificate rows follow the complete owner, export,
kind and axiom checks. Complete source and six-facet compiler bindings,
the fresh common strict gate and independent original-contract review are
still needed for acceptance. The finite ledger deliberately does not
expand shared kernel expressions into repeated unbounded text.
