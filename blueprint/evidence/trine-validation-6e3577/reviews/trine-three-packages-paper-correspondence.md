# Three retained-trine packages: correspondence with the manuscript

Source review dated 2026-12-07. This report concerns the exact proof commits below. It records mathematical scope and correspondence; it does not assert a successful Lean run, executed audit, or blueprint acceptance.

| Package and original action | Exact proof commit | Principal consumer |
| --- | --- | --- |
| `NativeTrineEquationPassage`; `ordinary-low-dimensional-compactification--trine-equation-passage` | `e0c3591d69ed3b004d06b60526d035153b4f7655` | [`retained_principalEquationPassage`][equation] |
| `NativeTrineCompactnessSelection`; `ordinary-low-dimensional-compactification--trine-compactness-selection` | `49007d9d917813ecb02bab076f95806765472c1f` | [`exists_retainedSelection`][selection] |
| `NativeTrineIndexTwoBreaking`; `ordinary-low-dimensional-compactification--trine-index-two-breaking` | `46f2574f762ab1a9e8383428955e9bc66b640f3f` | [`Check.original_action_expanded`][breaking-check] |

Authenticated repository listings at all three commits identify the same manuscript: `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, Git blob `4abf5fbc99229a6d8eac2d6201aad6423053d418`, and its 54-page PDF, Git blob `8232572ee463a6f66ca0ebc66724096a9241154f`. Page numbers below were checked in that PDF and agree with its printed pagination.

## 1. Concrete paper statements

| Manuscript location | Statement used by these packages | Scope of correspondence |
| --- | --- | --- |
| §3, `sec:intersection`, p7, equation (4), `eq:relative-index-area` | For fixed ordered ends, the difference of full map-variable Fredholm indices is the Maslov difference and area difference divided by π. | The retained relative-chain law supplies fixed-index energy comparisons and supports actual profile index accounting. External parameter directions are not counted. |
| §3, p8, equation (5), `eq:fixed-boundary-structures`, and the following Floer-equation paragraph | The two prescribed boundary structures are retained; strips solve the original Hamiltonian equation with the original Lagrangian boundaries. | Equation passage preserves the literal datum and both boundary conditions. It allows the two frozen boundary structures to differ. |
| §3, p9, “Fixed-index energy bounds,” equation (7), `eq:fixed-index-energy` | For fixed ends and longitudinally independent data, `E(u) − E(v) = π (ind D_u − ind D_v)`; bounded-energy compactness applies to each fixed-index space. | Selection arranges the simultaneous analytic bounds; breaking derives constant source energy and the concentration-free decomposition at full index two. |
| §5.2, pp39–40, Lemma 5.4, `lem:local-clean-circle` | The first-sphere height Hamiltonian with `0 < ε < π` has four constant nondegenerate chords. | This is the local height range and chord geometry used by the retained family and the published profile/conservation results. |
| §5.3, proof of Lemma 5.6, `lem:vertex`, p42 | Choose one positive exponential weight δ below the common spectral gap and end-decay bounds, for the entire Hilbert family. | Selection chooses all extra positive caps before the single packet selection and preserves the returned weight. Breaking uses that unchanged weight. |
| Same proof, pp43–44 | Regular full strip operators, local phase charts in the translation quotient, positive index of nonstationary components, and finite vertex counts. | Existing native chart results give index-one isolation on the actual supplied section; positive integer profile indices summing to two give one or two levels. This is a local component of the compactness argument, not the complete finite-count proof. |

The manuscript also states equation (6), `eq:pair-square`, on p8 and equation (8), `eq:finite-strip-count`, on p9. These are downstream targets, not conclusions of the three packages. In particular, equation (6) includes Maslov-two disc boundary components as well as broken strips. See the [TeX source][paper] and [PDF][paper-pdf].

## 2. Equation passage: a local limit is upgraded on the same datum

The retained consumer takes an actual `TrineKleinHilbertHeightFamily F` and parameter `aL`. For the literal `F.data aL`, it chooses a positive energy threshold before the source chords, strip sequence, translations, finite exceptional set, and proposed limit are supplied.

Its remaining hypotheses are precise: the sources are actual finite-energy strips with fixed full chords; the translations are arbitrary; `WindowEnergySmall` holds off the supplied finite set `Z`; and the supplied map `v` is the locally uniform limit of that same translated sequence on the closed complex strip away from `Z`. No equation, smoothness, boundary condition, or convergence of derivatives of `v` is assumed. The existing `PrincipalLimit` conclusion supplies those properties, including all target-chart derivatives on the punctured closed strip. No further subsequence is taken in this consumer.

The reduction is to `exists_uniform_smallEnergy_strip_independentEnds`, applied to a constant family of the actual datum, and then `equationPassageAt_of_smallEnergy`. The concrete geometry is supplied by the existing trine brane support and Lagrangian theorems, compact boundary manifolds, `trineSpatialInclusion_isometry`, `trineSpatialInclusion_isImmersion`, and `isSymplectic_trineProductForm`. Thus the needed small-energy gradient estimate is proved for the original target and boundaries; it is not assumed under a different name.

This formalizes a local analytic substep inside the paper's bounded-energy compactness argument. It does not remove points of `Z`, establish global finite energy or asymptotic ends for `v`, or prove the existence of an entire filled selected family. The threshold η is an energy threshold; it is unrelated to changing the retained exponential weight δ. The consumer does not require index two or a retained packet.

## 3. Compactness selection: all caps belong to one original choice

The selection theorem takes the finite graph and trivalent identifications, supplied axes with `GenericHeightAxes`, a height `0 < ε < π`, and an arbitrary positive external cap. `GenericHeightAxes` is the existing simultaneous chord-nondegeneracy certificate for the ordinary mixed stages. Its existence belongs to the preceding generic-axis construction, not this new package.

Three already established family-uniform theorems supply positive caps, each depending only on the height before any local datum or weight is chosen:

- `exists_trineHeight_family_uniform_selected_indexTwo_chain`;
- `exists_trineHeight_family_uniform_indexTwo_concentration_alternative`;
- `exists_trineHeight_family_uniform_relativeChain_energy_index`.

Their minimum is `compactnessCap`. The existing ambient base end-jet theorem supplies a positive `baseRate`. The packet-producing function from `selectedWeightOrder_with_originalPacket_retainedIndex` is then called exactly once with `min externalCap (min compactnessCap baseRate)`.

The resulting `RetainedSelection` retains that same family, parameter, positive weight, decay rate, complete `OriginalLocalPacket`, local index system, relative-chain law, stage weights, base charts, and the original acceptance/off-centre witnesses. Its base-index and relative-registration results refer to the product choice formed from those very witnesses. No already returned weight is reduced.

This is the formal refinement of the paper's common-weight/generic-data choice on p42. The rich original packet, including its regularity and finite-chain index-additivity conclusions, is inherited from an established selector; this package does not independently reprove every constituent of the packet or the whole vertex lemma.

The published `selected_chain` consumer only exposes the equalities actually provided by its source theorem: level count, subsequence, and cost. It does not expose equality of the returned shifts and profiles with the caller's supplied shifts and profiles. The third package below addresses that stronger, separate action. The concentration-alternative consumer also retains its possible concentration branch; it does not prove that branch absent.

## 4. Index-two breaking: the already selected profiles are the actual levels

The third theorem fixes an arbitrary retained `K`. All operators use `K.family.data K.parameter` and `K.weight`. It assumes:

- a source strip sequence with the same full end chords and certified full native index two at that weight;
- the already selected strictly increasing subsequence `σ`, a finite family of centres `c : Fin N → Nat → Real`, and separated ordering `c j n − c i n → +∞` for `i < j`;
- the supplied `TrineSelectedStripProfile (u ∘ σ) (c i) χ` for each centre, complementary-window smallness away from the centres, and empty concentration set for every profile.

The selected-profile interface is a substantive prerequisite. It already contains an actual filled finite-energy strip, its end chords, convergence away from its concentration set, gradient bounds, and compact-window mass information. It does not contain endpoint matching between levels, total energy/class conservation, a total index sum, or the requested broken strip. The existing `exists_prescribedHeight_selected_strip_profiles` supplies this kind of selected data from bounded-energy sequences, but retains possible concentration sets. Their emptiness is a genuine hypothesis of the present branch.

The new proof derives the missing conclusions from established results on these same witnesses:

| Missing step | Existing result or retained evidence used |
| --- | --- |
| Fixed source energy and source nonstationarity | Singleton comparisons in `K.relative`, actual-index identification, and `K.localSystem.index_zero` for stationary strips. |
| Exclusion of `N = 0` | Complementary-window smallness, `prescribedHeight_small_windows_eventually_stationary`, and `exists_prescribedHeight_nonstationary_energy_gap`. No nonempty-family assumption is added. |
| Matched full chords, energy limit, eventual integral-class conservation | `prescribedHeight_selected_finite_endpoints_energy_class`, on the original profiles and centres. |
| Positive profile indices summing to two | Empty concentration implies profile nonstationarity; `K.localSystem` supplies the actual certified indices; finite-chain additivity is projected from the same `K.packet`. |
| Smooth convergence at the original centres, including the closed sides | `trineSelectedStripProfile_smooth_convergence`. |
| Isolation of each index-one quotient point | The same full section's index witness and retained off-centre regularity, decay from `K.acceptance`, existing native map-ball/open-embedding/realized-chart results, then `trineStripChart_isolated_at_zero_of_index_one`. |

The result has exactly one or two nonstationary levels, respectively of full index two or full indices one and one. It exposes the original full profile chords, maps, energies, and integral classes after explicit endpoint casts; proves `StripConvergesWithoutBubbles` at the original `σ` and `c`; and preserves total energy and eventual class. It adds no strict energy bound such as `A < 2π`, no new cap, no new selector, and no replacement profile extraction.

The local isolation implication here is **index one implies isolated**. Lemma 5.5, `lem:isolated-forward-slice`, on p40 states the converse criterion **isolated implies index one** under its hypotheses. The new theorem uses the same native local-chart setting, but should not be described as a direct formalization of that lemma's statement.

## 5. Endpoint conventions and the order of the profiles

There is a naming difference requiring an explicit dictionary. In [the manuscript's paragraph immediately before `eq:pair-square`][paper], `x → y` has `x` at `s = −∞`, `y` at `s = +∞`, and its weight is put in row `y`, column `x`. In [`StripCore.lean`, definition `Strip`][strip-core], `atOutput` identifies the negative end with `output`, while `atInput` identifies the positive end with `input`. Consequently:

| Physical end | Paper | Lean |
| --- | --- | --- |
| `s = −∞` | `x` | `output` |
| `s = +∞` | `y` | `input` |

The ordering in the new breaking theorem is consistent with those definitions. Increasing centres satisfy `c j − c i → +∞`; thus the earlier profile has the more negative longitudinal location. The existing [selected conservation theorem][conservation] gives `source.output = (p 0).output`, `(p i).input = (p (i+1)).output`, and the final profile's `input = source.input`. Correspondingly [`SelectedBreaking`][breaking] has `chord 0 = output`, `chord N = input`, and level `i : Strip ... (chord (i+1)) (chord i)`, with both endpoint identities exposed.

This is a dictionary between names for the same ends. No change of the longitudinal coordinate, symplectic form, energy sign, or equation is used. It establishes consistency of these local analytic claims, not an identification of differential matrices or weighted counts. A later matrix consumer must verify the paper's row/column and weight conventions using this dictionary; they must not be inferred from Lean's field names alone.

## 6. Assessment and remaining limits

No manuscript correction is indicated by these three scoped reductions. They use the actual first-height Hamiltonian, trine/equator branes, full strip operators, and one retained positive weight. The selected-witness interfaces make intermediate analytic data explicit; they are not all hypotheses stated by the paper's final theorem.

The principal remaining limitation is concentration. Total index two does not by itself eliminate the Maslov-two disc boundary configurations explicitly allowed by the paper's equation (6); a vanishing weighted potential also does not exclude each individual bubble. These packages do not establish the entire compactification, gluing/collars, boundary counts, finiteness of every relevant quotient, the full zero-differential conclusion of Lemma 5.6, or Jain's conjecture.

Finally, these are not yet a single assembled proof pipeline: the third pin extends the retained-selection branch and consumes existing filled selected profiles; it does not import the first pin's new equation-passage adapter. Integration with the profile producer and the remaining compactification branches must be recorded separately. Strict compilation, origin/axiom audit execution, and authenticated artifact review remain separate acceptance requirements.

[paper]: https://github.com/gexahedron/unit-vector-flows-lean/blob/46f2574f762ab1a9e8383428955e9bc66b640f3f/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex
[paper-pdf]: https://github.com/gexahedron/unit-vector-flows-lean/blob/46f2574f762ab1a9e8383428955e9bc66b640f3f/paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf
[equation]: https://github.com/gexahedron/unit-vector-flows-lean/blob/e0c3591d69ed3b004d06b60526d035153b4f7655/JainFirst/Unconditional/NativeTrineEquationPassage/Consumer.lean
[selection]: https://github.com/gexahedron/unit-vector-flows-lean/blob/49007d9d917813ecb02bab076f95806765472c1f/JainFirst/Unconditional/NativeTrineCompactnessSelection/Selection.lean
[breaking-check]: https://github.com/gexahedron/unit-vector-flows-lean/blob/46f2574f762ab1a9e8383428955e9bc66b640f3f/JainFirst/Unconditional/NativeTrineIndexTwoBreaking/Check.lean
[breaking]: https://github.com/gexahedron/unit-vector-flows-lean/blob/46f2574f762ab1a9e8383428955e9bc66b640f3f/JainFirst/Unconditional/NativeTrineIndexTwoBreaking/Breaking.lean
[strip-core]: https://github.com/gexahedron/unit-vector-flows-lean/blob/46f2574f762ab1a9e8383428955e9bc66b640f3f/JainFirst/Floer/StripCore.lean
[conservation]: https://github.com/gexahedron/unit-vector-flows-lean/blob/46f2574f762ab1a9e8383428955e9bc66b640f3f/JainFirst/Pairwise/TrineHeightSelectedConservation.lean
