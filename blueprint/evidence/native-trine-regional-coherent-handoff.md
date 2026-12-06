# Coherent local-trine corrections: regional API handoff

## Ownership and acceptance boundary

Snapshot: public HEAD **`6c8cfe0789983d791648a51e1526a78c1937a42b`**. [Coordination](https://github.com/gexahedron/unit-vector-flows-lean/blob/6c8cfe0789983d791648a51e1526a78c1937a42b/blueprint/coordination.md) assigns `strip-gluing--trine-coherent-corrections` to **Claude**, in `JainFirst/Unconditional/TrineCoherentCorrections/`, and the prerequisite `uniform-right-inverse--trine-phase-slice` to **Quadradot**. This note implements neither lane and introduces no proposed Lean type for Claude's unfinished family. Below, **C** denotes that future once-selected family in mathematical prose only.

**All regional source names below are source-reviewed and accepted at immutable epoch `e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec`.** [Run 47652669708](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/47652669708) freshly and strictly compiled all twelve targets; independent review authenticated the provider and the actual archive, all 72 compiled output parts, and the exhaustive audit of 314 declarations with only the three permitted axioms. The [accepted compiler receipt](native-trine-regional.json) and [independent referee report](native-trine-regional-referee.md) record the exact evidence and inherited dependency basis. The earlier partial successes did not establish this acceptance. The regional source files at the public HEAD have no differences from this epoch. This interoperability note preserves its independent API review and introduces no new proof claim or coherent-family construction.

All named regional declarations belong to `JainFirst.Pairwise.TrineAmbient`.

## 1. Forget one already selected zero without changing it

[`NativeTrineRegionalZeroData.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec/JainFirst/Pairwise/NativeTrineRegionalZeroData.lean), line 73, defines

```lean
TrineRegionalZeroData L R ψ B I ℓ
```

Its six fields are exactly:

| Field | Copy from the same zero of C |
|---|---|
| `tube_data` | The original `TrineGluingNonlinearTubeData` packet `Z` at neck `ℓ` |
| `offset` | Its original completed `StripLp` offset `e` |
| `offset_eq` | The original a.e. equality to `exp (δ * |s|) • F (background ℓ z, 0)` |
| `correction` | The already selected state `x` in the original `StripW1p δ` moving source |
| `correction_region` | That state's membership in `Z.tube.region` |
| `equation_zero` | The original `Z.tube.spatialOffsetSection … e x = 0` |

Here `I : TrineHeightGluingInverseFamily L R ψ B` retains the branch's original alignments, middle/whole coefficient data, radius, neighborhood, and chart radius. It names the original geometry. The six fields impose **no bound involving `I.inverse_bound`**, no new inverse, and no smoothness, finite-energy, or native-recovery premise.

The physical map is definitionally `Z.tube.map x`. Filling these fields is a forgetful adapter: do not call Newton, choose another zero, replace `Z` or `e`, or identify C with the old `TrineHeightGluingCorrectionData`. The existing `TrineHeightGluingCorrectionData.toRegionalZero` is only an adapter for that older type; C need not inhabit it.

## 2. Role of the arbitrary-M Newton producer

[`NativeTrineRegionalZeroNewton.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec/JainFirst/Pairwise/NativeTrineRegionalZeroNewton.lean), line 70:

```lean
TrineHeightGluingInverseFamily.exists_regionalZero_newton_radius
```

For `hδ : 0 ≤ δ`, `M : ℝ`, and `hM : 0 ≤ M`, it chooses `ρ > 0` **before** `ℓ`, the original packet `Z`, supplied `Q`, and offset `e`. It requires the exact original centre derivative composed with `Q` to be the identity, `‖Q‖ ≤ M`, the original offset equality, and `M * ‖e‖ ≤ ρ / 2`. It returns a regional zero with the **same Z and e**, its literal map, ball and `Q.range` membership, `‖x‖ ≤ 2*M*‖e‖`, and uniqueness in that ball and range.

This is an available producer during C's construction. **After C is selected, consumers merely forget its data and never invoke this producer again.** There is no premise `M ≤ I.inverse_bound`, and no coherence assertion in this pointwise producer.

## 3. Instantiate the complete-carrier family interface

[`NativeTrineRegionalFamilyFinite.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec/JainFirst/Pairwise/NativeTrineRegionalFamilyFinite.lean), lines 45 and 55, defines `TrineRegionalBranchData δ b` and `TrineRegionalFamilyData D δ`. The latter retains:

```lean
branches : ∀ b : TrineHeightBrokenConfigurations D, TrineRegionalBranchData δ b
neck : ℝ
bound : ℝ → ℝ
bound_tendsto_zero : Tendsto bound atTop (𝓝 0)
zeros : ∀ b ℓ, neck ≤ ℓ → TrineRegionalZeroData
  (branches b).left (branches b).right
  (branches b).splice.chart (branches b).splice.planes (branches b).inverse ℓ
norm_le : ∀ b ℓ hℓ, ‖(zeros b ℓ hℓ).correction‖ ≤ bound ℓ
```

Copy C's original `left`, `right`, `splice`, and geometric `inverse` for **every** `b : TrineHeightBrokenConfigurations D`. Keep the same selected datum and the same common original positive `δ`; preserve its original cap/rate proofs upstream, without a new selection or weight change.

Take `neck` to be C's valid common start N, already beyond its source, packet/offset, physical-phase, inverse, and Newton thresholds. Take

\[
\mathrm{bound}(\ell)=(2MK)\exp(-\mathrm{rate}\,\ell).
\]

Use the original positive rate and `trineRegional_exponential_bound_tendsto_zero (2*M*K) hRate` from [`NativeTrineRegionalFamilyValues.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec/JainFirst/Pairwise/NativeTrineRegionalFamilyValues.lean), line 168. Fill `zeros` by the six-field forgetful adapter above and `norm_le` by C's original estimate. This interface deliberately forgets phase, uniqueness, inverse-range, and neck-continuity witnesses; retain those on C itself.

## 4. Consumers preserve the same zero and literal map

| Source-reviewed API | Exact input/output boundary |
|---|---|
| `TrineRegionalZeroData.nativeStrip`, `nativeStrip_map` in [`NativeTrineRegionalZeroRecovery.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec/JainFirst/Pairwise/NativeTrineRegionalZeroRecovery.lean) | With `0 < δ`, constructs the original smooth finite-energy `Strip D input output`. Its map is exactly the regional physical map, on the full compactified square. Equation, smoothness and finite energy are derived by the `ZeroSmooth`/`ZeroEnergy` sources. No later neck is required. |
| `TrineRegionalFamilyData.recoveredStrip`, `recoveredStrip_map` | For `hℓ : A.neck ≤ ℓ`, recover exactly `A.zeros b ℓ hℓ`; type is `Strip D b.1 b.2.1`. |
| `A.exists_nonstationaryNeck hδ` | With `[Finite (TrineHeightBrokenConfigurations D)]`, returns one `N ≥ A.neck` for nonstationarity on the entire original carrier. `A.quotient` then uses that same native strip and its nonstationarity proof. |
| `A.physicalJets hδ b length hLength hNeck` | Along any cofinal indexing filter, every derivative converges uniformly on each compact closed-strip window lying in a chart of the original component. Left shift is `s − ℓ`; right shift is `s + ℓ`. Includes both strip edges and uses no subsequence or neck-continuity premise. |
| `A.exists_uniformJetNeck` | With the same complete-carrier finiteness, produces one later threshold for prescribed charts, compact windows, derivative orders, and positive tolerances, which may vary by branch and side. |
| `A.exists_energyNeck_of_class` | With finiteness, the prescribed-height Hamiltonian (`0 < ε < π`), and eventual original class addition for **these same recovered strips**, returns one later threshold for exact original quotient-energy addition. |

After unfolding `A.recoveredStrip`, each later-threshold conclusion uses `A.zeros b ℓ (hN.trans hℓ)` with `hN : A.neck ≤ N`. Only the ray is restricted; zeros, packets, offsets, and native maps stay fixed. These consumers do not establish C's neck continuity, collar injectivity/fullness, or its construction.

## 5. Same-map class and energy handoff

The class input is exactly

```lean
(regional.nativeStrip hδ).polygonClass =
  L.representative.polygonClass + R.representative.polygonClass
```

If another lane has already constructed `g : Strip D input output` with `g.map = regional.physicalMap`, use `regional.nativeStrip_eq_of_map_eq hδ g hg` to identify the native strips and transport that class statement. Equality only of quotient points, energies, or independently selected correction witnesses is not this literal-map premise.

[`NativeTrineRegionalFamilyEnergy.lean`](https://github.com/gexahedron/unit-vector-flows-lean/blob/e9d12aaa4fbbfe8aa7a3df3a023ee52034ec92ec/JainFirst/Pairwise/NativeTrineRegionalFamilyEnergy.lean) exposes `TrineRegionalZeroData.energy_eq_add_of_class` and `trineRegionalFamily_tendsto_energy_of_eventually_class`. They derive energy addition/convergence from the exact class identity; they do not supply class addition. The finite-family input is `∀ b, ∀ᶠ ℓ in atTop, ∀ hℓ : A.neck ≤ ℓ, …`, retaining the same selected family. The resulting energies are those of the original isolated quotient components, `b.2.2.2.1.val.energy + b.2.2.2.2.val.energy`.

No additional construction is needed merely to interoperate: select C once in its owning lane, retain its stronger witnesses there, and project its literal zeros into this source-reviewed regional interface after complete acceptance.
