# Independent source review: original ordinary coefficient drift

**PASS for the mathematical and API source review. Both new modules and their four-module recovery dependency remain UNCOMPILED. No kernel, audit, or action acceptance is claimed.**

Reviewed checkpoint: [a4c6e3b974dd258e062e01eac64da5d90d41b3e2](https://github.com/gexahedron/unit-vector-flows-lean/commit/a4c6e3b974dd258e062e01eac64da5d90d41b3e2), under `docs/research/continuation-readout-retention-6e96/splice-coefficient-candidate/`.

| Logical module | Lines | SHA256 |
| --- | ---: | --- |
| `JainFirst.Analysis.SpatialCoefficientFirstJetFiberBound` | 128 | `aaceb3daaedf44703d70550ca3ff87ca3daae3f37654eb7ab21c277cf5ea2340` |
| `JainFirst.Pairwise.NativeContinuationPreglueOrdinarySpliceCoefficients` | 254 | `2195bca7882684a7b1fcce226c8b5ccf3b1484400085ebc3e4208364020b4952` |

Both complete public readbacks and local sources match these hashes. The author review is SHA256 `035c095faa5be4927f6afca7b289fc3a64690d0e856bdb06f56a90704932be9b`; PROVENANCE.json is SHA256 `4bd683c99ee56e314d221b3bdceb30ef35b2c2280d295d1fab12fac64a83826d`. The explicit source inventory is five public theorems and one public definition, with no source-written private helper theorem. Generated declaration counts are unknown before audit execution.

All seven listed production dependencies were independently read at immutable baseline `feb57f942cde3a9e2825a4074706e3d4eaa96a40`; both their Git blobs and SHA256 hashes match the provenance. The frozen four-module recovery dependency is checkpoint `d19f9d00f978e7f74ca47143b1fd4436cc43c908`. Its four exact source hashes and mathematical/API contracts were independently reviewed in the preceding report, SHA256 `b8836ec2b4f40fccf4877c8cdf6d0353f1f11b9ffe6bc61cc9917f831e8114a9`, published at `16ef28bab0d69036ad896566008126e4111bc4ef`.

## The full finite symbol is retained

The candidate uses the actual production definition `spatialCoefficientFirstJet`. With parameter a, displacement x, transverse state derivative tx and three independent raw slots j = (j0,js,jt), its four terms are:

```text
L(a,x,tx)j = js + G(a,x) jt + (D G(a,x)[(0,j0)]) tx + D_x H(a,x) j0.
```

The proof of the difference formula cancels only the common js slot and the centre mixed term evaluated at tx = 0. It keeps all three remaining differences:

```text
(G(a,x) - G(a,0)) jt
  + (D G(a,x)[(0,j0)]) tx
  + (D_x H(a,x) - D_x H(a,0)) j0.
```

In particular, the mixed derivative of G applied to the transverse state derivative is not lost. Neither the generic estimate nor the application assumes H(a,0) = 0, an equation at the recovered state, or a vanishing preglue residual.

## Every quantitative bound is derived

The generic theorem assumes smooth coefficient maps on the original open product U x ball(0,rho), an explicit compact parameter carrier K contained in U, and an auxiliary radius 0 <= r < rho. It defines the actual partial derivative D(a,x) = D_x H(a,x), then derives its smoothness by the pinned `ContDiffOn.fderiv_right` API. The currying normalization and infinite differentiability arithmetic match the existing production LocalHadamardFactor proof pattern.

Production `exists_fiberDifference_firstJet_bound`, with both derivative velocities set to zero, yields the value bounds for G(a,x) - G(a,0) and D(a,x) - D(a,0). Compactness of K x closedBall(0,r) and smoothness of G yield a bound M on the full derivative D G. There is no assumption that already states the desired coefficient-symbol estimate.

The principal difference is bounded by BG * norm(x) * norm(jt). The mixed term is bounded by M * norm(j0) * norm(tx), using the actual product norm equality norm((0,j0)) = norm(j0). The partial-zeroth difference is bounded by BD * norm(x) * norm(j0). The raw product norm bounds both norm(j0) and norm(jt) by norm(j). Choosing B = BG + BD + M gives exactly B * (norm(x) + norm(tx)) * norm(j). No constraint is imposed on the independent longitudinal slot or on compatibility of the three raw slots.

The generic constant is chosen before a, x, tx and j. The transverse derivative tx need not be small separately; its contribution is linear and the derivative bound on G is uniform over the compact displacement set.

## The original centre operator is identified exactly

`ordinaryFiniteFirstJet` evaluates those same production principal and zeroth coefficient maps at the original `C.background`. It uses the original strip, stage, axes and complex structure already retained by the same `CompletedPhysicalSection C`.

`ordinaryFiniteFirstJet_center_ae` applies the production `spatialCentreJetCoefficient_ae` theorem. At x = 0 and tx = 0 its expression is exactly `sectionCoefficient C`, almost everywhere for `volume.restrict openStrip`, for every raw jet j on one common full-measure set. The relevant production sectionCoefficient definition is in an exposed public section, so the definitional identification used here has the required body visibility.

The production `spatialLinearization_eq_centreJetOperator` theorem connects this same coefficient to C's original linearization on its original weight and moving source planes. No substitute operator, weight, phase condition, translation kernel or index convention is introduced.

The uniform coefficient bound is instantiated using `closure (range C.background)`. Boundedness and the finite-dimensional concrete background carrier make this set compact; `C.background_mem` places the whole closure in the original open domain. `C.principal_smooth` and `C.residual_smooth` are the exact smoothness inputs. The domain radius remains `C.tube.radius`.

The auxiliary estimate uses r = C.tube.radius/2 to obtain a compact subset inside that existing domain. This does not replace the original tube or shrink its declared radius. The final application increases only the eventual neck threshold until the already constructed recovered displacement enters that auxiliary compact subset.

## Correct attachment to the actual splice recovery

For each sign, the proof obtains Q, a positive rate greater than the same original delta, and the coordinate first-jet bound from the frozen actual recovery theorem. The coefficient estimate adds a constant depending on the original C. Their product is fixed before every sufficiently large neck R and every proof hR : T.start <= R. The existing recovery map Q is retained; it is not chosen again after R.

The theorem retains all five geometric conclusions from recovery: membership in the original radius ball, the original geometric coefficient-domain certificate, equality to the literal `(T.frames R hR).tube.map 0` centre, its full physical source germ, and local smoothness. The full derivative bound from recovery controls the transverse value Dxi(z)(0,1) using the norm-one source vector. Substitution gives the stated exponential symbol estimate with the same rate.

The negative source point is exactly z + (R,0), and the positive source point is z - (R,0). The corresponding windows remain |z.1 + R/2| <= 1 and |z.1 - R/2| <= 1. The pointwise recovery theorem continues to cover horizontal window endpoints; the final coefficient theorem is almost everywhere on the open-strip equation measure.

The centre coefficient identity is transported through production `measurePreserving_nativeStripShift R`, or through the same theorem at -R for the positive case. Its actual function is z -> z + (shift,0), and it preserves `volume.restrict openStrip`. Thus the two applications of `tendsto_ae.eventually` have the correct sign and measure. The universal raw-jet quantifier stays inside the transported almost-everywhere statement, avoiding any intersection over uncountably many separate exceptional sets.

This transport is used only to move an almost-everywhere identity. It makes no claim that longitudinal translation is an isometry on the original nonzero-weight source completion.

## Explicit scope and remaining work

The final adapters explicitly assume finite-dimensional feature space F and chord-coordinate space X, matching the frozen recovery specialization. The pinned real finite-dimensional properness instance and the finite-dimensional continuous-linear-map instance supply the jet-product properness required by the breaking-frame type; no frame estimate is encoded through that instance.

Beyond those type-class assumptions, the geometric inputs are the literal original T and C, the production endpoint-rate supplier at the same delta, and the original exact collar. Ambient smallness, recovered coordinates, coefficient-domain membership, all derivative constants, and the rate gap are derived. There is no additional off-centre coordinate witness or desired norm conclusion among the premises.

The result compares the original ordinary finite coefficient formula at the recovered state with the original ordinary centre operator coefficient. It does not yet identify the formula with the preglue frame coefficient. Off-centre identification with the literal ordinary geometric pair requires the original datum's Hamiltonian/height identity; the weak CompletedPhysicalSection type alone does not provide it. The candidate and its author review preserve this distinction and do not silently use that identity.

The subsequent covariance calculation still needs the actual change between the original ordinary frame and the preglue frame, its source derivatives, and the correction from the nonzero physical residual. No global completed source state, strip-boundary trace theorem, cut/patch operator, inverse, or moving-endpoint adapter follows from this package alone. The action remains Open.

## Validation conclusion

No concrete mathematical, declaration-visibility or API defect was found in the two frozen files. The full symbol, compactness argument, partial-derivative smoothness, original centre identity, a.e. translations and recovery-dependent quantifier order were all checked against the actual source interfaces.

This review used source reads, exact hashes and pinned API inspection only. It did not run Lean, Lake, a compiler, an audit or a cache operation, and it did not edit either candidate or any frozen dependency. Proof elaboration and kernel validation remain future gates; this report must not be used as evidence that they have passed.
