# Independent source review of the actual unweighted ordinary cutoff attachment

**Result: PASS for the mathematical construction, exact translated carriers and inspected production APIs. This source and its research ancestors remain UNCOMPILED. No fresh kernel acceptance, global glued inverse or final sliced inverse is claimed.**

## Exact source

Checkpoint: `5397b06f880bf3dc543aca661955502e5706d69f`.

Logical owner: `JainFirst/Pairwise/NativeContinuationPreglueOrdinaryUnweightedCutoffMaps.lean`.

Research path: `docs/research/continuation-readout-retention-6e96/ordinary-unweighted-cutoff-candidate/JainFirst/Pairwise/NativeContinuationPreglueOrdinaryUnweightedCutoffMaps.lean`.

SHA256: `e5ae0efdbbfcfdead2c25ff8d8686436a41bb860196288536c7888f091095836`; Git blob: `076aefce86c27873cc8946bccb71c12e9c344362`; 18,427 UTF-8 bytes / 318 LF lines.

I independently read the complete source, its README and provenance, and the relevant exact production definitions. Four public theorem commands and one private theorem command are written in the source, in addition to local instances. These counts do not replace a future actual-origin audit.

## Geometry stays at the original weight

C and T remain indexed by the original geometric δ throughout. The same Q, original tube radius, actual recovered coordinate, actual frame family member, both trace maps and original endpoint/collar certificates are passed to the preceding cutoff constructor.

StripFibreMap itself has no weight parameter. The new theorem uses the very A and D obtained from that constructor at each admissible neck, preserving their literal finite-frame formulas and closed-strip ordinary partition contribution. It evaluates their completed sourceMap methods at zero. It does not replace C or T by geometry constructed at zero weight.

The new norm bound at zero is proved again from the fields' actual value-plus-full-source-derivative estimate. It is not inferred by identifying two different weighted source norms.

The constant B is obtained once before the eventual neck quantifier and every admissibility proof. The proof only intersects the existing eventual set with R at least 64. The same B and the same A/D witness at each neck are then returned with the stronger conclusions. There is no extra selection of Q, C, the original component, or a previously fixed external existential witness.

## Four actual translated completed maps

For shift a, the ordinary plane field on the common coordinate is `shiftedStripPlanes C.planes a`. The original production source translation maps the unweighted original component into precisely this shifted-plane carrier.

The forward source map is the actual A.sourceMap at zero after the original unweighted source translation. The reverse source cut is the genuine inverse source translation after D.sourceMap at zero. The forward target merge and reverse target cut use the corresponding measure-preserving target translations and the same A/D value maps.

The signs agree throughout: a = +R for negative breaking and a = -R for positive breaking. In the positive proof, the earlier s-R field is normalized to s+(-R) before applying the production interface. The exact definition `shiftedStripPlanes` is marked `@[expose]` in the pinned production source, so this comparison does not require an unrecorded import-all or a new plane equality premise.

The original numerical weight is therefore preserved as geometric data, while the intermediate translated carriers are explicitly unweighted. No weighted translation isometry is asserted.

## Literal raw-jet readbacks

The forward almost-everywhere theorem composes the actual production transport identity with the actual source translation identity. At z its result is
`stripFibreJetField A.toFun z (x.val (z + (a,0)))`.

The reverse theorem first uses the actual reverse source translation and pulls the production D transport equality through the measure-preserving shift by -a. Its result at z is
`stripFibreJetField D.toFun (z + (-a,0)) (x.val (z + (-a,0)))`.

Both formulas contain the full three-slot raw jet. They retain derivatives of the varying frame and cutoff, with no smooth representative chosen for a completed input. The orientation of the measure-preserving pullback and the order of composition agree with the production definitions.

The relevant native patch, source-cut, merge and target-cut definitions are exposed. The candidate directly imports-all FibrePartition and BlockF2FibreFieldTransport for its exact source-map reductions. The non-exposed implementation of reverse source translation is used through its public norm and almost-everywhere theorems rather than unfolded.

## Uniform operator bounds

The private helper uses the previously proved pointwise bounds
`norm A ≤ B`, `norm DA ≤ B + (64 Dcut/R)B`,
and the analogous bounds for D. From R at least 64 it derives
`64 Dcut/R ≤ Dcut`.

The two value-plus-derivative sums are then bounded by B*(2+Dcut). Production `norm_sourceMap_le` applies directly at weight zero and exponent p. Production `norm_targetMap_le` supplies B for both target maps.

The source translation and reverse source translation preserve the full unweighted raw-jet norm and therefore have operator norm at most one. The target translations are the actual measure-preserving linear isometries. The continuous-linear-map composition inequality gives all four displayed native translated-map bounds, with no extra factor depending on the neck or shift.

The source proof does not use a norm of a directional inverse, a frame constant assumed as an input, or a bound transported through an unidentified weighted equivalence. The generic helper requires only the normed real vector-space assumptions present in the production APIs and Fact(1 ≤ p). The concrete signed conclusions use p=4.

## Exact production API bindings

I fetched the following sources at `823065e09d10b0251c770b0f399ce9424fd15f50` and checked the indicated definitions and formulas.

| Production file | Git blob | SHA256 |
| --- | --- | --- |
| `StripFibreCutOperator.lean` | `d13065413ec296497debeaa14249dcfd8910fd77` | `da397436b3ec44a16af3680936609ab473d386e5b8e7bc739cd1f47a3fbbbbb4` |
| `StripFibreSpliceOperator.lean` | `faa56612c42bb8e7ab903cb714d44edcb9f618d5` | `f5448b96a815a6c8070811411aa0e3d7760a8c0192325b789c6b0dd2aec80ea5` |
| `StripSourceTranslation.lean` | `db5526ca6bf1e4c101d4e8b8ccc0e618aab4fdad` | `5487925a5b7364c0102fa8159e4be7196f11d0a9ede567c30fdaaff9dfe4d470` |
| `StripSmoothWeightSplice.lean` | `4ee931071076c2054c4aed0f689faf581bc42d43` | `813115e12820c9bf0be5850f2691661a7f8afac186b9ebacd83419a895dad48c` |

These logical paths are under `JainFirst/Native/StripAnalysis/`. The exact cutoff norm and FibrePartition APIs were independently checked in the preceding c488 review, which is also a source-only review.

The production patch/source-cut and merge/target-cut composition theorems cancel the opposite translations exactly. The new file retains the same A/D pointwise ordinary partition contribution needed for those existing identities. It does not itself add the central summand or prove the completed full partition.

## Final gauge and remaining inputs

I checked the README's stated final interface against the actual production theorem `exists_weightedRightInverse_of_smoothWeightSpliceSymbol`. It takes an actual right inverse for the exact smooth-weight symbol on the unweighted carrier and the unit longitudinal symbol identity, then returns a right inverse at the same original δ with norm factor
`exp(2*abs δ) * (1+abs δ)`.

Its source equivalence is `stripWeightGauge δ 0 P p`, and its target equivalence is the corresponding smooth weight target gauge. The bound is uniform in the plane field. The new source neither duplicates this theorem nor assumes that the missing global unweighted inverse already exists.

The directional component theorem is a different interface. At p=4, the production right-inverse result still requires the actual directional operator to be Fredholm, the same original weighted operator to be onto, the unit longitudinal coefficient identity and the admissible signed slope. It uses the actual directional maps and dense target range; this file does not assert that the directional source map is an equivalence or supply those remaining component inputs.

Thus the attachment is a concrete reduction to existing translated completed-map APIs. Residual/coefficient comparison, the central maps, global partition, retained kernel/phase control and the final sliced inverse remain separate obligations.

## Source status

The new ambient variable declarations spell out the original model and point types directly, preserving their objects. This is a source-level response to the earlier captured-alias pattern, not a reproduced compilation result for this module. The frozen c488, local/boundary-frame and earlier recovery dependencies retain their separately documented elaboration obligations until faithful revisions pass actual compilation.

No mathematical discrepancy or additional concrete API blocker was found in this file. This review ran no Lean/Lake process and changed no proof, manifest, workflow or cache. The continuation action remains Open.
