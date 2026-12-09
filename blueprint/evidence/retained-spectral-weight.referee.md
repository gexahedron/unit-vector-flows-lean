# Retained spectral-weight source referee

**Verdict:** no mathematical or retained-witness contract blocker found in the candidate at SHA-256 `feb3b425ce89ba8625a7df2eecd13504896475b7591270dd4c875c4c5a823ffe`. This is a source review only; I did not compile or audit kernel axioms. The finite theorem supplies the exact mathematical conclusion requested by the currently Open `cylindrical-test-curves--common-spectral-weight` action. Compilation/exposure remains a separate check.

## Retained witnesses

- `nativeTraceEnds_uniform_spectralWeight_of_retainedFamily_endpoints` (candidate lines 51–103) takes the entire `P : Finset E × Bool → StripData σ` as an input. Its hypotheses, dependent gap domain, spectral constructor and conclusion all use the same `P i`, original full chord `g`, lower graph brane, literal upper `nativeTraceEndStageBrane`, and `chordFlow (P i) 0`. Its only selections are the gaps and the single weight.
- The reference corollary (107–125) takes `reference` and the already selected `a` as inputs and only substitutes `P i := sphereHeightStripData (reference i) a`. The aligned corollary (129–152) substitutes the exact `nativeCylindricalAlignedReferences h₀ upper hUpper` into that result. Neither calls a height selector, returns another height, identifies distinct references, or replaces their complex structures. `sphereHeightStripData` preserves each reference complex structure definitionally (`HeightPairFlow:40–46`).
- The original aligned selector (`NativeCylindricalEndsAlignedReferences:50–93`) provides `hEnd` and `hFinite` for this exact same `a` and family (59–64). Its lower model/embedding reduce to the candidate's graph brane model/embedding (`V2/Application:150–160`). The chord abbreviation (`NativeCylindricalEndsSpectral:49–51`) is the complete `HamiltonianChord` carrier with the literal endpoint supports, rather than an endpoint-only or isolated-strip surrogate. `nativeTraceEndStageBrane` retains the compact source/model and replaces only its embedding by the supplied literal stage map (`EndsLagrangian:291–299`).

## Actual realization and common minimum

At candidate 65–73, `nondegeneratePair_chordFlow` applies pointwise to the same `P i` and `hEnd i`, using the actual Lagrangian embeddings and complementary dimensions. At 74–81, `exists_endSpectralRealization_chordFlow` produces a realization for that same original chord. The original constructor (`ChordEndRealization:60–150`) uses its full path, inverse actual flow differential, actual pulled complex structure and exact brane tangent planes. The candidate does not assume an arbitrary desired gap. The extraction at 85–86 reaches the positivity conjunct of `SpectralGapRealization` in `EndSpectralRealization` (`V2/Strips:145–165`; `V2/Sobolev:103–108`).

The dependent sigma `Σ i, nativeTraceEndFamilyChord … (P i) i` (87–94) is finite: the base `Finset E × Bool` is finite from `[Fintype E]`, and each exact fiber is finite by `hFinite`. Installing `Fintype.ofFinite` for these fibers supports the sigma enumeration. In the nonempty branch, `m` is the minimum over every index/chord pair, hence `m > 0` and `m ≤ gap i g`. Choosing `δ = m/2` gives `0 < δ < gap i g`, exactly `AdmissibleWeight`. In the empty branch, `δ = 1` is positive and any proposed `i,g` contradicts emptiness; there is no unsupported nonempty-carrier premise.

## Comparison and scope

The original `EndsSpectral:74–113` handles one common datum; `140–195` selects a new height before applying the same pointwise spectral/minimum argument. The new general theorem extracts that latter argument with the datum family supplied in advance, and its aligned corollary exposes the exact retained application missing from the active action.

The result concerns original compact-end equations. It does not claim transport to a reindexed noncompact cylindrical operator, Fredholm realization, regularity, or continuation. The resulting single `δ` and gap family must be retained by downstream applications, as the active action requires. No canonical source, Git state or blueprint file was modified during this review; only this report and its receipt were written.

Full consulted source hashes and the reviewed action snapshot are in `receipt.json`.
