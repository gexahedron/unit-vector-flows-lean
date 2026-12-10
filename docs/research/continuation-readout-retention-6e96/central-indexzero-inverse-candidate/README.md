# Original central index-zero inverse attachment

**Status: uncompiled research source.** This checkpoint adds one candidate owner with two public theorems. It does not change production source, a contribution manifest, a workflow, the paper, or the blueprint. Independent source review and a real compiler gate are still required.

## What the candidate proves

For the literal retained continuation chart `C`, the literal represented state `x`, and the original parameter `a`, let

```text
D = fderiv (fun q => C.sectionMap (q,a)) x.
```

The hypotheses are the original component properties `D.IsFredholm`, `Surjective D`, and `D.index = 0`. TauCeti's pinned index API derives bijectivity from these properties; Mathlib's Fredholm API then gives a continuous linear inverse.

The first theorem applies this to **every** actual coefficient `N` satisfying the already established derivative identity and the longitudinal identity `N(z)(0,v,0)=v`. The production smooth-weight gauge gives the inverse on the unweighted source for `stripSmoothWeightSpliceSymbol N δ`. Its construction is the genuine equivalence
`G.symm.trans (e.trans T)`, where `G` is the original source gauge and `T` its target gauge. No constant frame or translation claim is made.

The second theorem obtains `N` from `RetainedReadoutAt.exists_stateCoefficient` at the same `C,x,a,δ`, derives a two-sided completed inverse, finite-dimensional kernel and kernel dimension zero, and supplies the positive bound `max 1 ‖Q‖`. These are fixed before any neck parameter appears.

## Why the first theorem is separate

The central cutoff supplier already chooses its own actual coefficient before the neck. A caller may pass that exact coefficient and its actual derivative/longitudinal proofs to the first theorem. It does not need to assert that this coefficient is equal to a different existential choice. This avoids an unnecessary coefficient-selection mismatch.

## Exact input boundary

`NativeRegularAt` retains Fredholmness, onto regularity, and equality of the actual index with the retained chart-centre index. It does **not** assert that the index is zero. Here index zero is the original index-zero component property from the breaking contract, attached to that same derivative; it is not a new analytic inverse premise. If a caller stores zero only at the original centre, its retained index equality gives the required actual-state zero.

The readout certificate remains indexed by the same chart and state. Obtaining that certificate must use the stronger initial regularity selection or an already retained certificate. This file does not enrich an old weaker chosen chart or choose a replacement state.

## Scope and remaining assembly

This removes the central local-inverse and central rank-zero obligations from the native assembly once the original component properties are attached. It does not yet assemble the two component patches, reconcile independently supplied preglue coefficient representatives, transport the source/target partitions and commutators back to the original weighted carrier, or close the phase budgets. The existing `Splice.exists_onePhaseInverse_of_component_cuts` supplies the full sliced inverse after those actual attachments. Finite-carrier uniformity then follows from the existing `Finite.exists_common_onePhaseInverse_of_finite`; proving the geometric carrier finite remains separate.

## Validation performed

The author read the complete candidate and the pinned index, Fredholm, inverse, state-coefficient and smooth-gauge APIs. The candidate uses declaration-local `C,x` and the same explicit original indices as the accepted readout API, preserving the prior dependent-binder repair. The two theorem hypotheses are explicit; no proof-only section hypothesis is left implicit.

This is a source/API check, not successful elaboration. No Lean command was run. The native workspace was offline while this checkpoint was prepared; immutable GitHub source and the full-byte hashes in `PROVENANCE.json` are the evidence. The exact source is 7780 UTF-8 bytes with SHA-256 `388eaec8c1944977b0ac09a83ec05c40b2920e1d2b12bf6aac2d7bd8f2c6d4ee`.
