# Independent source and API review: the original retained state's index-zero inverse

Review date: 2026-12-10. Reviewer: evidence_review, independently of the source author.

## Finding and exact scope

**PASS for the bounded mathematical, binder, source-origin and inspected API review of the exact candidate below.** I found no concrete mathematical or inspected API blocker. This is an uncompiled source review. It does not claim successful Lean elaboration, warning-free compilation, emitted declaration types, fresh receipts, or acceptance of a future package.

The two conclusions concern the derivative of the same original retained chart at the same represented state and parameter. The first theorem works with every supplied coefficient representing that derivative; the second obtains one such coefficient from the already retained readout and constructs its inverse. Their assumptions retain the actual derivative's Fredholmness, surjectivity and index zero. These component properties must be supplied by the original geometric caller. This file does not establish them for an arbitrary chart or replace them with a desired inverse premise.

The continuation breaking sliced-inverse action remains Open. No blueprint, paper, workflow, production source or acceptance record was changed by this review.

## Immutable candidate and source provenance

| Item | Exact identity |
| --- | --- |
| Candidate commit | `c4132c4d4cc9cd5b7c3bdb82801e2e369801da9b` |
| Candidate tree | `fad46fa3b14105f6f34cc14657ca03700c318aab` |
| Direct parent | `916e927b6bdb9dde0f3dc155eb1594edf171711c` |
| Logical owner | `JainFirst.Pairwise.NativeRetainedContinuationIndexZeroInverse` |
| Source size | 7,780 UTF-8 bytes; 150 line feeds |
| Source SHA-256 | `388eaec8c1944977b0ac09a83ec05c40b2920e1d2b12bf6aac2d7bd8f2c6d4ee` |
| Source Git blob | `7ff1d7f9ed1f9aeb4e3b53312b68720f72f6fd36` |
| README blob | `dfbfbbcf07d4cf531e371854d7529569eb884432` |
| Provenance blob | `245b11f7ebf8f3bd3e3fa46851504d17f4de9c59` |

The complete immutable comparison has exactly three research-document additions: the candidate source, README and provenance. I independently fetched the full source and recalculated both its SHA-256 and Git blob identity; the complete source was read. The README correctly distinguishes actual-state index zero from the weaker retained equality between that index and the chart-centre index.

[Exact reviewed source](https://github.com/gexahedron/unit-vector-flows-lean/blob/c4132c4d4cc9cd5b7c3bdb82801e2e369801da9b/docs/research/continuation-readout-retention-6e96/central-indexzero-inverse-candidate/JainFirst/Pairwise/NativeRetainedContinuationIndexZeroInverse.lean).

## Source-written inventory and hypothesis retention

The owner has exactly two source-written public theorem heads, no public definitions, no structures and no explicit private theorem helpers. Its three local instance commands are the exponent-four `Fact`, `centralInverseFibreProper`, and `centralInverseJetProper`. The last instance contains a local finite-dimensional dictionary for continuous linear maps. These source-written observations do not predict generated Lean names, privacy, declaration counts or axiom totals; a fresh exhaustive actual-origin audit must check all of them.

Both `C` and dependent `x : StripW1p δ C.planes 4` are declaration-local. The second theorem's `RetainedReadoutAt` explicitly supplies the original E/A/X/H/M/I, form, continuation and end data, family, weight, branes, input/output, inclusion, chart and state indices. This preserves the accepted dependent-binder repair. Every theorem-specific proof premise is explicitly in its declaration, including all three operator properties; there is no proof-only ambient hypothesis awaiting an `include`.

The ambient chart notation denotes the existing `RetainedNativeChart` on `X × (Point →L[ℝ] X)`. The source does not manufacture a new chart, a new state or a new boundary-plane field. Properness is derived by its local instances from the already stated finite-dimensional normed spaces. Neither theorem demands a new desired operator bound.

### First theorem: every already supplied actual coefficient

```lean
theorem originalRetainedState_smoothCoefficient_isInvertible
    {C : Chart} {x : StripW1p δ C.planes 4} (a : HilbertParameters)
    (hFred : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).IsFredholm)
    (hOnto : Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x))
    (hIndex : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).index = 0)
    (N : Lp ((E × E × E) →L[ℝ] E) ∞ ν)
    (hN : fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x =
      stripJetOperator δ C.planes 4 N)
    (hLong : ∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) :
    (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).IsInvertible
```

This is a universal coefficient statement. Its `N` is supplied before the actual derivative identity `hN` and the longitudinal identity `hLong`; it is not chosen in this proof. A later central supplier may use its own already selected N by passing those two actual certificates. No equality between independently chosen coefficients is required.

The first theorem does not need nonnegativity of δ for the genuine smooth gauge. Its use of that gauge is valid for the original real δ. The second theorem retains `0 ≤ δ` because the accepted state-coefficient constructor requires it.

### Second theorem: coefficient and bounded two-sided inverse

```lean
theorem RetainedReadoutAt.exists_indexZero_componentInverse
    {C : Chart} {x : StripW1p δ C.planes 4} (g : RetainedReadoutAt
      (E := E) (A := A) (X := X) (H := H) (M := M) (I := I)
      (form := form) (D₀ := D₀) (Pminus := Pminus) (Pplus := Pplus) (O := O) (K := K)
      (family := family) (δ := δ) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output)
      (incl := incl) (C := C) (x := x))
    (hδ : 0 ≤ δ) (a : HilbertParameters)
    (hFred : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).IsFredholm)
    (hOnto : Surjective (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x))
    (hIndex : (fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x).index = 0) :
    ∃ N : Lp ((E × E × E) →L[ℝ] E) ∞ ν,
      fderiv ℝ (fun q ↦ C.sectionMap (q, a)) x = stripJetOperator δ C.planes 4 N ∧
      (∀ᵐ z ∂ν, ∀ v : E, N z (0, v, 0) = v) ∧
      (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).IsInvertible ∧
      FiniteDimensional ℝ
        (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).ker ∧
      Module.finrank ℝ
        (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).ker = 0 ∧
      ∃ Q : StripLp (E := E) 4 →L[ℝ] StripW1p 0 C.planes 4,
        ∃ B : ℝ, 0 < B ∧
          (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)).comp Q =
            ContinuousLinearMap.id ℝ (StripLp (E := E) 4) ∧
          Q.comp (stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)) =
            ContinuousLinearMap.id ℝ (StripW1p 0 C.planes 4) ∧
          ‖Q‖ ≤ B
```

The existential N, inverse Q and positive bound B are produced for fixed C, x, a and δ. No neck parameter occurs. This fixes them before any later neck parameter, but does not assert a uniform bound across an arbitrary family of charts or parameters. Finite-carrier assembly, where available, remains a separate step.

## Pinned primary APIs independently checked

I fetched and rehashed all eight primary inputs recorded by the author. The inspected versions are pinned below; the prospective base's `lake-manifest.json` independently confirms TauCeti aa3cfad1274c06cff25f2b58848498b3c3f68d0f and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

| Input | Pinned ref and Git blob | SHA-256 |
| --- | --- | --- |
| Accepted retained-state coefficient | main checkpoint `916e927b`; blob `05fa4ea4a9585850e8ee8062839169088a63d4eb` | `9bac3ef3f4cee6ff09f5bfb893503eefbdb9cd8aabf5223cddeaa9bd83998dde` |
| Smooth-weight splice gauge | `916e927b`; blob `4ee931071076c2054c4aed0f689faf581bc42d43` | `813115e12820c9bf0be5850f2691661a7f8afac186b9ebacd83419a895dad48c` |
| Original regularity data | `916e927b`; blob `e6ac72bb7723d640fb5fe5ea4841f2f9a5a6653d` | `a890351859b165d005e9bb197bccbdf182eb96ca280d88a68dff553f7907d507` |
| Accepted readout geometry | `eef58a648dac0e91197484fffa725110bcd1be75`; blob `d8f598c7904ac081c36597fcdf0a683360129d66` | `301171a15a4c4636a5de6a2a760f764d7594961ad03bc12730ac7cf5785e420a` |
| TauCeti continuous-linear-map index | `aa3cfad1`; blob `3f717116c1deefbf976c0c69110b52b4928a1dba` | `16b9f0d993b75d64010853cb0a2075018805af2e17055bc9ca6234b95438ae23` |
| TauCeti Fredholm basic | `aa3cfad1`; blob `c8eddb4327c9043e37dfeb3fd43084f03da6b0f3` | `cb1a6a77265de3070362fe42c5773d1044c7c53855516dd5492e587eefc73564` |
| Mathlib Fredholm basic | `fc4f59e5`; blob `6f8abc5c8ad7e3a26fd394d750df66c48b4079e4` | `fd90c6bf222e0bbbad173b4761cf79962e32601968525004aaa1d5df11621449` |
| Mathlib continuous-linear-map invertibility | `fc4f59e5`; blob `40c4d5be0df09f35005f2216fba7306ef0b9d26f` | `804254bd380ec09a3dc58a136b37dbf3b7df484ad3e2e9c059bf95eed2a1509f` |

Primary API locations: [TauCeti Index](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Topology/Algebra/Module/ContinuousLinearMap/Index.lean), [TauCeti Fredholm](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Analysis/Fredholm/Basic.lean), [Mathlib Fredholm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Operator/Fredholm/Basic.lean), [Mathlib invertibility](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Algebra/Module/ContinuousLinearMap/Invertible.lean).

## Proof review

### Fredholmness, onto and zero index give an actual continuous inverse

Let D be the literal `fderiv ℝ (fun q ↦ C.sectionMap (q,a)) x`. The pinned TauCeti theorem `bijective_of_surjective_of_index_eq_zero` takes the finite-dimensional kernel proof, surjectivity and zero index in precisely the order used here. `hFred.finite_ker` supplies the required finite kernel. The index is the actual continuous-linear-map index, with integer codomain, not a separately asserted kernel dimension.

Mathlib's `isInvertible_iff_isFredholm_and_bijective` then gives `D.IsInvertible`. Its hypotheses are satisfied by the real normed spaces already present; this use does not introduce an unstated Banach-completeness premise for the source or target. The pinned definition of `IsInvertible` is an actual continuous linear equivalence e with coercion equal to D. Thus the proof's `obtain ⟨e, he⟩` has the exact equality orientation subsequently used.

### Exact smooth-gauge orientation

Write Dzero for `stripJetOperator 0 C.planes 4 (stripSmoothWeightSpliceSymbol N δ)`, G for `stripWeightGauge δ 0 C.planes 4` and T for `stripWeightTargetGauge δ 4`. The production theorem, under the exact pure-longitudinal identity hLong, states:

```text
Dzero ∘ G = T ∘ stripJetOperator δ C.planes 4 N.
```

Rewriting with hN gives `Dzero ∘ G = T ∘ D`. Therefore the desired continuous linear equivalence from the unweighted source to the original completed target is `T ∘ e ∘ G⁻¹`, encoded by `G.symm.trans (e.trans T)`. The proof evaluates the gauge identity at `G.symm y`, cancels G with its actual inverse, and uses `he` at that same point. The final equality has exactly the orientation required by the `IsInvertible` witness.

This argument uses the genuine smooth source and target equivalences. It does not use weighted translation as an isometry, a constant-frame shortcut, a directional-gauge inverse, or a zero-defect assumption. No unfolding of an unavailable private gauge implementation is required: the supplied equality, equivalence operations and evaluation identities suffice.

[Pinned smooth-gauge theorem](https://github.com/gexahedron/unit-vector-flows-lean/blob/916e927b6bdb9dde0f3dc155eb1594edf171711c/JainFirst/Native/StripAnalysis/StripSmoothWeightSplice.lean).

### Same readout, one coefficient choice and zero-dimensional kernel

The accepted `RetainedReadoutAt.exists_stateCoefficient` returns N together with a raw coefficient representation, the actual derivative equality and the pure-longitudinal identity. The candidate discards only the unused raw representation proof; it retains the very same N and the two certificates needed by the first theorem. It does not call a different coefficient constructor or replace the original derivative.

The resulting hInv supplies surjectivity, bijectivity, Fredholmness and a finite-dimensional kernel. TauCeti's `finrank_ker_eq_iff_index_eq` under surjectivity and `index_eq_zero_of_bijective` give kernel finrank zero. The `Nat.cast_zero` simplification bridges the natural zero on the finrank side and integer zero on the index side. The separate finite-dimensional kernel conjunct is supplied by `hInv.isFredholm.finite_ker`; this is not an argument from the meaningless finrank of an infinite-dimensional space.

The returned Q is exactly `Dzero.inverse`. The pinned `self_comp_inverse` and `inverse_comp_self` prove both target and source identities, respectively. The bound is `max 1 ‖Q‖`, positive by the left maximum inequality and at least the norm by the right maximum inequality. No neck-dependent inverse or norm bound is selected.

[Accepted same-state coefficient constructor](https://github.com/gexahedron/unit-vector-flows-lean/blob/916e927b6bdb9dde0f3dc155eb1594edf171711c/JainFirst/Pairwise/NativeRetainedContinuationStateCoefficient.lean).

## Caller boundary

The existing `NativeRegularAt` record retains Fredholmness, onto regularity and equality of the actual index with the retained chart-centre index. It does not itself prove that either index is zero. A genuine original index-zero component supplies this remaining equality, possibly by combining its centre-index zero with the retained index equality. The candidate explicitly demands the actual-state zero and therefore does not silently strengthen `NativeRegularAt`.

Likewise, the second theorem needs a `RetainedReadoutAt` for the same C and x. It may be supplied by the stronger initial selection or an already retained certificate. This source does not retrofit a new readout certificate onto an arbitrary chart selected by an earlier weaker existential theorem.

The first theorem's universal N interface is appropriate when another supplier has already fixed its actual coefficient. The second theorem is an initial coefficient-and-inverse choice for callers that need it. Neither formulation proves that two independently chosen coefficients or inverses are equal. Subsequent assembly must choose the appropriate interface consistently.

No phase normalization, component cutoff, off-centre frame comparison, glued operator, full sliced inverse, carrier finiteness or uniform family bound is proved here. No source written by the pending central or ordinary cutoff chains is imported.

## Prospective historical-base checks

The designated future base is `5cdc32f0f225d0a49e8c075f48a25482bbd55143`, tree `6e6a15d2e19ee5ee4c45e8b5077285e0cfb4eb6c`, direct child of `0eb00976db8c80664d96253300f7514207958839`. I independently fetched this commit metadata and the following full files from that exact ref:

- The accepted state coefficient has the same 05fa4ea4 Git blob and 9bac3ef3 SHA-256 listed above.
- Its generic spatial coefficient is the accepted c2cf38e0 blob / 9a8f3532 SHA-256; accepted readout geometry is d8f598c7 / 301171a1; the relative state derivative is 972012ee / ff41d2a2.
- The smooth-gauge source is byte-identical to the pinned input above.
- PhaseColumnOperator, PhaseColumnResponse, PhaseColumn, StationaryDirectionalStrip, StripDirectionalGauge, StripWeightOperatorTransport and BlockF2WeightGauge are byte-identical to the respective exact sources already reviewed for the separate physical-column defect theorem at 2924abccee63b5df6acc993d0f14b6581db2f9a0.
- The manifest pins the same inspected TauCeti and Mathlib revisions; lean-toolchain is `leanprover/lean4:v4.36.0`.

These are explicit source/API dependency comparisons, not a claim that an entire repository or every transitive external source was revalidated in this review. A future contribution must pin its complete source/control inputs, compile both implementation owners and its audit, and check the original fresh receipts and full emitted contracts. Presence of unrelated pending central owners elsewhere in the historical tree does not import them into these two owners.

## Remaining validation

The complete source-written proof, quantifier order, same-object binding and the inspected pinned APIs pass this review. The native host was offline during this review; no compiler was invoked and no acceptance wrapper was executed. Future actual-origin audit output must verify both public theorem contracts and every generated declaration, including local instances, for exact owner, export status, closed types and stored bodies, safety and recursive axioms. It must not infer generated counts from the three source-written local instance commands.

A prospective audit may additionally cover the independently reviewed physical-column defect theorem as a second owner. That is a separate source-design artifact and does not turn this review into a compiler result.
