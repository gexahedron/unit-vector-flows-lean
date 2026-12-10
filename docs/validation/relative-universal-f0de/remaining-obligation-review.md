# Exact remaining obligation and predecessor boundary

Independent review by `/root/coordination`, 10 December 2026. This review concerns `continuation-analysis--parameter-universal-onto`; it does not claim another lane's construction or change a blueprint status.

## Conclusion

The smallest remaining mathematical adapter for this lane is a finite-dimensional restriction of the **same retained geometric derivative**. The existing action `continuation-analysis--parameter-fredholm` asserts Fredholmness of the state-plus-neck derivative with the original relative parameter fixed. Restricting that operator to the state subspace gives Fredholmness of the exact state block used by the current cokernel argument. The proposed `GeometricFredholm` consumer performs that restriction without adding a separate state-Fredholm premise or choosing another chart.

The native zero-chart homeomorphism belongs to the existing `parameter-sections` predecessor. It need not be constructed again to prove this onto statement at a given native solution. Its eventual production must nevertheless retain the same section witnesses consumed here.

An explicit dependency on the **existing** `parameter-fredholm` action is a legitimate correction of an omitted analytic input. The original onto conclusion, selected data, weight and quantifiers remain unchanged. The action stays **Open**: neither a new dependency edge nor a conditional kernel theorem establishes its still-open predecessors or an unconditional proof.

## Exact records inspected

The preserved [original-action.json](original-action.json) is bound to baseline `30dfdad5fc88cc08436c3f1e4a98f24134aad287`; SHA-256 `9fd82cc9cd9766edfaa1863b35bf47785db4ea42ff698af877faf6fa32b7b898`. Its original dependency list contains `parameter-data`, `parameter-sections`, and fixed-comparison `universal-onto`. It does not contain `parameter-fredholm`.

The exact active build candidate checked during this review was `030846d7f02238dc4ae4c8aefb6031860aead1af`. This review does not modify that candidate or reinterpret its pending compiler evidence as evidence for later sources.

Latest main advanced to `57f24704ded209067fedc2274e8fd002353759b1` by merging PR #211. The complete comparison with `30dfdad5` contains four commits and thirty added files, exclusively the `ContinuationBreakingSlicedInverse` implementation namespace, its unique manifest and its validation documents. No existing source, configuration, controller, manuscript or blueprint file changed. None of the current relative-universal imports uses that newly added namespace, so this main delta does not change the contribution's dependency cone or overlap its claim.

## What the original onto action requires

The original statement is pointwise at **every native solution** of the retained `H_{τ,c}`, with `τ > 0`, every relative parameter and every ordered pair of full chords. Its conclusion is surjectivity of the literal derivative of the section supplied by `parameter-sections`, in state, neck and relative parameter, at the retained weight. It does not ask this action to prove that arbitrary completed zeros are native, that the parameter-section chart is a homeomorphism, or that those charts form a countable cover.

Those distinctions are already explicit in the predecessor contracts:

- `parameter-sections` constructs the jointly smooth original residual, the actual parameter tangent term in the same frame and completion, and local native zero correspondence, including relative boundary charts.
- `parameter-fredholm` asserts that, at fixed relative parameter, the derivative in state and the actual neck parameter is Fredholm on that retained original completion. Its assumptions require exactly the actual state block and actual moving boundary variation; a zero-H or fixed-comparison replacement is prohibited.
- `parameter-chart-cover` separately handles a countable cover by the retained native zero charts.

Consequently, a theorem which consumes the supplied native solution, original tube, exact physical readbacks and exact geometric Fredholm conclusion is within this lane. If a predecessor instead supplies Fredholmness of an independently constructed chart, that does not meet the predecessor's own same-section contract. The remedy is its exact witness attachment, not silently replacing our section or duplicating native chart construction here.

## Manuscript comparison

The reviewed manuscript is [the current simplified TEX](../../../paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex), SHA-256 `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`. The main delta above leaves those bytes unchanged.

The paragraph on relative homotopies fixes the selected comparison parameters and uses

\[
H_{T,c}(s,t,x)=g(T)\bigl(P^+_{b_++\alpha(T)c_+}(s+T,t,x)
  +P^-_{b_-+\alpha(T)c_-}(s-T,t,x)\bigr).
\]

Both multipliers are positive at each positive finite neck, and the relative additions vanish at the designated limiting faces. The manuscript permits overlapping windows. Its later genericity argument uses one geometric homotopy parameter for index-zero strips. The earlier fixed-boundary discussion places continuation transversality in the usual retained-boundary Floer framework.

The present relative-column identity includes both `g(T)` and `α(T)` and preserves the same selected members. Its weighted-density step is pointwise in the finite neck, with no uniform inverse estimate as `T` approaches zero or infinity. The geometric-Fredholm adapter retains the actual neck column and makes no ordinary-translation identification. These are faithful to the displayed family and expected-dimension argument. Requiring the actual Fredholm predecessor records the functional-analytic input to the cokernel proof; it does not modify the manuscript's mathematical claim.

## The smallest operator adapter

Write the retained joint section as `Σ(x,(τ,c))`. At the original centre `(0,(τ₀,c₀))`, the accepted source API `moving_geometric_hasFDerivAt` identifies its derivative at fixed `c₀` as

\[
D_{(x,\tau)}\Sigma_{c_0}=L\oplus B_\tau,
\qquad
L=D_x\Sigma,
\]

where both operators are built from the same tube and the same coefficient witnesses. The new input `hGeo` is precisely Fredholmness of this fixed-`c₀` derivative, the conclusion of the existing `parameter-fredholm` action.

The state inclusion `ι(x)=(x,0)` is Fredholm because its omitted domain is one-dimensional. The reviewed implementation derives this using the pinned library, without additional completeness assumptions on the source or target:

1. The projection represented by `id.coprod 0` is Fredholm by `IsFredholm.coprod_of_finiteDimensional`.
2. Its composition with `inl` is the identity. `IsFredholm.comp_iff_right` therefore makes `inl` Fredholm.
3. Compose the actual Fredholm geometric derivative with `inl`. The identity `coprod_comp_inl` gives exactly `L`, hence `L.IsFredholm`.
4. Apply the existing actual-family relative-direction/cokernel theorem to this same `L`. Its conclusion is onto-ness of the literal full derivative of `Σ`.

The source-level review of the two proposed declarations, `isFredholm_of_coprod_finiteDimensional` and `retained_moving_section_surjective_of_geometricFredholm`, found no new analytic premise, changed norm, target, weight, frame, family or native endpoint. The original native solution and coefficient-readback hypotheses are explicitly retained in the exported declaration. Compiler validation and the expanded actual-origin/type/axiom audit remain necessary.

This is smaller than the alternative [packet consumer](research/PacketInterop.lean), which imports the peer's full paired index producer. That alternative remains a valid source-level route, but neither a paired Maslov formula nor a newly chosen existential chart is needed when the existing exact geometric-Fredholm predecessor is consumed directly.

## Dependency correction plan

The precise prospective graph edit is to append `continuation-analysis--parameter-fredholm` to this action's `needs` and explain the actual state-plus-neck restriction in its evidence. Preserve the statement, assumptions, witness references, status and frozen position. Keep `original-action.json` unchanged as the record of the omitted dependency.

This adds no new node and creates no cycle: `parameter-fredholm` depends on parameter-sections and the existing state-Fredholm analysis, while the onto action supplies a later transversality input. The eventual regular-parameter action already depends on both geometric Fredholmness and universal onto-ness.

The correction is legitimate only with the exact operator identity above. An arbitrary public `hFred` premise, Fredholmness of a comparison-family zero, or an independently selected tube would not discharge it. Likewise, adding the edge cannot be reported as proving the predecessor or making the overall argument unconditional. This review makes no live blueprint edit. The repository currently has no proved node with an Open predecessor; this contribution retains Open status and makes no count-reduction claim.

## Live coordination and remaining work

PR [#168](https://github.com/gexahedron/unit-vector-flows-lean/pull/168) remains Open at `62078c2465040950d86876bb9da27bb90f6c407e`. At this check there was no peer response after our [narrow-module request](https://github.com/gexahedron/unit-vector-flows-lean/issues/167#issuecomment-7572430236); its current full compiler/audit acceptance remains pending.

PR [#173](https://github.com/gexahedron/unit-vector-flows-lean/pull/173) advanced to `e2c54be5686547fbd816d3a88702142db7348b9c`. Its [latest claim update](https://github.com/gexahedron/unit-vector-flows-lean/issues/170#issuecomment-7572627768) records ten implementation passes and a SelectedAttachment elaboration failure in run nine, with Audit blocked and the repaired full rerun queued. It explicitly retains native homeomorphism construction and same-S normalization as open work. Its warning that weak/core zeros are insufficient applies to that native-chart predecessor; it does not enlarge our onto conclusion.

The owned next step is to compile the exact geometric-Fredholm consumer together with the existing five modules, extend the exhaustive audit to the two new public heads, and review the exact emitted types and source-bound receipts. The separately owned predecessor must ultimately supply `hGeo` for those same original section witnesses. No additional homeomorphism construction is needed inside the onto proof itself.
