# Compact paths contain endpoint arcs: independent mathematical referee

**Verdict: ESTABLISHED T2 for the original Hausdorff locally-real contract.** The proposed last-intersection/IVT/connectedness argument is sound after the explicit degenerate cases below. It retains the full containment in the original path image and the original ordered endpoints. It requires no classification of one-manifolds, global metrizability, additional native hypothesis or continuous old-time selector.

There is one required **formal-predicate correction**: use OpenPartialHomeomorph, or explicitly attach open source and target to PartialHomeomorph. Bare PartialHomeomorph does not express the original locally-real assumption. This corrects the formal rendering of the already required hypothesis; it does not add a new mathematical premise.

## Exact original and formal contract

The original node is `generic-topology--compact-path-arcs` at main `61607d9d81dc6be81a988d753e797a2e6d5eaa59`. It asks: for Hausdorff Y locally homeomorphic to open real subsets, any continuous h:[a,b]→Y, a<b, with distinct endpoint values admits a continuous injective alpha:[0,1]→Y, with the same endpoints in that order and range contained in h([a,b]). Coincident endpoints are only a degenerate point case. Equality of images is not claimed.

The exact local chart premise should be

```lean
∀ y : Y, ∃ e : OpenPartialHomeomorph Y ℝ, y ∈ e.source
```

with `[TopologicalSpace Y] [T2Space Y]`. One may equivalently use a PartialHomeomorph together with `IsOpen e.source` and `IsOpen e.target`. The source and target are the actual neighborhoods, and the same e is used for their inverse-map readouts.

I read the pinned Mathlib definitions independently. `Topology/PartialHomeomorph/Defs.lean:52` has only a PartialEquiv and continuousOn forward/inverse maps. `Topology/OpenPartialHomeomorph/Defs.lean:52` extends it with exactly open_source and open_target. Both source hashes and the pinned Mathlib revision are in math-review.json.

Bare partial charts can be singleton homeomorphisms: for every point y choose source {y}, target {0}, and the corresponding partial equivalence. Thus even a discrete two-point space satisfies the bare predicate but is not locally homeomorphic to open real subsets. More directly, for h(t)=t in Y=ℝ, the supplied singleton chart at t contains no image of a time neighborhood. Therefore the proposed local-neighborhood step cannot follow from that bare predicate. This is a counterexample to the purported chart interpretation/local step, not a claimed counterexample to the final arc-extraction theorem under weaker general hypotheses.

For formal endpoint notation, let I=Icc a b and let aI,bI be its endpoint subtypes. Let zeroI,oneI be the endpoint subtypes of Icc (0:ℝ) 1. The conclusion should retain all of:

    ∃ alpha : Icc (0:ℝ) 1 → Y,
      Continuous alpha ∧ Injective alpha ∧
      alpha zeroI = h aI ∧ alpha oneI = h bI ∧
      Set.range alpha ⊆ Set.range h.

Only distinct endpoint values demand Injective alpha. A constant path is not injective on the nondegenerate unit interval, so do not silently include equal endpoints in that conclusion.

## Fixed-image arc relation

Fix S=range h throughout. Define x R y if x=y or there is a continuous injective unit-interval path from x to y with image in S. Reflexivity is the equality alternative. Symmetry reverses the unit-interval parameter. Neither step changes S, endpoints, maps or topology.

For transitivity, equality alternatives need no construction. Suppose A joins x to b and B joins b to d injectively and continuously inside S. The image of A is compact because its domain is the compact real unit interval, hence closed in Hausdorff Y. No closedness of S itself is needed.

If d lies in the image of A, take the unique A-parameter tau with A(tau)=d. If tau=0, then x=d and the equality alternative proves the relation. If tau>0, the prefix u↦A(tau*u) is a continuous injective path from x to d inside the original A image.

Otherwise, let E be the B-parameters whose values lie in the **whole** image of A. E is nonempty because B(0)=b=A(1), and is closed in the compact unit interval because the A image is closed. It therefore has a greatest element r. Since B(1)=d is not in the A image, r<1. Set q=B(r), and let tau be the unique A-parameter of q.

If tau=0, the first prefix is degenerate; discard it. The nondegenerate B-tail u↦B(r+(1-r)*u) is already the required injective path from x=q to d. This case must not be handled by pasting a constant half-interval, which would destroy injectivity.

If tau>0, concatenate the A-prefix and B-tail. For 0≤u≤1/2 use A(2*tau*u); for 1/2≤u≤1 use B(r+(1-r)*(2*u-1)). Both parameter maps stay in their original unit intervals. Their values agree at u=1/2, so the closed-pasting lemma gives continuity. Each piece is injective. For a parameter strictly after r, maximality of r says the corresponding B-value does not lie anywhere in the A image; consequently the two retained piece images meet only at q. That proves global injectivity, including the joining endpoint cases. The new image stays in the union of the two old images, hence in the same fixed S.

This also covers arbitrarily many or infinitely many intersections between the original arcs: compactness and closedness provide a last parameter, not finiteness of the intersection set. The r=1 degenerate-tail case is excluded precisely by d not lying on A. No limit in a new carrier or continuous choice of preimage parameters is used.

## Local real-chart step, with containment

Fix an old time t in I and an open real chart e at h(t). Since h is continuous and e.source is open, a relative neighborhood of t maps inside that source. Choose a smaller relative convex interval J around t with that property. This works at a and b as relative neighborhoods; no extension of h beyond I is needed.

For s in J, the whole old closed interval between t and s remains in J. The real-valued chart composition on that interval is continuous. By IVT, its image contains every real number between e(h(t)) and e(h(s)), regardless of which time or which chart value is larger. In particular the entire affine segment joining those two chart values is contained in the actual chart image of that old path segment, and therefore in e.target.

Apply e's inverse to that affine segment. The inverse is continuous on e.target, so the resulting unit-interval curve is continuous. If h(t) and h(s) are distinct, chart injectivity makes their chart coordinates distinct; the affine segment is injectively parametrized, and the inverse preserves injectivity. Its endpoints are exactly h(t),h(s). Every point on the affine segment is e(h(v)) for an original v between t and s; the inverse identity on e.source therefore identifies the lifted point with h(v). This proves containment in the actual original path image, not merely in a chart neighborhood.

If h(t)=h(s), use the equality branch of R. No injective constant arc is asserted. Open target alone would not have justified affine-segment containment when it is disconnected; it is the IVT image of the same old segment that pays for that step.

## Connectedness closes the argument

Let C be the old times v with h(aI) R h(v). It contains aI. Around each t, the local argument above gives a relative neighborhood J such that h(t) R h(s) for every s in J.

If t lies in C, transitivity puts all of J in C. If t lies outside C and some s in J lay in C, symmetry of the local relation followed by transitivity would put t in C, a contradiction. Thus C and its complement are both open in the original interval. Connectedness of I forces this nonempty clopen set to be all of I. In particular h(aI) R h(bI). Their assumed inequality removes the equality alternative and supplies the desired injective alpha in S.

No hypothesis of Hausdorffness is inferred from local charts; it is the original explicit T2 premise used to make the first compact arc image closed. No global chart transition, countable atlas, global metric, one-manifold classification, or exhaustion by arbitrary building images appears in this proof.

## Scope and provenance

The mathematical proof establishes exactly this generic action. It changes no original path or chosen native witness and produces no native recovery, injectivity in a physical neck, boundary convergence, class identity or arbitrary-sequence coverage. Pointwise membership in the original path image does not assert a continuous original-time selector. If used later on a fixed compact time segment, all pointwise readbacks remain in that very segment.

I inspected the original node and the two pinned chart definitions, then checked the complete argument independently. No Lean/build/Lake/cache/Git mutation, network, model consultation, subagent or canonical edit was used. Only this referee's report directory was written. Actual checked Lean declarations, original-contract guards and compiler/audit acceptance remain required before the Open action can be promoted. Earlier reports remain unchanged.
