# Contained arcs in the original path image

Status: mathematical proposal under independent review; no formalization or pruning credit.

Fix a Hausdorff space Y such that every point belongs to the open source of an OpenPartialHomeomorph from Y to the real line. Let h:[0,1]->Y be continuous and let S be its full image. Define x R y to mean x=y or that there is a continuous injective alpha:[0,1]->Y from x to y with image contained in S.

## Transitivity without changing the allowed image

Suppose A joins x to b and B joins b to d, both injectively and inside S. If d belongs to the image of A, restrict A to the unique preimage of d, reparameterizing unless d=x, which is the equality case. Otherwise the preimage under B of the image of A is a nonempty closed subset of the compact parameter interval: the image of A is compact and is closed by Hausdorffness. Let v be its greatest element. Then v<1. Set q=B(v) and choose u with A(u)=q.

If u=0, the tail of B already joins x to d injectively. Otherwise concatenate the prefix of A ending at u with the tail of B starting at v. Both pieces are injective, and the latter meets the entire image of A only at q, by the greatest-choice property and injectivity of B. The concatenation is continuous and injective; its image is still contained in S. Equality cases and reversal show R is an equivalence relation.

## Local propagation in the original time variable

For each t choose a local real chart e at h(t). By continuity, choose a convex relative time neighborhood J of t with h(J) contained in the source of e. For any s in J, the whole interval between t and s lies in J. The continuous real path e(h(.)) on that interval takes every value between e(h(t)) and e(h(s)), by the intermediate value theorem. Its real straight segment therefore lies in that same old charted path image, and in the target of e.

If the endpoint values differ, inverse-charting the straight segment produces an injective continuous arc from h(t) to h(s), contained in h([min(t,s),max(t,s)]) and hence in S. If they agree use equality. Thus h(t) R h(s) for all s in a neighborhood of t.

The inverse image along h of any R-class is open, and its complement is open by the same local propagation and equivalence properties. The class of h(0) has nonempty preimage. Connectedness of [0,1] forces that preimage to be the entire interval, so h(0) R h(1). For distinct endpoint values the equality alternative is impossible, giving the required contained injective arc.

For an original h:[a,b]->Y with a<b, precompose with the affine map from [0,1] into [a,b]. Its image lies in the original image, its endpoint values are the original endpoint values, and the resulting arc has the exact required endpoints and containment. No equality with the entire old path image, global manifold classification, global metric, second countability or smoothness is used.

## Formalization plan

The public theorem must retain the whole arbitrary original interval contract, with first-class local-real open charts as a hypothesis or an equivalent explicit open-chart family. Internal transitivity and local propagation lemmas are proof steps for this same action, not new unfinished blueprint adapters. Degenerate prefixes, terminal intersections and coincident endpoint cases must be handled explicitly. The conclusion supplies a chosen arc once; downstream proofs must retain that same selected witness. Source-stage drafts receive no compilation or acceptance credit.

## Pinned interface correction from independent review

In this pinned Mathlib version, a bare PartialHomeomorph does not include openness of its source or target. Use OpenPartialHomeomorph Y real in the explicit local-chart hypothesis, or separately require both openness fields. Singleton partial charts would satisfy the weaker bare interface, so omitting openness would not represent the original locally-real statement. This corrects the formal encoding of the original hypothesis; it does not add a new geometric assumption.

An alternative finite propagation proof uses exists_monotone_Icc_subset_open_cover_Icc from Mathlib.Topology.UnitInterval: pull back the chosen open chart sources along the SAME old path, take its finite ordered subdivision, construct one contained local arc on each consecutive subinterval by IVT, and induct with last-intersection transitivity. Repeated partition times use the equality case. This avoids separate clopen bookkeeping without changing endpoints or allowed path image.
