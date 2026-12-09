# Independent review: explicit unary face type elaboration

Reviewer: /root/paper_audit. Date: 9 December 2026.
Source author of this repair: /root/claims_audit.
Baseline proof: 3c7ae393c26252cd3de8c4592a5e19f8a5b175c3.

Exact reviewed candidate Git blobs:

- Assembly.lean: 9c4940f38bb965fb03f24d8b99f4af7b6aa7e659.
- Consumer.lean: d495ef848029f79bc8963f61df04cdf6223dc2ab.

The baseline source files and both complete candidate blobs were fetched through GitHub after the execution workspace became unavailable. This is independent source/delta review, not a local compiler run or an action-acceptance claim.

## Statement and source identity checks

A programmatic comparison of the fetched strings confirmed that all four Assembly theorem headers and all five Consumer theorem headers are byte-identical to the baseline. Both complete public contract definitions, UnaryLimitUniqueness and UnaryNativeLimitUniqueness, are also byte-identical. The maxHeartbeats options are unchanged. No public head, premise, endpoint carrier or conclusion is added.

## Actual face identity, not a replacement carrier

The review independently fetched the original DiscFaceBuildings.Face.bubblesAt definition at the baseline proof. It is an identity bridge: its body is literally the supplied face f, with domain StationaryBubbles D J mu 1 X x z and codomain StationaryBubbleAt D J mu (X 0) (X 1) (x 0) z.

Each new local toBubble function applies that same identity with explicit D, J, mu, X, x and z. Its declared input is the original unary stationary-bubble carrier and its output is the original StationaryBubbleAt at a, b, input, output. This supplies information to elaboration; it selects no face, representative, class, disc, node or scale.

The explicit change statements expose the same published positiveFaceBuilding or faceBuildingAt target in the existing convergence hypotheses. The mixed-case calls pin the identical original geometry, labels and full endpoints. The disc/disc call pins z=output only after the existing equality input=output is derived from the actual stationary face and substituted.

The reverse mixed branch in Consumer still swaps the two original lifts and uses the pointwise equality hpoint symmetrically. All nine ordered cases therefore retain their original semantics. The outer equality is still equality of the original sum/subtype stable carrier.

## Carrier nonemptiness

The final proof-local letI-to-let adjustment retains the same Nonempty witness: the interior building of the actual first configuration point or first moduli sequence point. The public contract's letI and full statement are unchanged. No existence assumption or fallback carrier is introduced.

## Verdict

No mathematical or original-contract change was found. The repair makes already-determined unary face types explicit at the reported definitional-equality bottleneck. It does not raise resource limits, weaken statements, add premises, alter assignments or replace retained data.

This addendum extends the original-contract review at proof 3c7 only to the two exact candidate blobs identified above. The complete fresh strict contribution and exhaustive actual-origin/recursive-axiom audit must still pass on the eventual published proof checkpoint. Future source changes require their own delta binding.
