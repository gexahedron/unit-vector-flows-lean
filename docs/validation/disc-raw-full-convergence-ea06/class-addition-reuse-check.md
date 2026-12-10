# Same-C class-addition reuse check

Read-only source and ownership check on 10 December 2026 at current main
`d9f78364c73ef0cad30deb0d00dab165621400d4`.
No proof, action status or claim is changed.

## Exact existing class theorems

In namespace `JainFirst.Unconditional.DiscClassSurgery`:

- `exists_ordinaryLowerSmoothing_class_nhd` and
  `exists_ordinaryUpperSmoothing_class_nhd`, in
  `JainFirst/Unconditional/DiscClassSurgery/Ordinary.lean`, cover every
  ordinary stage, including the empty stage.
- `exists_trineSmoothing_class_nhd`, in
  `JainFirst/Unconditional/DiscClassSurgery/Trine.lean`, covers both sides
  of the same local trine datum.

These give positive scale and sup-distance neighbourhoods, chosen before
the candidate strip. Every native strip with the original full ends that
lies in that neighbourhood of the same published `ordinaryPreglue` or
`trineFibrePreglue` has its full signed labelled polygon class equal to
the stationary class plus the original attached disc class. This is
exactly the class identity used by the two `Paper.lean` consumers,
not merely an equality of Maslov indices, areas or degrees.

The sequence variants
`eventually_ordinaryLowerSmoothing_class`,
`eventually_ordinaryUpperSmoothing_class` and
`eventually_trineSmoothing_class` give the same eventual identity from
whole-square uniform closeness tending to zero. The neighbourhood forms
fit the original common correction/class-addition range directly.

## Missing same-map adapter

Our native recovery constructor already produces an actual `Strip`
whose map is literally `Q.map (C face epsilon ...)`; class surgery takes
a `Strip`, so native configuration positivity is not a circular premise.

What remains is a quantitative bound for this same supplied correction
on the **whole compactified square**, including the insertion neck and
both tails, strong enough to put it inside the existing class
neighbourhood for every sufficiently small original physical scale.
A common smaller threshold must cover the original finite face carrier
with its fixed node assignment.

The existing
`RetainedJointOriginalUniformFrames.ordinaryInverse` and
`.trineInverse` fields include forward fibre-distance estimates.
`ConformalRetainedDiscSection.map_centre` and `.readValue_eq` retain
the original zero-section centre and literal state readout. These are
the correct ingredients, but they do not themselves assert the needed
smallness of the actual correction `C`. A scale-dependent source/value
reader bound must be combined with the same correction's quantitative
estimate before invoking the class neighbourhood theorem.

Physical jets on fixed punctured-root or rescaled-disc compact sets do
not alone give that global neck-and-tail comparison. No existing
checked current-main theorem supplying this final same-C class
consumer was found in the bounded check. The original
`collar-coverage--disc-class-addition` producer therefore remains an
explicit unfinished dependency of raw full convergence.

## Ownership boundary

Exact-action and disc-class searches of open issues/PRs found no
separate explicit class-addition claim; our #254 and the broad
simplification review #161 mention the action. Current coordination
records the original class-surgery lane as completed and released.
PR #83 uses a separately selected preglue representative and is not a
drop-in identity for the original fibre preglue. PR #245 concerns
continuation forest classes. No work was started in either scope.
