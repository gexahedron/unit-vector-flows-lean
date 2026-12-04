# Independent referee: ordinary disc indices

## Marked strip–disc gluing index (`ordinary_a`)

**Accept the numerical full-index convention; narrow the active obligation.** The formula `I_full(smoothed strip) = I_full(main strip) + μ(disc)` is numerically consistent with the actual contracts. It must not be interpreted as the index of the marked matching operator or as a quotient dimension. No cited file proves the actual gluing theorem, so the node must remain Open.

The contracts distinguish the following operators:

- `Analysis.StripIndexRealization` (`Analysis.lean:111–116`) requires the nonstationary quotient operator to have index `I_full − 1`. Its source is the codimension-one translation slice.
- `Analysis.StationaryOperatorRegularity` (`Analysis.lean:119–123`) keeps the stationary **full** operator and requires index zero; it removes no translation direction. `not_stripIndexRealization_zero_orbit` explicitly prevents slicing a stationary zero orbit.
- `DiscEndpointChart` (`RoundDiscEndpointChart.lean:67,81–94`) normalizes one boundary mark at `1`, removes the **two** residual disc-automorphism directions, and requires raw index `n+2`, marked-slice index `n`, and evaluation surjectivity on that sliced kernel. Here `n = finrank ℝ brane.modelSpace`. This is the Maslov-two contract; its marked slice is not the fixed-evaluation fibre.

For a nonstationary main strip of full index `I`, adding a boundary attachment mark and taking the translation quotient leaves index `I`: `(I−1)+1`. A one-marked disc of Maslov `μ` has index `n+μ−2`. Matching their values in the same Lagrangian subtracts `n`, so the nodal quotient has index `I+μ−2`. One real smoothing parameter gives `I+μ−1`, the smoothed strip quotient index; restoring the full strip index gives `I+μ`. There is therefore **no extra `−1`** in the proposed full-index formula. This is a dimension-convention check, not a proof of Fredholm gluing or an existence claim.

For the actual retained disc faces, a stronger scope restriction is available. `Boundary.RepresentsStationaryBubble` and `Boundary.FaceRealization` require stationary main maps and the actual one-marked **Maslov-two** evaluation fibres. The node's only direct consumer is `collar-coverage--disc-collar`. The chosen proof therefore only needs:

> Every genuine smoothing at a required stationary-main Maslov-two disc face has retained full strip Fredholm index two.

In this case the main full index is `0`, the disc marked slice has index `n`, the fixed-value disc fibre has index `n−n=0`, the smoothed quotient has index `1`, and the smoothed full strip has index `2`. Keeping a general arbitrary-Maslov gluing obligation in the active graph would add unnecessary scope. Preserve the general formula as explanatory metadata or historical material if useful.

The exact statement must quantify over a genuine native smoothing with the original complete chord ends, original datum/weight and retained physical operator. It must not assert existence of that smoothing, identify an unrelated correction derivative, or subtract a free translation from the stationary main. Add the actual minimal-disc endpoint charts as an input; `disc-index` plus a generic strip Fredholm theorem alone does not provide the marked slice or its evaluation rank. The same-Q stationary full-index-zero realization must be retained from the selected family; regularity of another datum is insufficient.

## Remaining product-disc clauses (`ordinary_b`)

**Accept all three additions, with explicit same-slice links.** They are separate missing conjuncts of the actual endpoint contract at `RoundDiscEndpointChart.lean:88–94`:

1. `fixed.index = n+2`, where `fixed = fderiv ℝ f 0` is the original raw nonlinear-section derivative.
2. `A.index = n`, where **literally** `A = fixed.comp slice.ker.subtypeL`.
3. `Surjective A`.

The marked evaluation map is evaluated at `1`, but the space `slice.ker` is **not constrained to have fixed evaluation**. Its index is `n`, not zero. The zero-dimensional evaluation fibre appears only after imposing evaluation at the prescribed point. Nor is the slice the unmarked disc quotient: one boundary mark leaves two automorphism directions, so the raw-to-marked drop is `2`, not `3`.

`roundDiscProductDerivative_regular` adds the full indices of the actual factors after bounded coordinate equivalences. `roundDiscProductDerivative_sliced_regular` (`RoundDiscProductSlicedFredholm.lean:53–63`) instead adds the active factor's **sliced** index to the inactive factor's full index; it explicitly requires surjectivity of both those actual factor operators. This confirms the proposed numbers but does not construct the remaining graph-brane factor identifications. Keep all three nodes Open.

The existing remaining full/sliced operator nodes assert only Fredholmness, and the evaluation-rank node asserts only evaluation surjectivity on the sliced kernel. None supplies the three new conclusions. In particular, evaluation surjectivity on the kernel does not imply operator surjectivity. Conversely, **do not add a separate full-operator-surjectivity task**: `Surjective A` immediately implies surjectivity of `fixed` because `A` is its restriction.

Recommended dependency corrections:

- Add `disc-index` to `remaining-full-index` as the raw index/Maslov normalization source.
- Add `remaining-marked-quotients` to `remaining-sliced-operators`, so the slice entering its derivative, index and onto claims is the same normalized source slice already used by the actual quotient chart. Retain the orbit equations `slice orbit₀=(1,0)`, `slice orbit₁=(0,1)` and `fixed orbit₀=fixed orbit₁=0` in the shared witness specification.
- Keep the existing new-node dependencies otherwise. Do not select a second slice, frame, completion, representative or exponent to prove the index/onto clauses.

The additional marked-quotient edge is compatible with the source proof order: `RoundDiscProductMarkedChart` transports an actual normalized active-factor quotient chart with the literal inactive constant factor. It does not depend on these new remaining-product index claims.

## Limits

This referee read the exact contracts and relevant product/slice proofs. No kernel compilation or actual new gluing proof was performed. The arithmetic is justified by the displayed raw/marked/quotient conventions; approval does not mean the same-family smoothing, bounded conjugacies, native quotient chart or endpoint realization has been constructed.
