# Independent review: retained finite radial probe classification

## Exact source

Reviewed all 127 lines of `JainFirst/Unconditional/ContinuationLevelClass/OriginalProbeRadialClassification.lean`, blob `588a76af278ce54c50681b5bcedf52037649155f`.

Public heads:
- `radial_probe_band_or_gap`;
- `exists_strict_radial_probe_band_or_gap`.

This is a source/mathematical review, not compiler or axiom-audit evidence. The source remains an isolated candidate outside the current 28-root inventory.

## First-crossing classification

The first theorem consumes the exact finite width family and probe, eventual nonvanishing, a trichotomy against each retained width, and the two strict endpoint ratios.

If some width is comparable to the probe, the inner endpoint is excluded by symmetry of comparability and the inner strict ratio. The outer endpoint is excluded directly by its strict ratio. The returned index is therefore genuinely interior.

Otherwise the set of indices Above the probe is nonempty because it contains the last index. Its least element k cannot be zero: the two strict ratios at zero would compose to make width zero strictly below itself, contradicting reflexive comparability under eventual nonvanishing. The predecessor index j = k-1 is valid. Minimality excludes probe-below-width at j; the global no-comparable case excludes comparability there; the existing trichotomy leaves width-below-probe. Thus j.castSucc and j.succ are consecutive indices bounding the probe.

No ordering assumption on the widths is needed for this existence argument: the first crossing itself supplies the adjacent pair. The result does not claim uniqueness, disjointness of all bands, or monotone behavior at every other index. Those stronger facts are unnecessary for its intended ordered-width consumer.

The m=0 case is also sound: its simultaneous strict endpoint assumptions are contradictory, and the same k>0 versus k<m+1 reasoning handles it.

## Exact source APIs

I read the defining `FiniteRadialBands.lean`, blob `b62c8291d71bfbd18dde0df184f99ddb576ea711`. In particular:

- RadialBelow is the literal ratio limit zero;
- RadialComparable is a positive finite ratio limit;
- `radialBelow_trans` takes nonvanishing of its middle and final denominator sequences;
- `radialComparable_refl`, `radialComparable_symm` and `RadialBelow.not_comparable` have precisely the orientations used here.

The self-ratio contradiction supplies hProbe as the middle denominator and hWidth 0 as the final denominator, so these arguments are in the correct order.

I also checked the pinned `Mathlib/Data/Nat/Find.lean`: `Nat.find_spec H` proves the chosen predicate, and `Nat.find_min' H h` proves Nat.find H ≤ the witness index. This matches the explicit first-crossing use. Pinned mathlib revision is `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`.

## Common refinement

The second theorem places the original widths and probe in the single finite family Option(Fin(m+1)); none denotes the probe and some j denotes the existing width j. It invokes the existing common finite radial subsequence theorem once. Every width, the probe and both endpoint ratios are then reindexed by that same strict τ.

No replacement width, geometric band, parent mark, readout, chart or certificate is created. Existing packet/readout certificates can be refined along the returned τ by their existing refinement operations.

The conclusion is only the numeric occupied-or-adjacent-gap alternative. The positive finite ratio still needs a direction subsequence to evaluate a complex probe in an occupied lens, and the analytic consumers and mixed child cases remain separate. No mathematical gap was found in the stated classification.
