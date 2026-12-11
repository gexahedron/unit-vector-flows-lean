# PR230: independent disc-contract compatibility review

Reviewer: `/root/disc_consequence_referee`. Date: 2026-12-10. Scope: the exact mathematical node records at the following three commits, plus the same-frame continuity and generic parameter-limit source declarations. No canonical edits, build, model consultation or agents were used. Only this referee's report directory was written.

- Shared base: `7dc2df90075fd297673899d85bc28714c3cb6067`.
- Reviewed eight-cut branch: `b468b95cadd7f66f22d20f1cc304b3c388cae518`.
- Main after peer PR230: `12c328d9fde7d002071c04dbacc8672493899ad8`.

**Verdict: COMPATIBLE.** Preserve PR230's quantitative same-collar-scale coverage and its corrected class-addition threshold. Preserve our branch's direct same-C native continuity readback. Neither requires another C, W, frame, native collar, node assignment, full endpoint path or reparametrization.

An exact proposed combined local-fullness record is saved as `peer230-combined-local-fullness.json`. The identity checks and canonical fingerprints of the five nonoverlapping peer records are in `peer230-review-bindings.json`.

## 1. Quantitative coverage has not been supplied by continuity alone

At the shared base, the discarded `collar-coverage--disc-collar-parameter-limit` already explicitly required:

> Disc coverage is quantitative: for every positive scale bound, a sequence FullConverging to this face is eventually represented by the same coherent correction family below that bound, after the allowed strip translation.

PR230 retains this requirement in `collar-coverage--disc-coverage` itself. Its revised statement quantifies over each required pair, actual designated face, every positive bound on the retained gluing scale, and every original native strip sequence FullConverging to that face. The representations must be in the **same chosen disc collar below that bound**.

The original slice-closeness contract already supplies states y_m at the retained normalized scales epsilon_m tending to zero, in the same W coordinate region and normalization kernel. Value uniqueness identifies them with the same C's correction states. Hence these existing producer obligations give the required quantitative representations after the allowed physical translation. PR230 keeps those producers Open; it does not claim that generic continuity constructs them.

The eight-cut branch changes neither slice-closeness nor value uniqueness. Its native packaging, continuity and smoothing deductions operate on the exact same C/W maps and retain the original attaching nodes and scales. They therefore do not weaken the quantitative coverage contract.

Do not replace the peer statement by unquantified set-theoretic neighborhood coverage. Do not select another collar, rescale its parameter independently, or identify faces by their building images.

## 2. Why the removed parameter-limit record remains a valid consequence

Fix a face and its actual chosen injective quotient collar gamma. Suppose gamma(t_m) FullConverges to that face. Quantitative coverage supplies, for every a > 0, eventual representatives gamma(s_m) with 0 < s_m < a in that **same collar**, equal to gamma(t_m) in the original native quotient. Injectivity gives s_m = t_m, so t_m tends to zero.

The source `JainFirst/Pairwise/NativeBrokenCollarParameterLimit.lean:20`, `tendsto_parameter_zero_of_cofinal_neck`, formalizes precisely this inference in reciprocal-neck coordinates. For the actual positive scale interval `(0, epsilon0)`, take N = 1/epsilon0. Cofinal reciprocal-neck coverage is the same arbitrary-small-scale clause. The theorem uses only injectivity and cofinal coverage; it assumes no extension to an excluded far endpoint.

If the collar uses its recorded reparametrization instead of the original epsilon, retain the peer's explicit equivalence: that parameter tends to zero exactly when the original scale does. This is not a new freedom to choose a convenient parameter.

This implication first uses the genuine FullConverges input and the Open quantitative producers; it does not infer FullConverges from C0 jets or from local fullness. It remains valid for the literal original full endpoint paths and the designated labelled face. The eight-cut direct native-map continuity argument neither supplies nor consumes this reverse implication.

## 3. Combine local fullness using the peer threshold and our continuity readback

The peer statement replaces the obsolete separate nonstationarity/index threshold names by the already retained **correction, injectivity and class-addition thresholds**. This is mathematically exact: for the same native recovery and class identity, the existing ordinary/base/local-S class-to-index and energy identities yield recovered index two, energy 2pi and nonstationarity at that very class-addition threshold. There is no additional later restriction for those consequences. Fixed original weight, base charts and local relative law remain unchanged. Finite carriers permit taking one common minimum of the stated thresholds without replacing C.

Retain that peer statement verbatim. Retain the peer assumptions verbatim: local fullness concerns positive scales in the same native quotient charts, not arbitrary disc-convergent sequence coverage or the missing endpoint.

Our branch removes the separate native-continuity node because the exact accepted `DiscScaleFrameFamily.map_continuous` applies to the same continuously transported C states in their actual regions. The ordinary and local-S frame constructors are the original ones. Its hypothesis is regionality, not membership in an auxiliary fixed source ball. The result is continuity of the literal compactified square maps, including full endpoints. This is exactly the continuity needed when applying the native quotient local-fullness engine.

Thus the combined record should have:

- the peer statement and assumptions;
- our four direct prerequisites: disc injectivity and the proper-stage, base-stage and local-S native quotient coverage actions;
- the union of the peer files and our two scale-frame source citations;
- evidence retaining the peer same-class-threshold consequence and explicitly recording the already accepted same-C continuity deduction;
- the unchanged Open status and remaining selected-family real-coordinate/local-fullness application.

The proposed JSON changes only `needs`, `files` and `evidence` relative to the peer record. It also removes the stale claim that continuity/index two are independently missing: the actual C/injectivity/native real-coordinate application still remains unfinished, while the pointwise deductions are explicit. This is not a status promotion.

The peer disc-collar record correctly keeps conversion of the current local-fullness conclusion into an open embedding inside the still Open collar construction. Do not pretend this topological attachment has been newly compiled, and do not restore the retired native-continuity action to perform it.

## 4. Exactly five disjoint peer records should remain exact

There are seven peer-changed surviving records relative to the shared base, plus the removed parameter-limit record. Two overlap our branch: local fullness and parameter regularity. The other five are unchanged by b468 relative to that shared base and should remain exactly as at `12c328d9` in this integration:

1. `collar-coverage--disc-collar`: retain the chosen-map collar construction, remaining local-fullness-to-open-embedding attachment, and explicit separation of forward convergence, quantitative coverage and counted multiplicity.
2. `collar-coverage--disc-coverage`: retain the arbitrary-positive-scale quantitative clause on the same collar/family and the original normalization/value-uniqueness obligations.
3. `collar-coverage--parameter-full-convergence`: retain its peer primitive inputs and exact same-collar forward/reverse scope, its existing generic cofinal-neck readback, and its refusal to restore arbitrary-building exhaustion.
4. `continuation-analysis--parameter-data`: retain the peer correction from misleading K-map-face terminology to the original selected comparison limits at the broken end, with literal identity at zero neck.
5. `ordinary-low-dimensional-compactification`: retain its peer-added explicit disc-coverage dependency. The eight-cut patch supplies no reason to remove it or reconstruct that node from its older base record.

Retain the peer deletion of `collar-coverage--disc-collar-parameter-limit`; it must not be reintroduced by an older frozen-layout or archive alias.

Parameter regularity is the other semantic overlap. Keep the peer requirement that c* preserve the identity face at zero neck and the original selected comparison limits at infinite neck, while retaining our direct countable-subcover consequence and its unchanged still Open joint-native-neighborhood producer. This review does not independently re-referee that chart-cover cut; it flags the exact wording that must not be overwritten by the older b468 assumption.

## 5. Same-witness and source identity checks

Across the shared base and peer commit I compared the complete records for C, smooth recovery, physical equation, finite energy, face sections, uniform frames, value control and scale-continuous frames. They are unchanged. Slice-closeness and value uniqueness are unchanged too. These are precisely the witness/control contracts used by the direct continuity and quantitative coverage arguments.

The source bytes for `DiscScaleFrames/LocalChart.lean`, `DiscScaleFrames/Main.lean` and `NativeBrokenCollarParameterLimit.lean` are identical at all three commits. The companion binding JSON preserves their exact hashes and the exact fingerprints of the five nonoverlapping peer records. This is compatibility and existing-source reuse, not a new compiler run, source-origin acceptance, graph migration or whole-project proof check.
