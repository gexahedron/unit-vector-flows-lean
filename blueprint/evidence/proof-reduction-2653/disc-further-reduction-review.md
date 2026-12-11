# Additional disc-obligation audit

Review date: 10 December 2026. Source baseline: `717b24503cb7d36351ad7780c12c8680666de581`.

## Fifteenth reduction: nonstationarity is an existing energy consequence

Accept retirement of `collar-coverage--disc-nonstationarity` as a separate active obligation. The previously reviewed exact class-to-energy implication gives the original native recovery energy (2π) below the same common class threshold. Positive energy then gives nonstationarity of that exact native strip by the existing theorem
`JainFirst.Unconditional.ContinuationCentralEquationPassage.native_tail_nonstationary_of_energy_pos`.

Its source is
`JainFirst/Unconditional/ContinuationCentralEquationPassage/ChargedEndpointExtraction.lean`.
The actual theorem accepts only a native strip `w : Strip P i o` and `0 < w.energy`, in the general manifold/strip setting. It does not require the strip to be an escaping level, a confined strip, a bubble extraction, or a normalized representative. The module name imposes no extra theorem premise.

The proof assumes stationarity, uses the original strip's translation-invariance readback to identify its compactified map with the original `chordStationaryStrip P i`, and applies `chordStationaryStrip_energy` to obtain energy zero. This contradicts positive energy.

The current complete source SHA-256 is
`540ec5254ea8cc48c7ca073daf1056575280f13bf782618d6105e556a0aca3c9`.
It matches the accepted source hash in
`blueprint/evidence/native-ordered-continuation-levels.json`,
verified source commit `2ca7c5661db3fe6c347e858fb284c7d52486f1d5`.
That proved evidence record names this theorem among its enforced standard-three recursive axiom guards and records strict compilation plus all six artifact parts.

The same threshold works. The argument adds no smallness condition and makes no claim about the derivative at a preglue. Consumers must continue to use the original actual recovery and its original translation quotient.

## One further reduction: parameter convergence follows from existing quantitative coverage

Recommended retirement:
`collar-coverage--disc-collar-parameter-limit`.

Its conclusion is a direct consequence of the same original injective collar and the quantitative coverage already specified by its original contract and explicit upstream actions. Retain all of:

- `collar-coverage--disc-coverage`;
- `collar-coverage--disc-native-convergence`;
- `collar-coverage--disc-slice-closeness`;
- `collar-coverage--disc-value-uniqueness`;
- the normalization, coordinate, inverse, native-continuity, injectivity, and local-fullness producers.

### Exact implication on the original sequence

Let t_m be the given parameters in the same fixed disc collar, and suppose their native configurations FullConverge to the designated face.

The proved native-convergence reading, followed by the retained Open slice-closeness action, supplies the normalized scales ε_m tending to zero. This is explicit in the original slice-closeness statement: the original strips, after the allowed translation, are the literal tube maps of states y_m in the same coordinate region and normalization subspaces, at those same scales, with zero residual and values tending to zero.

The retained value-uniqueness action then identifies y_m with the same correction x_(ε_m) for every sufficiently late m. Thus the original native quotient class at t_m equals the original collar class at ε_m. Both parameters eventually lie below the same collar restriction: ε_m tends to zero and the given t_m already belongs to that collar. Its retained injectivity identifies the parameters.

Consequently t_m = ε_m eventually, and preservation of convergence under eventual equality gives t_m tending to zero. If the collar uses its recorded reparametrization, use the equivalence with scale convergence already required in the original parameter-limit assumptions.

There is no new extraction, no additional subsequence, no new normalization, no compactness at the far endpoint, and no new small-scale coverage theorem in this implication. Those mathematical producers remain exactly where they were. The eventual parameter equality is the elementary consequence of their exact outputs.

### Existing abstract formal theorem

The same general mechanism is already formalized in
`JainFirst/Pairwise/NativeBrokenCollarParameterLimit.lean`:
`JainFirst.Analysis.NativeCoherentBrokenCollar.tendsto_parameter_zero_of_cofinal_neck`.

Its target type X is arbitrary. It accepts an injective map g on a positive open interval and the hypothesis that the same points are eventually represented beyond every reciprocal-scale bound; it concludes that the original parameters tend to zero. Despite its location in the broken-collar source, the statement has no strip, neck-gluing, geometry, regularity, or Fredholm assumption. Its proof is the same injectivity argument followed by the real metric limit criterion.

For a disc collar, its already required arbitrarily small-scale coverage supplies this hypothesis: below any positive bound b the represented point is in the same collar; to meet a real reciprocal bound R use, for example, b = 1/(|R| + 1). Restricting the collar to the required positive interval preserves the original family and witnesses. Equivalently, use the eventually equal scales directly; this avoids introducing any reciprocal parametrization into the manuscript.

Current source SHA-256
`19ee5846bc3547741d0a29f036364e299fd2ebe4024fe0585a38c9b50a170028`
matches `blueprint/evidence/native-breaking-face-parameter-limit.json`,
verified source commit `1219599e5a2abf3b1339738130dc332d3d501bd3`.
That proved record includes this exact theorem's strict compilation, six artifact hashes, and enforced standard-three recursive axiom guard.

### Exact graph migration

Archive the original `collar-coverage--disc-collar-parameter-limit` record.

Its sole direct consumer is `collar-coverage--parameter-full-convergence`.
Replace that consumer's need on the retired action by
`collar-coverage--disc-coverage`.
The consumer already needs `collar-coverage--disc-collar`.

Do not broaden the coverage action or remove the quantitative scale control from its explicit upstream slice-closeness and uniqueness contracts. The original parameter-limit record already describes coverage as quantitative at every positive scale bound. The retirement simply uses this existing requirement and the already required collar injectivity.

This produces one further reduction of Open obligations with no new action or geometric prerequisite. It is an independent mathematical/source review, not a fresh compiler run and not a claim that the Open coverage or slice-construction producers have been proved.

## Further candidate retained: full-building convergence

Do not retire `collar-coverage--disc-collar-full-convergence` on the inspected baseline merely by citing a generic full-convergence constructor.

A repository-wide source search found no file, namespace or declaration named `NativeDiscFullConvergence` at this baseline. The available constructor is
`DiscGaugeClauses.parametrizedConverges_discBuilding` in
`JainFirst/Unconditional/DiscGaugeClauses/ConsumerFit.lean`.
It takes the map, smooth, equation, energy and class clauses as explicit hypotheses and assembles them with the proved gauge clauses.

The existing `DiscVertexMapClauses.discBuilding_discVertexClauses` is valuable, but its source input is a `PhysicalFirstBubbleWitness`, with its selected subsequence, centre, scale, embedded chart convergence and retained component. Its output uses the corresponding boundary-window gauges. The collar action concerns every original parameter sequence approaching zero, using the original insertion coordinates and marked disc representative. Passing its supplied physical jet convergence to the required Möbius/all-chart gauge readings, on that unchanged sequence and representative, is an actual remaining adapter obligation. The original action explicitly records it.

C0 convergence of `NativeDiscFacePreglueConvergence` does not supply these derivative or corrected-map clauses. The reverse reading `DiscNativeConvergence.stripDiscConverges_of_fullConverges` assumes FullConverges and cannot prove this direction.

The existing energy and class consequences reduce the assembly burden, but they do not justify removing this coordinate-convergence work. Keep the physical-jet, full-building-convergence, extraction, injectivity, local-fullness and coverage actions explicit.

## Review boundary

This follow-up inspected only the positive-energy implication and two likely further redundancies: parameter convergence and full-building convergence. It did not change Lean sources or the active blueprint. Exact source-hash checks are recorded alongside this report. Historical compiler evidence was reused transparently; no new Lean run is asserted.
