# Independent referee: the fixed-H end-breaking physical error

Base `5540b7a7cd6707adc3952da36af914702e7d9579`. Author report: `/private/tmp/homotopy-end-error-b3c/report.md`. I independently inspected the active original record and the raw generic, actual H, coordinate, weight and norm theorem bodies. No builds, compiles, Lake, canonical edits, external models or new subagents.

**Verdict: ESTABLISHED.** The original physical weight-delta L4 error estimate is a direct deduction, giving **−1 Open** and zero new independent analytic or geometric adapter obligations. This does not close frames, the parametric native atlas, inverse, remainder, correction or coverage. No fresh compiled homotopy wrapper is claimed.

The source hashes, exact two-consumer rewrites and independent structural ancestry check are in `source-bindings-and-rewrites.json`. Integration should attach the exact norm source and the actual weight/tail/finite-carrier provenance described below; in particular this is not an application of the fixed-collar or nine-problem paper wrappers to H.

## The original target and exact maps

The original raw statement asks only for the physical residual of H_(tau0,c*) at the literal U_(e,R), in the retained weight-delta L4 norm, with constants before R and uniform over the original finite configuration carrier. It does not ask for a norm in an unconstructed changing target frame, parameter derivatives, or a zero of a joint equation.

`HomotopyEndBreakingPreglue/Main.lean` defines `coordinates` from the exact retained A, original boundary pair and full common chord x. Its `paperHomotopyEndBreakingPreglues` supplies the original `NegativeBreakingPreglueAt` and `PositiveBreakingPreglueAt` certificates for every original proper stage (base included), both directions, every nonnegative fixed tau0 and every original relative parameter. The present application fixes the originally selected c*, component maps and phase representative. It does not choose another coordinate object or translate the central w.

The negative literal map splices the autonomous v(s+R,t) to unchanged w(s,t) at s=-R/2; the positive map splices unchanged w(s,t) to v(s-R,t) at s=R/2. Their complete outer chords are the published ones. `Generic.lean` proves the same full certificates on the actual tails with the cutoff at least 2*tau0+4. It does not translate H or w to manufacture collars at zero/one.

From those certificates the residual is exactly zero outside `|s+R/2|<=1` or `|s-R/2|<=1`, respectively, and the entire buffered splice has exactly A coefficients. The exact support assertion is `off_splice`, not a heuristic claim about the support of the Hamiltonian. `splice_exact` and the literal germ formula are the hypotheses used by the physical residual theorem.

## The same weight supplies rates on the actual H tails

`ContinuationPreglueResidual/EndJets.lean:41ff`, `EndpointRateSupplier`, quantifies arbitrary `K : ContinuationData`, either end, **every real cutoff s0**, actual full native maps, original full chords and exact coefficient/label rays. It returns a positive rate strictly greater than the supplied delta and `ContinuationEndJetsAt` on the same map/chord. It has no regularity or index premise on K or w.

`Paper.lean:152ff`, `selectedMoving_rateSuppliers`, derives these suppliers from the stored outgoing/incoming `EdgeMemberSpectralRateWeight` fields of the **original** `OriginalPacketCylindricalWeight`. Its first component is the starting pair `movingLowerTrack ... chordStart`, the pair shared by both H tails. The cap and packet source in `NativeCylindricalCommonWeightPicker.lean:104ff/128ff` quantify these fields before p/b selections at every allowed original weight; the active end-family-weight-cap and all-strip-selection records retain exactly that weight and packet. Read their fields. Do not invoke a new selector, shrink delta, or assume a rate above an arbitrary spectral gap without its original witness.

For negative breaking, apply this supplier to central w at `out=true`, `s0=-tau0`; use `negativeExactTail` for the coefficients and both labels. Apply it to v.toContinuation at `out=false`, cutoff zero, where ofStripData is exact on every ray. For positive breaking use central `out=false`, `s0=tau0+1`, and autonomous `out=true`, cutoff zero. The full chord equality is the actual matched x.val in each source type.

These are legitimate direct applications. The helpers `negative_matchedEndJets` and `positive_matchedEndJets` instead require fixed collars at zero/one and must **not** be used unchanged for H. No such certificate is needed here.

Let lambda=min(lambda_w,lambda_v). It is positive and greater than delta. `endJetsAt_mono_rate` only lowers the two existing rates, preserving maps, full chord, datum and weight. Constants and tail cutoffs may depend on the fixed configuration at this stage.

## Full-chord chart estimates and physical residual

`CoordinateJets.lean:181ff`, `coordinate_endJets`, works for the already supplied arbitrary `ChordFlowCoordinates C_x` and the actual smooth ambient embedding. It transfers original full-chord end jets to the same chart/flow coordinates at exactly lambda. Its proof subtracts the actual t-dependent chord and its transverse derivative before using the smooth chart readout. A point or intersection-only limit is not substituted. The chord smoothness is precisely the HamiltonianChord smoothness field used in the existing source applications.

Take a positive sum of the two coordinate constants. On the attaching tails the estimates become the exact atTop/atBot first-jet hypotheses of `Compact.lean:171ff/284ff`, `exists_negative_ambient_residual_exp` and `exists_positive_ambient_residual_exp`.

Despite the file name, these raw theorem types have no `CompactSpace M` premise. Their K is arbitrary. They require the given preglue certificate, full-chord coordinates, finite-dimensional spaces, fixed smooth embedding and those first-jet tails. Instantiate K with the literal H_(tau0,c*). No selectedPaperK identity, fixed-state regularity, frames or native parametric section is required.

I checked `Core.lean:66ff`: the actual Hamiltonian time derivative cancels against the chord-flow derivative, and the residual is bounded by the coordinate-field derivative. The theorem uses K=A only at the actual splice point through `splice_exact`; H is unchanged elsewhere. Consequently the original ambient physical residual E_(e,R) has

`|E_(e,R)(s,t)| <= M_e exp(-lambda_e R/2)`

on its width-two splice support, for every sufficiently large R, with M_e fixed before R.

There is an exact existing norm binding stronger than an unspecified comparison: `CobordismFixedBoundaryFullAmbientNorm.lean`, `norm_mfderiv_cobordismFixedBoundary_fullAmbientInclusion`, states pointwise that the differential of the original full ambient inclusion has the maintained original intrinsic tangent-model norm. Its proof uses the product derivative and exact planar/sphere inclusions. Thus the estimate uses the original physical norm. Attach this clean tracked source to provenance; no choice of target norm, uniform changing-frame comparison, or new geometric norm adapter is needed.

## The weight, L4 class and finite uniform constants

`Window.lean` defines exactly the strip window of width two centered at c=±R/2 and proves its measure is two. On it, with R>=0,

`|s| <= R/2+1`.

Multiplying by the **unchanged, unrecentered** exp(delta*|s|) therefore gives the bound

`M_e exp(delta) exp(-((lambda_e-delta)/2) R)`.

The ambient residual is smooth on the open physical strip from the actual smooth preglue/coefficient data, hence measurable. It vanishes off that finite-measure window. The displayed bound constructs its weighted L4 class directly, without a frame. Integrating its fourth power, or using the generic window norm lemma after constructing that class, yields

`||E_(e,R)||_(L4_delta) <= M_e exp(delta) 2^(1/4) exp(-kappa_e R)`,

where `kappa_e=(lambda_e-delta)/2>0`. Boundary edges are null for this original strip measure. There is no parameter-derivative term: this is H_(tau0,c*) at displacement sigma=0.

Take the original finite carrier of actual configurations, including the fixed representatives and both signs. Its finiteness is an original input/previously retained direct deduction, together with the original autonomous index-one quotient finiteness; it is not newly established by this estimate. In particular do not reinstate the retired homotopy-count-finiteness node. For a nonempty carrier choose the minimum of the positive kappa_e, maximum of the finitely many constants, and a common later threshold. The empty case is vacuous with kappa=1, C=0. The finite stage/sign carrier permits the same aggregation for the fixed finite graph, including every proper stage and the base stage.

Increasing the sufficiently-large-neck threshold preserves the literal map: the raw `NegativeBreakingPreglueAt.mono` and `PositiveBreakingPreglueAt.mono` explicitly increase only the threshold without reselecting anything. This covers the eventual generic theorem bounds by one R0; it is not a change to the original H, chart, endpoint, phase representative or physical formula.

## Consumers and cost

The only direct consumers are `end-breaking-uniform-frames` and `end-breaking-nonlinear-remainder`. Expand the retired error node to its complete original five-prerequisite union in each, preserving all other prerequisites and the complete original residual conclusion as a deduction. If matching/unbroken/equation passage are also retired, recursively use their separately audited expansions. The attached JSON records the two exact rewrites before that campaign composition.

Common-weight, end-jets, end-blocks and the end-family cap are already ancestors of the original error node. The reused arbitrary-K residual/coordinate/window theorems are existing compiled generic **source** lemmas from the Proved continuation preglue-error lane; their raw assumptions are discharged above. Their reuse is not an assumption of that lane's narrower nine-problem final wrapper, nor a new frame supplier. Add the actual generic/weight/norm source paths to both affected consumers and campaign bindings.

An independent graph expansion checked every surviving node: no ancestry discrepancy is introduced by this one-node retirement. Its old remaining Open suppliers stay Open. Implementation still needs to package the universal suppliers at the actual tail cutoffs, minimum of rates, actual preglue and coordinate applications, weighted physical L4 class and finite minima/maxima. Every step has the complete mathematical proof above and adds no new analytic or geometric hypothesis. **Independent Open adapter count: zero.**
