# Final audit: retained disc node-and-scale normalization

**Verdict: NOT ESTABLISHED. Net Open change: 0. No replacement actions are proposed.**

The bounded source audit does not close `collar-coverage--disc-slice-normalization`. A genuine two-orbit rank certificate is available for a marked **component-disc** chart. What is missing is its binding to the same original full-preglue `W` normalization, the actual translation/positive-scale action on the supplied full converging sequence, and the unchanged selected marked representative. Treating the component chart's slice as the original pair would reselect data. Assuming the original pair has rank two contradicts the deliberately weaker accepted inverse contract.

This is a source/mathematical audit, not a counterexample to the desired geometric theorem. No builds, canonical edits, source reselection, consultations, or subagents were used. Exact original records are in `original-contracts.json`; verbatim source types and SHA256 bindings are in `raw-source-types.md` and `source-bindings.json`.

## Original contract retained

The inverse producer `face-pregluing--disc-slice-inverse` must construct physical attaching-position/scale normalizations on the retained `W` restricted to the same originally selected local `S = F.data aL`. Their pullback has a closed linear kernel `K_(f,epsilon)`. The actual derivative restricted to that kernel is an isomorphism onto the original measured target, uniformly before sufficiently small scale and the complete original finite local-S face carrier. The same normalizations/kernel are retained in correction and coverage. Epsilon dependence is expressly permitted. Full representative transport, source/frame readback, transversality, and splicing are not supplied.

The normalization action must handle EVERY supplied disc-convergent sequence for that same local S. It must choose translations and positive scales tending to zero, annihilate this retained physical normalization, and preserve convergence to the same stationary component and fixed marked representative. It may not assume a small completed-source state, select a subsequence, change the normalizations or mark, or replace the original full scale/chord/class/fixed-node quantifiers.

The earlier original-contract audit is decisive: `proof-reduction-7cbd/disc-corrections-review.md:37–70` explicitly rejects assuming the two physical functionals independent. In its notation, the inverse gives `DQ = id` and `range Q = ker Lambda`, but `Lambda : E -> R²` need not be onto. Its auxiliary normalization is a device for continuity of an already selected Newton zero with the SAME kernel; it is not a new physical position/scale selector.

## The strongest actual rank certificate found

`JainFirst/Floer/GraphDiscSliceNormalization.lean:35–42` defines a normalization attached to one full operator `A`, with actual fields:

```
slice : X ->L[R] R × R
orbit0 orbit1 : X
A orbit0 = 0
A orbit1 = 0
slice orbit0 = (1, 0)
slice orbit1 = (0, 1)
```

Its theorem `slice_surjective:49` proves surjectivity exactly, and `recovery:57` removes the two source directions without changing `A x`. This is a true rank-two certificate, not a merely Fredholm index calculation.

`JainFirst/NativeInterface/V2/DiscEndpoints.lean:51–100` binds that sort of certificate to a component representative: the source is the compact-disc Sobolev completion, the map at zero is that representative, and the two completed orbit jets are the physical derivatives along the vector fields `1 - w²` and `i(1-w)²`. The slice reads those two vectors as the standard basis. `GraphDiscNativeMarkedSection:50–62` additionally retains the same map, normalization, marked conformal quotient zero chart, and mark at 1.

These facts are useful geometric raw material. They establish the marked component's rank rather than the sought full-preglue rank. `DiscFaceChart:61–91` packages ONE chosen representative and its source normalization. It does not identify that compact-disc source and slice with `W`'s epsilon-dependent completed strip source and retained physical attaching-position/scale normalizations.

The strongest representative comparison, `DiscRightInverse/Coherence.lean:100–114`, states that a `TrineFaceChart` representative is a mark-preserving automorphic reparametrization of `fibreRepresentative b`. Its header explicitly says: **“Nothing is transported along it.”** It does not transport the completed source, physical functional, orbit fields, tube frame, or nonlinear normalization map to the preglue's retained representative. Choosing its chart representative anew would fail this task's witness requirement.

## Why the affine disc reading does not finish the proof

`NativeDiscFacePreglueCutoff.lean:144` defines the actual physical rescaled point, with both boundary signs:

```
upper: (node - epsilon*Re z, 1 - epsilon*Im z)
lower: (node + epsilon*Re z, epsilon*Im z).
```

`discCoordinate_rescaled_core:153–158` proves that this exact point reads the same Cayley disc on the cutoff core. This supplies the correct source affine geometry. It does not state how the retained full W normalization changes when node and scale vary, or identify its derivative with the component chart's `slice orbit_i`. Exactness of the map reading cannot substitute for exactness of this functional readback.

If `N_epsilon(m; a,b)` denotes the SAME original physical normalization after actual source translation `a` and positive relative scale `exp b`, a local normalization proof needs a certificate about this function, not merely about a different component slice. In a rank-two route one must prove a nondegenerate derivative in `(a,b)` at the SAME limiting marked representative, and sufficient joint control/domain/readback to apply a local root argument along the SAME full sequence. Then `a_n -> 0`, `b_n -> 0` would preserve the original limit and `epsilon_n*exp(b_n) -> 0` would preserve the positive vanishing scale.

For the expressly allowed dependent original pair, one instead needs an effective-rank version: identify the actual range of admissible normalization values, prove that all the nearby nonlinear normalization values lie in that range (including any redundant equation), and show the actual affine-action derivative has a right inverse onto it, with sufficient local control. The original inverse algebra by itself supplies none of those nonlinear orbit/readback statements. A bare assertion that the effective rank is at most two is insufficient. Neither variant is introduced as a new hypothesis or counted as a closed action here.

## Why existing general tools do not supply the missing input

* `ContinuationPhaseNormalization/PhaseReturn.lean:28–37` genuinely obtains vanishing shifts on the entire supplied sequence from compact-open convergence. Its precise hypotheses include `HasDerivAt (fun r => phase (physicalTranslate (-r) u)) 1 0` for the SAME original phase and representative. `SequenceRoots:59–66` has the same indispensable derivative hypothesis. This is a scalar physical phase result, not a theorem manufacturing an affine two-parameter derivative for the disc normalization.
* `NativeOrdinaryPhysicalPhaseSlicesAllStages.lean:80–109` has a real surjectivity/independence and exact physical pullback certificate. Its witnesses are the two ORIGINAL broken-strip component phases, not the retained position/scale normalization on the disc W family. Substitution would change the functionals and convergence configuration.
* `Gluing/SliceCoverage.lean:56–61` assumes `D e = 0`, `ell e = id`, and the kernel reconstruction identity before concluding that the adapted inverse has range `ker ell`. `eq_of_ker_of_finrank_two:92–95` still assumes `ell e = id`; a kernel dimension is not a proof of the required affine orbit pairing.
* `GraphDiscSliceNormalization.conjugate:128` can carry the SAME slice and vectors across a supplied bounded source equivalence. No source equivalence/readback identifying them with this original W normalization is supplied. An abstract conjugation theorem cannot construct that identification.
* The 7cbd auxiliary `ell o Lambda` has the SAME linear kernel and a surjective effective target, but does not show that physical affine motion changes its value transversely or that the original nonlinear physical normalization is reachable. Continuity of already selected Newton zeros and normalization of arbitrary nearby physical strips are different conclusions.

There is a simple algebraic check against silently deriving rank two: on `E = R³`, take `D(x,y,z)=(x,y)`, `Lambda(x,y,z)=(z,z)`, and `Q(a,b)=(a,b,0)`. Then `DQ=id`, `range Q=ker Lambda`, and `D` restricted to that kernel is an isomorphism, while `Lambda` has rank one. This only tests the logic of the retained inverse contract; it asserts nothing false about the actual disc geometry. Even adding surjectivity of Lambda would not identify a separately specified physical orbit derivative with a complement of its kernel.

## Disposition

Keep `collar-coverage--disc-slice-normalization` Open. Its dependency on the unchanged inverse producer and its exact original consumers/hypotheses remain. There is no legitimate consumer rewrite or net decrease from this bounded attack. The genuine residual work is a SAME-original-functional physical affine-action transversality and source/representative/readback construction (including effective-rank compatibility if the pair is dependent). It must be proved geometrically; hiding it in the inverse's input contract or importing the component chart's independent pair is not an accepted closure.

The earlier independently accepted physical-jet reductions are unaffected by this negative audit.
