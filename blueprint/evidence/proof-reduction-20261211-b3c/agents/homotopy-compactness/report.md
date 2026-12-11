# Homotopy compactness audit — b3c

Base: `5540b7a7cd6707adc3952da36af914702e7d9579`. Read-only mathematical audit, no Lean compilation, canonical edits, publication, source selection or witness changes. Candidates remain **UNDER REVIEW** until independently refereed. Output is in `/private/tmp` because the assigned isolated checkout lies outside this agent's configured writable roots.

## Result

Two mathematical deductions are established below, with no new independent analytic or geometric hypothesis. Proposed retirement: `continuation-homotopies--parameter-level-chord-matching` and `continuation-homotopies--parameter-unbroken-convergence`, giving **net −2 Open** if independently accepted. The missing exported dependent-family wrapper is ordinary proof implementation, explicitly charged below; neither node is asserted newly kernel-checked.

The full strength of the original ordered-extraction exhaustion must be retained: for every tolerance eta>0, all radius-two windows sufficiently far from every retained level and transition window eventually have mass below eta. This is the exact template `LevelsExhaust`, `JainFirst/Unconditional/OrderedLevels/Interfaces.lean:92`. A weaker statement that only excludes concentrations above hbar is insufficient for either cut. No source or witness is reselected, and auxiliary subsequences are used only in contradiction arguments.

The following earlier cuts were read and are not claimed again: `proof-reduction-0afad/mathematical-review.md`; `proof-reduction-980c/{homotopy-weighted-boundary-review,end-breaking-energy-review}.md`; `proof-reduction-7cbd/{unbroken-continuation-review,continuation-compactification-review,continuation-topology-independent-receipt-review}.md`; `proof-reduction-920f/{homotopy-weight-review,additional-search}.md`.

## A. Established deduction: match the same retained levels

Affected node: `continuation-homotopies--parameter-level-chord-matching`.

Retain the SAME ordered extraction, subsequence, parameter sequence, centres and maps. First fill punctures and complete these same maps with the existing `continuation-maps--central-removable-singularities` and `continuation-maps--central-level-chord-ends` inputs. Those accepted contracts explicitly cover autonomous, selected K, canonically recentered comparison-window and finite-neck limit equations, with their original actual slices; no replacement map is selected.

### Exact common datum on every gap

Outside the transition windows the original finite-n maps themselves satisfy an exact autonomous equation and exact fixed labels, not merely convergent coefficients:

* `JainFirst/Pairwise/NativeRelativeContinuationMovingRelative.lean:112`, `translatedData_exact_tails`, gives exact A coefficients on `Iic (-T) ∪ Ici (T+1)`.
* The same file:117, `translatedData_exact_middle`, gives exact A coefficients on `Icc (1-T) T`.
* `JainFirst/Unconditional/ContinuationHomotopySmallEnergy/TranslatedTracks.lean:198` and :208, `translatedTrack_negative_tail` / `translatedTrack_positive_tail`, give the original starting lower support on both exterior rays. The upper support is unchanged.
* `JainFirst/Pairwise/NativeRelativeContinuationMovingTracks.lean:240`, `lowerTrack_middle`, gives `movingLowerTrack ... forward chordFinish` on the entire exact middle interval. The exterior support is `movingLowerTrack ... forward chordStart`.

At finite limiting neck, all escaping levels occur in the exterior A problem and a fixed bounded central interval contains the same H transition region. At infinite neck, retain both prescribed comparison-window levels at centres −T and +T, including stationary maps, and the original ordered nonstationary autonomous levels. Between each adjacent pair, fixed offsets can be chosen beyond all concentration points and transition cores. Their separation tends to infinity, and the intervening interval lies in one of the exact common autonomous regimes above. The intermediate problem is the same A over the other fixed lower test curve, conventionally A′; this is a label change already present in the chosen full proof, not reselection of Hamiltonian data.

### Exhaustion forces uniform proximity to complete chords

For an arbitrary fixed compact shifted window Q, cover Q by finitely many radius-two longitudinal windows. Along centres escaping all retained level/transition centres, full `LevelsExhaust` makes every one of these masses tend to zero. Nonnegativity bounds the Q mass by their finite sum. Reindexing through any auxiliary subsequence uses the elementary `tendsto_zero_of_escaping_subsequence` (`ContinuationChordMatching/Generic.lean:32`).

If slices in one gap were not uniformly close to the finite common full-chord carrier, choose bad slices escaping both neighboring fixed cut regions. Apply the accepted RAW varying-datum endpoint theorem, with Z empty:

```
EscapingEndpointPassageAt P L0 L1 K delta :=
  forall {D : Nat -> ContinuationData form} ...
    (u : forall n, ContinuationStrip (D n) ...), ...
```

This is `ContinuationEndWindowPassage/PaperInterface.lean:73`; `SelectedTargets.lean:79` constructs `cylindrical_endpoint_window_passage` on the exact retained cylindrical target, lower/upper embeddings and compact confinement window. It needs only eventual exactness on each compact shifted window, so the dependent data H_Tn are permitted. Take Z empty; the vanishing masses supply its small-energy premise. Its local all-chart first jets give density passage on each compact window. Fatou and nonnegativity give zero limit density and integrability; the accepted chord-end completion and `Floer/ContinuationZeroEnergy.lean:98`, `map_eq_output_of_energy_eq_zero`, show that this limit is a stationary full chord. That contradicts the bad-slice selection.

This is precisely the zero-density/Fatou calculation in `ContinuationChordMatching/Neck.lean:234–320`, replayed with the already-generic raw endpoint theorem. Its outer fixed-D wrapper is NOT invoked as though its type were dependent; the dependent-family proof bookkeeping is explicit below.

Finiteness is already available on the original endpoints: `ContinuationCentralEquationPassage/CylindricalTailRealization.lean:250`, `retained_cylindrical_tail_finite_chords`, at positive=false/true on the retained first comparison family. Its proper-stage hypothesis remains `edge ∉ s`, including base stage. The support identity is `retained_cylindrical_tail_lower_eq`, :229. These furnish both the starting and intermediate full carriers, including incoming crossing fibres.

### Match adjacent endpoints

Choose epsilon below the separated-neighborhood tolerance of each finite full-chord carrier (`ContinuationChordMatching/Generic.lean:115`). On each gap all slices are eventually epsilon-close to some chord. At the two fixed cut sections, local convergence to the SAME completed levels puts those slices near the levels' respective end chords, after choosing the cut offsets sufficiently far out in those levels. The slice path through the gap is continuous. `Generic.lean:72`, `eq_of_continuous_path_near`, forces the two chord labels to agree. On the two outer gaps use each original source strip's individual native endpoint limit instead of a second extracted-level cut. No uniform endpoint rate is assumed.

Equality is equality of the full continuous chord paths of the common retained datum. Subtype extensionality supplies equality in the full chord type. Only finitely many gaps occur; take a finite maximum of thresholds. This proves matching for all retained levels and both original outer chords, without asserting vanishing total energy on long necks.

### Cost and consumers

New independent Open obligations: **0**. Lean implementation cost: a dependent-family version of the finite-window mass, density/Fatou, and near-chord argument, followed by finite-gap indexing and full-path subtype extensionality. These are explicit applications to the original data of accepted raw endpoint passage, limit completion, zero-energy rigidity and separated-path statements; they ask for no new chart, uniform PDE estimate, collar/cap comparison, class equality or total neck-energy theorem. No fresh compiled wrapper receipt is claimed.

Replace `parameter-level-chord-matching` in `parameter-limit-classes` by its complete old direct suppliers: `parameter-ordered-levels`, `continuation-maps--central-removable-singularities`, `continuation-maps--central-level-chord-ends`. Do the same at `parameter-unbroken-convergence` if retained independently. Preserve all original assumptions and witness fields, including exact recentering and complete endpoints.

## B. Established deduction: whole-square unbroken convergence

Affected node: `continuation-homotopies--parameter-unbroken-convergence`.

Keep the original unshifted one-central-level extraction, no bubbles or additional levels, and finite parameter limit T∞. Parameter convergence is already part of that SAME extraction, so no additional selection is needed. Passing to a tail gives one finite T0 with 0≤Tn≤T0. The exact data and track identities above put every source strip in the same starting autonomous A problem on s≤−T0 and s≥T0+1.

The no-additional-level exhaustion, raw dependent-D endpoint passage and zero-density proof of A show uniformly that every sufficiently exterior slice lies near the finite complete starting-chord carrier. For each original n and each such slice s, use that n-th map's own native endpoint convergence to choose a still farther slice a (or b on the positive side) near the prescribed original endpoint. Every intervening slice stays near the same finite carrier. Its continuity and `eq_of_continuous_path_near` force the label near s to be that prescribed endpoint. Here a,b may depend on n and s; no uniform rate or new end-jet bound is used.

Therefore the entire negative and positive tails converge uniformly to the original prescribed full chords. The completed central limit has those SAME ends by A, and its own tails approach them. Enlarge R for its tail tolerance. On `[-R,R] × [0,1]`, use the original local uniform convergence. On both tails use the triangle inequality through the fixed full chord paths. At the compactified infinite columns, those paths are literally the original endpoint maps. This proves uniform convergence on the whole compactified square along the ORIGINAL retained subsequence. Auxiliary further subsequences appeared only in contradictions proving eventual tail control.

New independent Open obligations: **0**. New Lean proof wrapper cost: finite-parameter boundedness/eventual exact-ray bookkeeping, reuse of A's dependent near-chord proof, and a compact central rectangle/two-tail estimate. This is the same whole-tail mathematical deduction already accepted for fixed K in `proof-reduction-7cbd/unbroken-continuation-review.md`, with its former fixed-D obstruction repaired by the existing raw varying-D endpoint theorem, not by an additional analytic assumption.

Both original consumers are `parameter-convergence-topology` and `end-breaking-preglue-error`. Replace the retired node by ALL five old direct prerequisites, then expand retired matching:

* `continuation-homotopies--parameter-ordered-levels`
* `continuation-maps--central-removable-singularities`
* `continuation-maps--central-level-chord-ends`
* `continuation-analysis--end-jets`
* `continuation-analysis--parameter-sections`

The last two remain explicitly even though the elementary C0 deduction needs no uniform exponential rate: this preserves the original complete prerequisite ancestry and chart attachment. All existing full unbroken-convergence clauses remain conclusions used in those consumers. No status is promoted and no parent producer gains an implicit extra premise.

## C. Additional fixed-family / frozen-parameter route — not counted

Potential target: `parameter-equation-passage`. The accepted family graph construction gets much closer than the fixed interior compactness theorem:

* `ContinuationHomotopySmallEnergy/TranslatedSmoothFamily.lean:106`, `translatedMovingSmoothFamily`, freezes the SAME c* and varies the actual neck, and :115 identifies its datum exactly.
* :48, `affineSmoothFamily`, packages the actual K_b+a c family. `TranslatedParameters.lean:109/:124` identify both long-neck windows exactly at a=`relativeScale T`, with that same a tending to zero. Freezing at a=0 before passage would change the equation and is invalid.
* `GaugeFamily.lean:219` constructs the smooth actual gauged graph family; :176 proves vertical tameness. `RawGraph.lean:95/:113/:150/:161` gives the literal inverse-gauge graph, its equation and fixed labels, and :108 gives exact physical recovery.
* `CompactFamilyStructure.lean:42/:80/:106` turns the family parameter into a constant real coordinate of one fixed ACS, preserving equation and density. `UniformTame.lean:65` supplies one taming area coefficient on every compact family/source/image carrier.
* The correct bootstrap donor is `ContinuationJets/C0SmoothOpen.lean:73`, `open_graph_window_smooth_readback_eventually`: ANY fixed ACS on a tame open target, closed Lagrangian labels, a smooth physical readback, locally uniform values and compact-local first-gradient bounds imply smoothness and all physical chart jets on that very sequence. `HomogeneousUpgrade.lean:53` should NOT be used by manufacturing StripData from a merely tamed graph ACS: StripData also requires symplectic invariance.
* Initial values can use `ContinuationEndWindowPassage/CompactValues.lean:50`, `exists_subseq_on_given_punctured_source_of_eventually_local_lipschitz`, with exactly the supplied finite set Z and original compact carrier.

Finite-neck source shifts can be put in the graph source coordinate s+a_n, while Tn is the constant auxiliary real coordinate. At infinite-neck windows put r=s+(a_n±Tn) in the source graph and keep a=`relativeScale Tn` as the constant family coordinate; both offsets are bounded and the exact affine reading applies on every compact window eventually. Shifts diverging from all windows are already in exact autonomous regimes. The physical readback depends smoothly on that fixed auxiliary coordinate and the graph point. These are physical maps of the original sequence, not independent chart realizations.

Unresolved interface/cost: the original passage premise says E(ball)<hbar whereas the proved small-energy estimate assumes r²+E(ball)<delta. If hbar is literally delta without reserved margin, the former does not immediately give uniform gradients. One can choose hbar=delta/2 at original threshold selection, but exact compatibility with the already retained witness must be checked; it cannot be silently changed during a retirement. The all-parameter graph-to-native reverse-equation/readback adapter and window diagonalization also need full written proof/types. No new analytic theorem appears necessary, but this report does not count an unverified adapter as closure. Keep `parameter-equation-passage` Open pending these bindings.

## D. Rejected class, energy, index and topology shortcuts

1. `NativeCylindricalSelectedBrokenWeightsCore.lean:164`, `eventually_polygonClass_eq_add_of_stripBrokenConverges`, is autonomous index-two and assumes `StripBrokenConverges`, whose premises already include total energy convergence. It cannot supply H class conservation or establish H energy without circularity. Literal concatenation class-addition does not establish that the sequence is homologous to its full bubble/level decomposition. Keep `parameter-limit-classes`.

2. `NativeRelativeContinuationMovingCurvature.lean:47`, `data_curvature`, is an exact gated sum of the two translated curvatures; :82 integrability and :94 cost bounds are available. Uniform convergence on recentered compact transition supports makes curvature-integral convergence plausible. However actual energy is physical symplectic area plus endpoint corrections minus curvature (`Floer/ContinuationEnds.lean:156`, `energy_eq_of_area_limit`). The actual moving-boundary/collar contribution is additional. Existing `CylindricalContinuationEnergy/PhysicalAreaRelative.lean:117` proves an inequality with a uniform allowance, not an equality or convergence of that allowance. Thus class conservation plus a uniform bound does not yet prove no-neck energy identity. Keep `parameter-limit-energy`.

3. `ContinuationEnergyConvergence/Family.lean` applies to corrected fixed-datum recoveries, not arbitrary extracted H sequences. Local C∞ convergence and radius-two mass exhaustion allow energy of order 1 spread across length→∞, so they do not prove zero total neck energy on their own.

4. Prior `proof-reduction-920f/homotopy-weight-review.md` already rejects recovering collared/capped index information from class equality in enlarged coefficient labels. No inclusion/injectivity bridge was found here. The accepted relative same-outer-pair index APIs do not automatically telescope differently ended levels without common determinant/angle/cap coherence. Keep `parameter-chain-index-identity`.

5. `parameter-convergence-topology` asks for a metrizable topology with EXACT full strip-level convergence, uniqueness and agreement with native interior topology. Defining a sequential final topology or taking an arbitrary metrization does not establish those properties. The generic fixed-K compactification donor has different carriers and quotient conventions. In particular only autonomous end components may be quotiented by translation; a whole H strip or comparison component cannot be translated. The cuts A/B remove duplicated deductions, not this construction.

6. The accepted `parameter-fredholm` record constructs same local native section packets and all nine section clauses, and does not complete the native/relative-boundary atlas or overlaps. Compactness at fixed c* does not remove joint smoothness/native zero correspondence for geometric and relative perturbation parameters. Keep `parameter-sections`; do not identify independently selected positive-neck and zero-neck packets.

## Five requested perspectives accounted for

1. Specialize actual continuation theorems: RAW varying-D endpoint passage works; the fixed-D interior chart theorem alone does not give moving-boundary passage.
2. Freeze/cofinalize parameters: finite T gives common exact rays; long-neck windows use the actual compact affine relative parameter a=relativeScale(T), without setting it to zero prematurely. This proves the two cuts and identifies an uncounted equation route.
3. Stronger level/chord/class/energy deductions: all-tolerances exhaustion plus zero-energy rigidity yields matching and unbroken convergence; class/energy/index donors fail for specific stated reasons.
4. Minimal consumed inputs: both downstream unbroken consumers need its conclusion, now derived from the exact complete original supplier union. No new wrapper action or hidden geometric supplier is inserted. Boundary topology's stronger exactness remains required.
5. Same physical sequence/topology: all level maps, centres, full chords and finite c* remain unchanged. The two cuts prove eventual properties of the original subsequence by auxiliary-subsequence contradictions. Frozen graph coordinates have exact physical recovery and cannot be substituted by independent existential charts.

## Proposed count and archival policy

At base 52 Open / 660 nodes, the two candidates give 50 Open / 658 nodes, before peer changes. Archive both complete original records and source references outside the active graph. Replace only the named consumer edges by the explicit suppliers above, reuse frozen positions, and preserve the original full proof, hypotheses and witness identity. This audit makes no canonical mutation and no proof-status/Lean acceptance claim.
