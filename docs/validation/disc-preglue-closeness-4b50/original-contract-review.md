# Independent original-contract review: disc preglue closeness

Reviewer: `contract_review`, session `4b5013261beb`, 9 December 2026.

Action: `collar-coverage--disc-slice-preglue-closeness`.
Claim: issue #155.
Reviewed baseline: `cd1598997c9a2424672a254c4079ef8789996640`.

## Review outcome and limits

The existing mathematical reduction in `PaperNative.lean` is faithful to the
original global-closeness obligation. Its analytic premises can be supplied
from the already published strip-level native convergence and actual geometry
of the ordinary and local-trine families. No new convergence, no-neck,
energy-capture, target-confinement, or favorable-completion assumption is
needed in the final paper theorem. No manuscript amendment is indicated by
this review.

The final independent review below accepts this original action at checked
integration `06100d8911f3b65b1de1cb51e262a25080c892d8`, after successful
run `48361647973` and complete fresh/evidence review. The earlier sections
preserve the chronological source reviews, failed diagnostics and explicitly
preliminary findings; their pending conditions are discharged only by that
final evidence. No blueprint file was changed by this reviewer. The separately
hashed `contract-acceptance.json` binds the exact accepted sources, public
types, original definitions, verification report and final review.

## Exact original obligation

The active catalogue requires the supremum distance on the **whole
compactified square** from the translated original strip map to the published
preglue, at the same fixed node and corresponding retained scale, to tend to
zero. The insertion neck, cutoff transition, both infinite tails, complete
asymptotic chords, and all four corners belong to the comparison. Convergence
on the principal component and compact subsets of the rescaled disc is not
itself this conclusion.

The three original prerequisites remain:

1. `collar-coverage--disc-native-convergence`;
2. `face-pregluing`;
3. `height-mixed-decay`.

The statement also applies when the separately owned slice-normalization
construction supplies a normalized reading. This lane does not construct that
normalization or change its witnesses.

The final ordinary statement must cover every member of
`OrdinaryFaceCarrier P stage`, for every stage including the empty stage. The
local-trine statement must cover every member of `TrineFaceCarrier F aL`.
Equivalently, a theorem may quantify the full chord, Boolean side and
original fibre element explicitly: those are exactly the three components
of these dependent-sum abbreviations. These carriers retain the original
Maslov-two fibre element, hence its actual marked representative `fibreDisc`.

## Retained native convergence and the fixed-node translation

`DiscNativeConvergence.StripDiscReading` stores exactly the data required by
the reduction:

- one node function `reading.node`;
- one strictly positive scale function `reading.scale`, tending to zero;
- all chart derivatives of the translated original strip, off the one node,
  converging to the stationary strip of the same complete chord;
- all chart derivatives and compact-uniform values of the original
  side-coordinate rescalings, converging on the closed upper half-plane to
  the same marked disc in its original Cayley coordinate;
- convergence of the original strip energies to the recorded disc energy.

For a fixed real node `s`, the actual comparison sequence is

```lean
fun n => (w n).val.longitudinalShift (reading.node n - s)
```

This places the retained original node at `s` without modifying its scale.
The literal identity `boundaryAffine_add_longitudinal` supplies the exact
rescaled-map equality. There must be no hypothesis that `reading.node` tends
to a finite value, and no smallness requirement on node drift divided by the
scale. The root convergence follows from the same translation and the
longitudinal invariance of the stationary chord map. Longitudinal translation
preserves the original energy and both complete endpoints.

The published carriers have designated readings
`stageCarrierDiscReading` and `trineCarrierDiscReading`. A wrapper that starts
from native `FullConverges` and names a designated carrier reading must
consume that exact definition. Re-running a generic `nativeDiscReading`
choice is not justified by equality of the represented limit.

The original action itself starts from a supplied strip-level reading.
A paper-specific theorem universal in that supplied original
`StripDiscReading`, with the actual ordinary/trine geometry discharged and
the same record's projections in the conclusion, satisfies that contract
directly. Its universal quantifier includes each designated retained
reading and separately supplied normalized readings. It does not choose
another reading. An earlier revision of this review required an additional
named-constructor wrapper; that was a reviewer-added implementation
requirement, not a requirement of the pinned action. The correction and
the exact reviewed replacement are recorded in the supplied-reading
addendum below. The original action statement and assumptions are unchanged.

## Premise-by-premise assessment of PaperNative

`nativeWholeSquareClose_of_originalOneDiscConvergence` proves exactly a limit
of `dist` between continuous maps on the compactified square. The distance is
the supremum metric on the original map space. It is not a weighted source
norm, a distance restricted to compact strip windows, or a distance between
newly selected representatives.

Its fixed-target geometric premises are symplecticity, an actual finite
dimensional isometric smooth ambient immersion, compact smooth Lagrangian
parametrizations of the two original boundary labels, and discreteness of
the actual time-one chord initial points. These are geometric facts of the
retained ordinary and trine problems. In particular, discreteness is to be
derived from the published actual chord finiteness/nondegeneracy results,
including at the empty ordinary stage; it must not survive as a new extra
hypothesis of the final paper theorem. For the standalone trine theorem the
original admissible range `0 < ε < π` is retained: this is explicitly part of
the active `height-mixed-decay` prerequisite, and `OrdinaryStageFamily` stores
it as `local_pos` and `local_lt_pi`. An arbitrary height-family type alone
does not supply those inequalities. The ambient sphere-product inclusion
and trine inclusion supply the original metrics and immersion.

The generic analytic premises have the following derivations:

| PaperNative input | Required original source |
| --- | --- |
| Positive scales and scale limit | The same `StripDiscReading.scale_pos` and `.scale_tendsto`. |
| `hBody` on the closed strip off the fixed node | `.root`, after the literal longitudinal shift above. |
| Mixed-filter value convergence `hVal` | Compact-uniform values in `.disc_conv`, continuity of the fixed marked disc, and local compactness of the closed half-plane. No extra equicontinuity assumption is needed. |
| Locally uniform within-chart jet convergence `hJet` | The compact-uniform all-order clause of `.disc_conv`, converted on the same closed half-plane/chart domain. |
| Smoothness and integrability of the half-plane disc | `actualMarkedDisc_halfPlane_smooth_area`, for the same `AttachedDisc`. |
| Total energy equals the half-plane area in the limit | `.energy`, invariance under the same longitudinal shifts, and the actual area of the retained Maslov-two representative. |

`PaperMarkedArea.nativeWholeSquareClose_of_originalMarkedDiscArea` already
removes the need for callers to construct the half-plane smoothness,
integrability and area-change-of-variables proof. `MarkedDiscArea.lean`
uses the literal unit rotation at the original mark followed by
`standardCayley`. It removes one measure-zero boundary point and uses area
invariance under that exact disc automorphism. It does not insert a cutoff
or replace the disc by a preferred hemisphere.

For the original carriers, the disc energy is `2 * Real.pi`.
`DiscNativeConvergence.faceRepOut_area_eq`, `stage_area` and `trine_area`,
together with the carrier-face readback identities, supply the equality with
the area of the same unnormalized `fibreDisc`. This equality must be used;
energy accounting must not be added as an unrelated new final premise.

## Why the reduction controls the missing neck and tails

The source proof contains a genuine argument beyond componentwise
convergence:

1. `CoreReadback.lean` transfers the original disc-scale chart jets through
   the actual inverse Hamiltonian flow. Symplectic pullback preserves the
   marked disc area. `CoreMass.lean` identifies the resulting integrals with
   the original physical affine footprints.
2. `CoreExhaustion.lean` exhausts the same upper half-plane disc by compact
   half-balls. Together with the original total-energy limit, this makes the
   original strip mass outside a shrinking physical footprint arbitrarily
   small. No independently assumed energy-capture statement is used.
3. `CaptureToTails.lean` places that footprint in one bounded longitudinal
   band. `Exterior.lean` applies the actual inverse-flow width and chord
   confinement results to both exterior rays. It anchors them at the full
   original input/output chord paths, not just at one endpoint value.
4. `RadialFromCapture.lean` derives annular gradient and shell bounds from
   captured mass and the existing small-energy estimate. `Radial.lean`
   applies the boundary neck chart through a first-exit confinement argument;
   chart confinement of the arbitrary sequence is proved internally. The
   source-dependent almost complex structure and the upper-edge reversal are
   retained.
5. `PhysicalOutsideAssembly.lean` joins the original body, annulus and two
   tails. `CoreExteriorAssembly.lean` compares this same sequence to the
   literal published preglue on its core and exterior. `WholeSquareReadback`
   then includes the compactified ends using the original continuous-map
   boundary values, so no tail or corner is discarded.

No additional mathematical obstruction was found in the inspected argument.
The remaining work at this baseline is the original-reading adapter,
ordinary/trine geometry and area applications, strict execution of the
existing support and new roots, and the full evidence and exported-contract
review. Any failed support root is a build gap until actually repaired and
checked; a source proof alone does not close it.

## Manuscript correspondence

The actual manuscript source is
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, SHA256
`f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e`.
The same file bytes were read again at source commit
`187ee9cf00b4e0de39a37e07fda7e50c0c30a8d3`. The line locations below refer
to those pinned bytes. Labels, rather than a new manuscript lemma name,
identify the mathematical context.

| Actual manuscript passage | Correspondence of this formalization |
| --- | --- |
| Lines 716–738, `eq:closed-labelled-area` and `eq:relative-index-area` | The paper fixes monotonicity constant pi and compares indices with the same asymptotic operators. The formal application identifies the area of its literal Maslov-two fibre disc as `2 * Real.pi`; it does not introduce an unrelated energy constant. |
| Lines 740–768, the fixed-boundary paragraph and `eq:fixed-boundary-structures` | The paper fixes the boundary almost complex structures and the marked Maslov-two disc problems, including both strip boundaries. The theorem preserves the actual ordinary/trine datum, boundary side, chord and attached marked disc. It never substitutes a disc for another boundary structure. |
| Lines 780–795, `eq:pair-square` | The paper states that the ends of the one-dimensional strip moduli space are broken strips and Maslov-two discs on either boundary, and that gluing multiplies weights. The reviewed action supplies a global analytic comparison needed on the Maslov-two disc side of that compactification and gluing statement. |
| Lines 814–832, `eq:fixed-index-energy` and its following discussion | The paper uses a common fixed-index energy, bounded-energy compactness and asymptotic estimates. The formal proof uses the native reading's actual total-energy limit, derives the original sequence's no-neck energy capture, and then controls both entire chord tails. It does not infer uniform closeness from compact-subset convergence alone. |
| Lines 2616–2655, “Four constant chords,” `lem:local-clean-circle` | The paper explicitly assumes `0 < ε < π`, proves that the height datum has exactly four constant chords, and proves their nondegeneracy. The trine application uses that same admissible range and the established full chord-start discreteness. These bounds are not an extra restriction introduced to rescue the new argument. |

The manuscript does not state the global preglue-comparison limit as a
separate lemma. It states the compactification/gluing boundary result within
its use of monotone Floer theory. This action is a detailed analytic
foundation for that assertion. The local four-chord lemma supplies actual
geometric end information for the local datum; this action does not claim
to reprove the entire lemma or its two symmetry identities.

More precisely, suppose an original sequence converges to the designated
stationary component with one attached Maslov-two disc, in the retained
native translations and rescalings. For every fixed insertion node, the
theorem proves that the supremum distance on the complete compactified
square between the translated original strip and the published preglue of
that same disc at the corresponding scale tends to zero. The disc core,
insertion neck, body, both infinite tails and compactified boundary values
are all part of this one conclusion. The ordinary application includes
every stage, including the empty stage, and the local application includes
both original trine/equator boundary sides.

That conclusion is one analytic step toward recognizing an arbitrary
convergent strip as a member of the chosen corrected gluing family. The
following obligations remain separate from this theorem:

| Separate action or group | Additional mathematical content not proved by the comparison theorem |
| --- | --- |
| `face-pregluing--disc-slice-inverse` | Construct the actual physical normalizations, their closed kernel in the retained source, and uniformly bounded inverses of the restricted original derivative. |
| `face-pregluing--disc-coherent-corrections` and its recovery actions | Construct one coherent family of zeros of the actual retained equation, then establish smoothness, the physical equation and finite energy of those same corrected maps. |
| `collar-coverage--disc-slice-normalization` | Choose translations and scales satisfying the retained normalization while preserving the original convergence. The comparison theorem accepts the relevant reading; it does not construct this normalization. |
| `collar-coverage--disc-slice-coordinates` and `collar-coverage--disc-slice-closeness` | Recover states in the actual completed source whose literal tube maps are the nearby original strips, and place these states in the retained normalization subspace. Supremum distance by itself is not a weighted source-norm estimate. |
| `collar-coverage--disc-value-uniqueness` and `collar-coverage--disc-coverage` | Identify these small-valued sliced zeros with the same coherent corrections and prove that all sufficiently close original strips belong to the chosen gluing family. |
| `collar-coverage--disc-collar` and its convergence/Sobolev actions | Establish the quotient collar, its injectivity and topology, its native convergence equivalence, and its actual Sobolev realization. |

The broken-strip boundary, multiplication of weights, exclusion of other
boundary configurations, and final finite boundary count also require their
own established arguments. Neither `eq:pair-square` itself nor the
continuation and Hamiltonian-invariance assertions at lines 796–812 are
conclusions of this contribution. No inconsistency between the reviewed
comparison theorem and the cited manuscript passages was found, so no paper
edit is called for by this source review.

## Pinned baseline source identity

The following SHA256 values are computed from the Git objects at the reviewed
baseline, independent of later working-tree edits.

| Source | SHA256 |
| --- | --- |
| `blueprint/atomic/catalogue.json` | `3382646d041d756a533640631526ff0908f8d0d741838ec0760dfc5b5c4a37dd` |
| `blueprint/frozen.json` | `cbe9b2f0213916cf2882c568f8c78b613254eee8772c0a9eea98fe1856b720cf` |
| `JainFirst/Unconditional/DiscNativeConvergence/Main.lean` | `724f9a2ab693345d220fc350c22aed9c1084d2014a7d4197d65ebc500f086194` |
| `JainFirst/Unconditional/DiscNativeConvergence/Carriers.lean` | `82bc09f9b7a813a62a7cac63b83710b57afb633bdf3b6701a0b1a8afd12be297` |
| `JainFirst/Unconditional/DiscNativeConvergence/Families.lean` | `57b65555bd8d25199e0f22927f1f47f87d5fd95ec62a0f8a0e4b5a24cdfbb279` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperNative.lean` | `fa311a5c8ce829862c1c8e4457a5619b80dd5379caf4609c622466f511b69317` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperMarkedArea.lean` | `c5c3c55b04bce94e67d8c75b2586c542d7eefbb7959b6d8573a85e1a1d028918` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/MarkedDiscArea.lean` | `b7238d547d135c24b048c31b0af4dba5754697476d34a95a3cf0fcbeaa20e207` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/MovingCenterCore.lean` | `30b3417a85477f3e2a3700ea8780f3d54605bd0cdc8cda03aac2183db4fcb831` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/CoreReadback.lean` | `4405ced915ae3b55ce19ee2aee4297e33d783ec3d5a30155a5294aa5330ba713` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/CoreExhaustion.lean` | `0405e4dce163ce5e79a3ec274603fa177fc77fd20bdde7413be5e17d0d7c7c72` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/RadialFromCapture.lean` | `bb33addaf7517b91035f365b4e56715b55782b2e85b01b6dedf2c7f6e9a8253a` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/Radial.lean` | `f07b5e301580d54378259ed725d60789144290880185a3f517dd349e756c6128` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/Exterior.lean` | `e6b493186b2d6ad86f3a576207ef5de7fed74ad61b8158c25543ee09440f635b` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/CoreExteriorAssembly.lean` | `334dda61bf706b55b53bedea928ec743517f3e6fd6ed4b054797bb00978fe89d` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/WholeSquareReadback.lean` | `197ea78d76edb6f13ba8f23774392762be286c9bb3e2e58834c2d513a19bf0dc` |
| `paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex` | `f9470e810fc88096b03d4a6e4e86abea79eeea6d6ed021d31e6a8ecf64956e2e` |

## Source-review addendum: original-reading adapter

The new `OriginalConvergence.lean` was reviewed independently at SHA256
`9c482c33566efbffff0f92061b6d26f94b10287ce9b41af7ab93f8bd34f0db96` before compiler acceptance. Its full statement
`nativeWholeSquareClose_of_originalReading` is accepted at source-contract
level, with the following checks:

- The supplied `reading` is universal data, and no new node, scale, strip,
  marked disc or convergence witness is selected.
- The shift is exactly `reading.node n - node`. Substituting it into the
  boundary affine rescaling gives the original moving-node map, for both
  boundary sides. The fixed-node root map is obtained by precomposition with
  `z - node`; the stationary chord map is invariant under that real shift.
- `locallyUniformOn_of_compact_relativeClosed` uses a compact relative
  closed ball inside the same relatively open chart domain. It covers the
  boundary inherited from the closed half-plane; it does not discard it.
- `NativeLimitUniqueness.mixedValues_of_compact_closed` converts the given
  compact-uniform values into the exact mixed-filter limits. Its continuity
  input is the actual marked-disc map.
- The chart jet input is the original reading's all-order convergence, after
  an exact equality of rescaled functions; it is not derived from value
  convergence alone.
- The total energy input is the original `.energy` field, transported only
  by `Strip.longitudinalShift_energy`.
- The output is the distance between the literal shifted original strip map
  and `compactifiedMap` of the same attached disc, scale and fixed node, along
  the complete original sequence.

The generic adapter correctly indexes its reading by the area of that same
attached disc. The final ordinary/trine applications must transport the
retained carrier reading's `2π` index by the proved equality for the same
`fibreDisc`. This equality can be derived directly from `fibreDisc_maslov`
and `stage_area`/`trine_area`, without replacing the representative by a
normalized face representative. The transport must retain the reading's
`.node` and `.scale` definitions; a small explicit readback lemma is suitable
if a dependent cast obscures their definitional identity.

This addendum does not certify Lean success, an axiom inventory, or the final
paper application. Those gates remain pending.

## Source-review addendum: original ordinary and trine applications

Reviewed independently at source commit
`705da108abdff9ead0b4c5dc7c74bc84c90e09f0` on 2026-12-09. The application
contracts and the import reductions described below are accepted at the
source-contract level. This addendum is not a compiler or exported-axiom
certificate; fresh strict checking and inspection of the resulting public
declarations remain separate gates.

### The named area index preserves the original reading

`nativeWholeSquareClose_of_retainedReading` accepts the supplied original
`StripDiscReading` with an arbitrary named energy constant `area` and the
identity `d.disc.area form = area`. Its conclusion contains that same
reading's `.node n` and `.scale_pos n` literally. The proof eliminates the
area equality and applies the previously reviewed original-reading theorem.
It does not construct another reading or invoke choice again. In particular,
the dependent energy index is changed without replacing the sequence,
marked disc, node sequence or scale sequence. The conclusion preserves the
shift `reading.node n - node`, with an arbitrary fixed real `node`.

### Actual geometry and original Maslov-two area

`PaperGeometry.lean` discharges the geometric and area facts that the
generic analytic argument needs:

- `ordinaryFibreDisc_area_two_pi` and `trineFibreDisc_area_two_pi` apply
  `fibreDisc_maslov` to the literal `fibreDisc` of the supplied carrier fibre.
  On each Boolean side, the already established `stage_area` or `trine_area`
  identity gives area equal to pi times that same Maslov index. Substitution
  of index two gives `2 * Real.pi`. No normalized replacement disc appears.
- `ordinaryDisc_chordInitial_discrete` uses the full original
  `chordFiniteness`, transports it through `chordInitialEquiv`, and obtains
  discreteness of the entire original endpoint locus. The equivalence is
  used in its direct direction, from actual Hamiltonian chords to their
  initial points. No selected finite subset is introduced.
- This ordinary argument includes the empty stage. The original
  `chordFiniteness` proof explicitly splits `s = ∅`, using the actual local
  trine product there, handles the disjoint final stage, and handles the
  remaining height stages. The new theorem has no `s ≠ ∅` premise.
- `trineDisc_chordInitial_discrete` uses
  `prescribedHeight_chordInitial_discrete` for the supplied `F.data aL` and
  `F.height aL`. Its hypotheses `0 < εL` and `εL < Real.pi` are the original
  admissible range of `height-mixed-decay`, already identified above. They
  are not new analytic assumptions. The ordinary family stores these bounds
  as `local_pos` and `local_lt_pi`.

The final applications also use the existing actual isometric ambient
inclusions, smooth immersions and compact Lagrangian parametrizations of
the original labels. The trine local instances are exactly the established
`trineArcBrane` instances on each side.

### Exact final theorem contracts

In `PaperApplication.lean`, `stageCarrier_wholeSquare_preglue_close` quantifies over
every original `OrdinaryStageFamily`, every stage `s`, every member `c` of
the complete `OrdinaryFaceCarrier P s`, and every original configuration
sequence converging to `stageDiscFaceBuilding` of `stageCarrierFace c`.
The conclusion uses the original `Stage.toStrip` sequence and literally
`stageCarrierDiscReading G φ P s c u h` in both its translation and scale.
The comparison map is the published `ordinaryPreglue c.2.2` at that same
scale and the supplied fixed node. It includes both sides and `s = ∅`.

The theorem `trineCarrier_wholeSquare_preglue_close` has the
corresponding contract for every member of `TrineFaceCarrier F aL`, with
the original admissible height range. Its conclusion uses the original
`Trine.toStrip`, the literal `trineCarrierDiscReading F aL c u h`, and the
published `trineFibrePreglue c.2.2`. Both proofs pass the exact same
`fibreDisc`, named retained reading, and proved area equality to the
generic retained-reading theorem.

In both cases the distance is on the entire compactified square. There is
no additional energy-capture, chart-confinement, no-neck, tail-confinement,
subsequence, node-drift, or scale-ratio hypothesis. Neither application
introduces a new convergence witness. The fixed-node parameter remains
universal, allowing separately established slice normalizations to use
their chosen fixed node. The nonlinear correction, slice construction,
inverse uniqueness and collar homeomorphism remain separate actions.

### Import reductions preserve the existing mathematical statements

The full source text from `section Normed` through `end PhysicalReadout`
in the new `HalfAnnulus.lean` compares byte-for-byte equal with the same
sections in `JainFirst/Pairwise/TrineHeightCriticalClassShell.lean`.
This includes all hypotheses, all three theorem statements and their
proofs: `halfAnnulus_norm_sub_le_of_uniform_derivative`,
`halfAnnulus_norm_sub_le_of_scaled_derivative`, and
`boundaryAffine_unit_readout_derivative`. The common section SHA256 is
`5ec2fbf0a667f40c103953e26f7c104a8194dce13a48cd2add3fa7a3bb3a2740`.
The new contribution namespace, elementary imports and attribution do not
change these generic proofs. `Shell.lean` changes only its import and the
opened namespace.

`RadialFromCapture.lean` now imports the existing
`JainFirst/Pairwise/NativeSelectedStageFirstDiscNeckCoordinates.lean` and
calls
`Pairwise.NativeSelectedStageFirstDisc.PhysicalCoordinates.exists_strip_smallEnergy_complex_independent_boundaries`.
The entire declaration and proof of this theorem are byte-for-byte equal
to the previously used declaration in
`JainFirst/Pairwise/TrineHeightCriticalClassMeanValue.lean`; the common
declaration/proof SHA256 is
`343cdda87d2bd8eccdfad5003e2b2d3f76887e55adc4206e71f2358ba7913c90`.
Its inherited variable assumptions were also checked and agree. The
estimate uses the same original complex strip density, the same
within-domain derivative, the same radius bound and the same two independent
Lagrangian boundary conditions. It adds no selected-family premise.
The only changes in `RadialFromCapture.lean` are this import and the
qualified theorem name. All three original peer source files remain
unchanged from baseline `cd1598997c9a2424672a254c4079ef8789996640`.

No mathematical mismatch requiring a manuscript change was found in
these applications or import reductions. This assessment concerns the
paper's global comparison obligation; it does not assert completion of
the remaining gluing and collar obligations.

### Pinned application and import source identities

The following are complete file SHA256 values at the reviewed source
commit, including the then-current original-reading adapter. The earlier
adapter hash above records the earlier review snapshot and is preserved
for provenance.

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/OriginalConvergence.lean` | `acea37553521d644900e99777058e731745e5a7572ab2fa3371d1a404f847e88` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperGeometry.lean` | `90b582fb678bf939ce9fd5896b460395656416ea649c22d820f94b60c3d635fe` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean` | `b6d09837993462264363cd0ee46dd067f3013e06bea39cb25152e55cc739b751` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/HalfAnnulus.lean` | `ce6112118885f790b53c5e66d95038e8fc0d6eee4699e7f8c1f5dc5c6bb8469e` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/Shell.lean` | `b4cbe93b97dcf3213722be4d6b56854d0a58eed7f64156478910f0e9fcf0ef22` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/RadialFromCapture.lean` | `3c5d4e0b5e8c52ea64170f817e6e234b576f92019f37ee7392a6820f8ae3e73c` |
| `JainFirst/Pairwise/TrineHeightCriticalClassShell.lean` | `1ed7334f9865fd4ae05bbcc716c086d7740b0738361e9fcc027fb0763aec96b8` |
| `JainFirst/Pairwise/TrineHeightCriticalClassMeanValue.lean` | `ec782197f76b3984b458cb85fdfc3e42648eb4ed1ff4ae6161fb787da07e3b6d` |
| `JainFirst/Pairwise/NativeSelectedStageFirstDiscNeckCoordinates.lean` | `c1a064dc3fc49398631c3b10245a023784c59d7608f441a85fe8c81f116d42bf` |

## Source-review addendum: direct area dependencies

At source commit `187ee9cf00b4e0de39a37e07fda7e50c0c30a8d3`,
`PaperGeometry.lean` uses the direct original area theorems instead of
importing the native-convergence carrier merely to reach the `stage_area`
and `trine_area` wrappers. This dependency reduction was reviewed against
the wrapper bodies in `DiscNativeConvergence/Families.lean`:

- The ordinary lower side calls
  `GraphCoefficients.graphVertexDisc_area_eq_pi_nativeMaslov`, exactly the
  theorem used by the `none` branch of `stage_area`.
- The ordinary upper side calls
  `NativeGraphStage.disc_area_eq_pi_mul_maslov`, exactly the theorem used by
  the `some s` branch of `stage_area`.
- Each trine side calls
  `trineNativeBoundaryDisc_area_eq_pi_mul_maslov`, exactly the theorem used
  by the corresponding branch of `trine_area`.

These are identities for the original smooth disc and its actual native
Maslov index, before imposing holomorphicity. They have no additional
regularity, energy, normalization or nonempty-stage premise. The remaining
substitution of `fibreDisc_maslov` and the arithmetic are unchanged. All four
theorem headers in `PaperGeometry.lean` and both theorem headers in
`PaperApplication.lean` compare exactly with the previously reviewed
headers. `PaperApplication.lean` now imports the retained native-convergence
carrier explicitly; its original-reading applications are unchanged.

This source change therefore preserves the prior mathematical contract.
The fresh strict build and exhaustive exported-declaration/axiom evidence
are still separate from this source-only review.

| Source | SHA256 at this review |
| --- | --- |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperGeometry.lean` | `68c75aebed99466fb7eaebb0eab020e2c26ddb9ea7e274483105639dca0be9f3` |
| `JainFirst/Unconditional/DiscCollarPreglueCloseness/PaperApplication.lean` | `3ef27dba9540cccc7b46ab71b6c3d7951b478306701c2adb8af29a0553447fb1` |
| `JainFirst/Pairwise/GraphVertexNativeEnergy.lean` | `25e156d9fd370deef875b859bfe7102424859aa1996a3edb332f8a346392d761` |
| `JainFirst/Pairwise/GraphStageNativeMaslov.lean` | `49c9ed44ed3628d4ae6d0459e54ac18256446a136fc3043c14498c6bf3d5deb1` |
| `JainFirst/Pairwise/TrineHeightCriticalDiscIndex.lean` | `1abe2ae0e55ab1b32324eafb0ff36bc231d687b28393227e52a0e6df3899714e` |

## Independent verifier and partial-evidence review

This addendum reviews
`tools/lean/verify_disc_preglue_closeness_4b50.py` at SHA256
`e78583fd947d714ee54c50673f042593db21c411287d93a1a6c088c5893753f5`,
the actual saved producer and receipt formats, and the seven-pass report
described below. It does not record a new verifier execution or a new Lean
process. The report's producing agent ran the verifier once; this review
inspected that saved report and its original inputs without duplicating
the full hashing pass.

### Policy and machine-check scope

`AGENTS.md` requires fresh owned-root checks, exhaustive axiom audits and
independent original-contract/evidence review; caches and compiler receipts
are explicitly not mathematical acceptance. `docs/build-cache.md` likewise
distinguishes source-qualified reusable dependencies, fresh strict
implementation/audit roots, and independent artifact acceptance. The
verifier correctly retains this distinction in its exit-code documentation
and JSON `acceptance` field. It does not invoke Lean, modify a blueprint
node or claim mathematical acceptance.

The reviewed machine checks correctly perform the following tasks:

- Pin the contribution manifest, complete 36-origin/51-public-head source
  inventory, original four-node action/prerequisite snapshot, audit source,
  toolchain configuration and common checking/gate source. Unlisted Lean
  files in the implementation directory are rejected.
- Compare the current complete project source closure of each candidate
  with its recorded qualification snapshot, including the candidate's own
  source hash in both plan and receipt. Later source changes invalidate
  the affected candidate even if its old output still exists.
- Require a successful fresh compiler invocation with the pinned compiler,
  `warningAsError=true`, actual gate, one job, private output namespace,
  six nonsymlink root outputs, stable recorded inputs and exact recorded
  source/import/output/log hashes. Direct imports are resolved in the
  recorded search-path order and their existing companion inventory is
  compared exactly.
- Require a successful audit candidate with all 36 origins and 51 complete
  required public-type dumps, and bind all six output companions of every
  selected fresh implementation pass to the actual companions directly
  imported by that audit. Merely having unrelated successful receipts is
  insufficient for its final complete-bundle result.

`check_audit` does not establish mathematical equivalence of the printed
types by comparing nonempty strings. That remains an independent inspection
of the complete public types and six original definition dumps against the
contract reviewed above.

### Generated and private declaration coverage

The pinned `Audit4b50.lean` has SHA256
`97adeb8c0684d8d82c2c803c80ce71e4628e7456e3c70e28eddb0550abb5b940`.
It imports each implementation module both publicly and with `import all`,
uses `env.setExporting false`, traverses the full constant environment, and
groups declarations by `getModuleIdxFor?`. Therefore the intended
enumeration includes compiler-generated helpers and private declarations,
including names outside an implementation's visible namespace. It is not
a list restricted to source-written theorem names.

For every originating declaration the audit calls `collectAxioms`, rejects
anything beyond `propext`, `Classical.choice` and `Quot.sound`, and prints
the declaration's actual origin, kind, privacy and recursive axioms.
The installed Lean implementation of `collectAxioms` itself switches to
the private environment before recursively collecting axioms; private proof
bodies are not omitted by the public/private environment distinction.
Required public heads are additionally checked in the exporting environment
and must have their expected actual owner and theorem kind.

The verifier cross-checks every origin summary against the declaration
rows, checks the recursive-axiom union, locates each source-named private
helper, and checks a lower bound including anonymous instances. Its source
scanner currently identifies three named private helpers and six anonymous
instances. Completeness for other generated declarations comes from the
pinned compiler-executed full-environment traversal, not from this regex
scanner or the numerical lower bound. No successful audit transcript exists
in the seven-pass report, so these are accepted audit-source mechanisms,
not an assertion that the final exhaustive audit has run.

### Concrete transitive-cache acceptance boundary

The reviewed verifier independently binds current project sources and each
fresh invocation's direct imported artifacts. It does **not** independently
reconstruct the entire transitive cached artifact/source provenance chain.
In particular, its `check_run` hashes the original source-graph and inherited
inventory files but does not inspect their records to bind inherited module
outputs to the recorded original source inputs. It does not consume
`inherited_artifacts_sha256`, `dependency_origins`, the supplement
qualification/index fields, or the newer packet/package qualification
fields. Removing those unused fields would not by itself cause a candidate
to be rejected. Package `HEAD` equality is checked, but that is not a check
of dirty package source bytes or the source provenance of cached package
outputs. A run summary is checked when present, but is not required for a
still-running candidate.

These are concrete limits of the current validation code. Consequently a
future `complete-machine-evidence` result from this version would still
leave transitive cache provenance pending independent review; it must not
be described as having re-qualified arbitrary transitive artifacts merely
because a source snapshot and direct-import hashes agree. An explicit
machine-scope/pending-provenance field would make this boundary clearer.
No invalid dependency was found in the seven-pass run by the checks
described below.

The saved first-run driver does verify its inherited six-companion hashes,
supplementary original import records and dependency source snapshots.
The newer `compile_current.py` additionally rebinds prior owned-receipt
imports to its new private namespace, verifies authenticated current-cache
records and an external-package qualification packet, and records these
inputs. These are useful provenance evidence, but they must be pinned and
reviewed with the final selected receipts. The oldest hosted-cache branch
does not itself compare each original source-graph `source_inputs` edge
to the current closure; comparing only each module's own source does not
generally prove that its compiled dependencies are the same.

As a concrete check on the actual first run, all 731 hosted modules were
compared against their original source-graph project-input records. All
2,079 recorded direct project-source edges match the run's current source
snapshot, with zero missing inputs and zero hash mismatches. The other
five inherited project modules are identified as supplement-qualified
preglue modules. This comparison checks the source edges; it is not a
claim to have independently rehashed every transitive artifact or external
package source in this addendum.

### Narrow final-gate recommendation

Before final acceptance, bind the complete provenance chain reachable from
the final audit bundle, while leaving unrelated cache artifacts outside the
review. This can be done by a reviewed driver/provenance certificate or by
an added verifier check. The required content is:

1. Pin and inspect every used checkpoint source graph, original artifact
   inventory, supplement/current-packet index and authentication record,
   external-package qualification and prior owned receipt. A recorded hash
   of an unread index is not by itself a source/output relationship.
2. For hosted inherited modules, match their original source hashes and
   original recorded project-source input edges to the final current source
   closure, and match their six artifacts to the original qualified
   inventory. For record-based inherited modules and prior owned passes,
   rebind every recorded imported companion to the final private namespace
   and require the original source, compiler, configuration and output
   identities. Preserve the external qualification's actual byte bindings;
   package revision names alone are insufficient.
3. Check that the selected owned receipts' project-import bytes agree with
   the exact corresponding bundles imported by the final audit. Their
   output-to-audit equality is already checked by the current verifier;
   equality of the imported dependency bundles is a separate relationship
   when aggregating multiple private runs.
4. Perform one final hash/stability pass over the reachable artifact set,
   with memoization, and require a completed relevant run's inherited-input
   stability result. Keep live partial receipts as progress while this gate
   is pending. No repeated broad hashing is needed during ongoing builds.

This recommendation and the explicit pending-provenance boundary were sent
to the verifier owner and the root agent. The original-contract review,
public-type/definition review, fresh 36+1 root coverage and exhaustive
recursive-axiom transcript remain independently necessary.

### Actual seventh pass: AreaFromCapture

The inspected saved report is
`/home/agent/jain-4b50/disc-machine-evidence-seven.json`, SHA256
`8110b67c66efe47563076bed2a2d868a3d5c8952d556b17f27fbf1704a63f8f6`.
It reports `partial-machine-evidence`, seven of 36 implementation roots,
zero successful audit candidates, no complete audit-bound bundle, and no
run errors or rejected candidates. Every selected receipt has
`audit_bound = false`. The original action remains Open.

The added root is
`JainFirst.Unconditional.DiscCollarPreglueCloseness.AreaFromCapture` in run
`/home/agent/jain-4b50/build/1796830445544168825`. Its original receipt
records exit code zero, `inputs_stable = true`, warning-as-error compilation,
six output companions, 36 direct-import companion entries and a 659-module
project source closure. Its zero-byte compiler log has the recorded empty
file SHA256. The original receipt's canonical hash equals the saved report
entry, and the current source hash equals the original receipt's source
hash. The report's producing verification pass rehashed the recorded
output/import files; this reviewer did not repeat that full pass.

| Identity | SHA256 |
| --- | --- |
| `AreaFromCapture.lean` source | `b4d3b5bccbe5cff92e76d3fea9d7bcf0839b3bd4a3d60684ca2b7e9e2a325450` |
| Original AreaFromCapture receipt, canonical JSON | `67539760acd251181d8abf8a0f16fc946fe7979ac42623f25b28f38cfac61421` |
| Project source-closure map, canonical JSON | `67377fc53aaac75a1f1835ce33bc8885446de42cf24ead0b6828e546c1d7a8f9` |
| Saved first-run `driver.py` | `ba44c0807c4973e72cfda4b87e6f6d598e00e344e0ba998aee593baabc3076ca` |
| Saved first-run `qualification.json` | `51d9ddaf81ad4f6f24590f6f74455b6af581f58cb26ba2a5f8a47d9d72f80b3c` |

The seventh pass is valid recorded compiler progress within the stated
machine scope. It is not final public-contract, axiom, cache-provenance or
blueprint acceptance.

## Independent source review: exact supplied-reading paper action

The active `PaperApplication.lean` was reviewed at SHA256
`941f712fd2687310849848a06172900c0f67b028a6de548ce272e0f0ee62b83e`,
against the unchanged original action in the pinned
`original-action.json`. Its two new theorem statements are accepted at the
source-contract level as the complete original strip-level action.
Compiler, public-type, exhaustive-axiom and artifact/provenance acceptance
remain pending. This addendum supersedes the earlier requirement to check
the additional full-configuration constructor wrappers as part of this
action.

### Why a supplied reading is the exact original premise

The original statement begins with a sequence converging at strip level to
the fixed face, in its retained translations and rescalings. Its assumptions
require the same disc, nodes, scales and original native strips as the
supplied convergence, and explicitly require applicability to separately
normalized choices. The prerequisite
`collar-coverage--disc-native-convergence` supplies the original structure
`StripDiscReading`; constructing that structure from `FullConverges` is the
prerequisite's job.

A theorem universal in an already supplied record of this original type
is therefore sufficient, provided it actually specializes the geometry and
preglue to the original paper families. Its conclusion for every record
immediately includes the already designated `stageCarrierDiscReading` and
`trineCarrierDiscReading`, without selecting a new witness. It also includes
every supplied normalized record of the same original type. In contrast,
a theorem that merely assumes `Nonempty StripDiscReading` and selects a
possibly different record would not establish the assertion for the retained
nodes and scales. Nor would a generic geometric implication with the
ordinary/trine geometry still left as assumptions complete this action.

The earlier review wording requiring literal named-constructor wrappers
was stronger than the original contract. This is a correction to that
reviewer-added interface requirement, not a change to the original action
or a weakening of its global conclusion. The additional wrappers remain
preserved as explicitly uncompiled research rather than receiving build
credit from this decision.

### Actual new theorem statements and proofs

`ordinaryWholeSquareClose_of_suppliedReading` quantifies over every
original `OrdinaryStageFamily P`, every `s : Finset E`, every full stage
chord `x`, either Boolean side `upper`, every
`a : OrdinaryFaceFibre G φ P s x upper`, the original nonstationary native
strip sequence `w`, and a supplied `StripDiscReading` of that same `w`.
The record's limit map is literally
`(fibreDisc a).disc (((fibreDisc a).mark : ℂ) * standardCayley ζ)` and its
energy index is `2 * Real.pi`. No nonempty-stage or additional regularity
premise appears.

The conclusion is the full compactified-map distance between
`((w n).val.longitudinalShift (reading.node n - node)).map` and
`ordinaryPreglue a node (reading.scale_pos n)`, tending to zero. Thus both
the node and the scale are read from the exact supplied record. The proof
passes that same `fibreDisc a`, `w` and `reading` to
`nativeWholeSquareClose_of_retainedReading`; the original isometry,
immersion, boundary embeddings, full chord-start discreteness and actual
disc area are discharged by the same already reviewed geometric theorems.

`trineWholeSquareClose_of_suppliedReading` has the corresponding full
original trine/equator scope, with exactly the original range
`0 < εL < Real.pi`. Its explicit product model with corners is
definitionally the original `triangleModel` from `Floer/Triangle.lean`.
It uses the same original fibre, native sequence, marked half-plane map,
energy index and supplied record in its conclusion with
`trineFibrePreglue`. Its proof likewise discharges all original geometric
facts rather than adding them as user premises.

Explicitly quantifying `x`, `upper` and `a` covers the complete original
carrier: `OrdinaryFaceCarrier` and `TrineFaceCarrier` are precisely the
dependent sums over those three entries. No fibre, chord, side, ordinary
stage or part of the compactified square has been removed. There is no
new energy-capture, confinement, subsequence, node-drift or scale-ratio
assumption.

### Audit update and preserved additional application

The corresponding `Audit4b50.lean` source at SHA256
`5e60739f628166972b6a4f1f0a61bcebefe3c9e962839a4efa10a9b035af9f2d`
was independently compared with its previously reviewed source. The two
required `PaperApplication` heads are updated to the two theorem names
above. The audit imports the original `DiscNativeConvergence.Main` for the
record projections instead of importing the full carrier-constructor
module. Its six original definition dumps are now:

- `DiscNativeConvergence.StripDiscReading.node`;
- `DiscNativeConvergence.StripDiscReading.scale`;
- `NativeDiscFacePreglue.fibreDisc`;
- `NativeDiscFacePreglue.fibrePreglue`;
- `NativeDiscFacePreglue.ordinaryPreglue`;
- `NativeDiscFacePreglue.trineFibrePreglue`.

The actual-origin traversal, 36 implementation origins, 51 required public
heads, complete public-type printing, private/generated declaration
enumeration and recursive-axiom restrictions are otherwise unchanged.
The final verifier must use these newly reviewed names and audit source
hash; the earlier `97adeb8c...` pin documents the earlier version only.

The old full-configuration application source is preserved at
`docs/validation/disc-preglue-closeness-4b50/research/CarrierApplication.lean`.
Its complete bytes are equal to the `PaperApplication.lean` Git object at
`ab7bf037b09ec8058d42edd9ac2ef7713c8884cb`, with SHA256
`3ef27dba9540cccc7b46ab71b6c3d7951b478306701c2adb8af29a0553447fb1`.
The accompanying README, SHA256
`fb3ba139b0d78f8b72134d2993e982d0f0b246fa3f5c0aa0bb00de2d152a2496`,
labels it uncompiled research outside the contribution's implementation
and audit roots. No successful compilation or blueprint acceptance is
claimed for those additional `FullConverges` applications.

The proposed extraction of two aliases from `DiscResidual/Faces.lean` was
paused before any source edit. No `DiscResidual/Carriers.lean` was created;
`Faces.lean`, `DiscNativeConvergence/Families.lean`, its `Carriers.lean` and
its `Main.lean` remain unchanged. Consequently no original carrier name,
definition body, witness constructor or upstream actual-origin ownership
was changed by this choice. No manuscript or blueprint mathematical
contract edit was made.

## Independent source review: scoped hosted validation

Reviewed at commit `e4b027432e4e95819025d6f977e741db3479db73`, without
starting a Lean process or a new workflow. The inspected files are
`.github/workflows/disc-preglue-closeness-check-4b50.yml` (SHA256
`4b8a000bfaa43c9dee9ca003e70950b4a41ef7a88495b7474ca08709a8666a0a`)
and `tools/lean/disc_preglue_closeness_evidence_4b50.py` (SHA256
`27517eb6cff1aa3367afea35343aadf4626e4e73052542401fd6f4f283ea9f12`).
No blocking source-design defect was found. This review does not assert
that reported run `48347458635` has completed or passed.

### Exact source, donor and fresh-root binding

The workflow is restricted to this contribution's same-repository PR
branch. It verifies that the checked `HEAD` is the event's actual two-parent
integration commit and that its second parent is exactly `PR_HEAD_SHA`.
It records the first parent as `CHECKED_BASE_SHA` and verifies that the
event's base is its ancestor. Thus a newer actual integration base is
recorded explicitly rather than confused with an older event snapshot.
Planning uses that actual first parent and the contribution manifest.

The common checker and gate are unchanged from the reviewed baseline:
`ci.py` SHA256
`8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`
and `lean_gate.py` SHA256
`83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e`.
The common checker first runs Lake's normal dependency/content-addressed
build for the planned roots. Only after success does it fresh-check all
36 implementation roots and `Audit4b50`, in dependency order, with warnings
as errors, one job, the original compiler and a private namespace that
excludes all owned cached outputs. Its original strict receipt and
inherited-input stability machinery remain in use.

After an owned-cache miss, the fallback authenticates the successful main
producer `gexahedron/unit-vector-flows-lean`, run `48169698680`, attempt 1,
source `8dff0128950400292d98f16e584be93e058ac31e`, workflow
`.github/workflows/lean-ci.yml`. It checks both repository identities,
push/main origin, successful completed status and exact source commit.
Artifact `16223281123` must be the unexpired `lean-checkpoint-1` of that
run, with exactly 3,599,096,777 ZIP bytes and SHA256
`c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`.
The downloaded bytes are rehashed. Its two regular ZIP members, bounded
sizes, authenticated inner checksum, checkpoint producer marker and
compiler/configuration identity are checked before the unchanged common
restorer validates every archive member and reuses the cache.

On an owned-cache hit the fallback is skipped; a final evidence report
must describe the actual restore route rather than claiming the pinned
donor was downloaded again. Both routes still go through normal current
Lake dependency checking and all fresh owned-root checks. Restored donor
receipts or dependency artifacts are not counted as fresh contribution
passes.

### Evidence package and acceptance boundary

The packager requires the contribution's exact implementation/audit root
set in the actual plan, the verified integration base, and equality of the
plan source commit, checkout commit and hosted event commit. It also checks
the unchanged build/compiler identity. Every exported source, configuration,
workflow and checker file is compared byte-for-byte, via SHA256, with its
Git object in that exact integration commit. The resulting manifest records
the run/attempt, PR head, event base, checked actual base and workflow source
identity for subsequent independent verification against GitHub metadata.

The packet includes owned fresh outputs, complete run logs, JSON controls
and receipts, the reviewed source/control files and the donor receipt when
the fallback was used. It records per-file sizes and hashes, hashes the
archive, checks files again while packaging, rejects symlinks, and bounds
the uncompressed and compressed sizes. Borrowed dependency binaries are
deliberately omitted and that fact is explicit in the manifest.

Packaging is allowed after a failed or interrupted build. It preserves
the actual summary status and whether strict results/inherited inventories
exist; producing an archive is not a success or acceptance gate. The final
review must verify all 37 successful fresh records, stable inherited inputs,
exact source/compiler/import/output/log identities, the audited output
bundle, all complete public types and original definition dumps, and the
exhaustive recursive-axiom transcript. It must also check the recorded
source/PR/run identities against the original hosted artifact and producer.

This standard common-checker/Lake route differs from the earlier bespoke
private-driver qualification reviewed above. Source-dependent cache
validation is performed by the unchanged standard build on the trusted
hosted producer before fresh checking. A new bespoke `qualification.json`
or source-graph schema is not an additional requirement for that route.
The review must retain the successful Lake/build execution and original
strict inventories as producer evidence; it must not claim an independent
local rehash of omitted borrowed binaries. A small dependency-source/trace
manifest can assist offline replay, but is not a substitute for these
existing gates or a reason to grant acceptance early.

The original mathematical contract, source-review qualifications and
Open blueprint status are unchanged. Actual full-type, axiom and artifact
acceptance awaits the hosted diagnostics.

## Independent review: first hosted failure and proof-only repairs

Reviewed the saved diagnostics from run `48347458635`, attempt 1, and the
subsequent source repairs without starting Lean. The saved authenticated
run metadata reports **failure** for PR head
`e4b027432e4e95819025d6f977e741db3479db73`. The integration metadata identifies
`f43bc86b48d3f09b4d55e2480b2b83a93583e482` with parents
`60e808a671e742c07fa49545a5c8bb7c0c133638` and that exact PR head, matching
the packet's checked source and base. The integration metadata has SHA256
`8fcc4e56960db4548525e119556235150723e2feedbd2bb2980948ae8fca4d18`.

The 116,912-byte ZIP matches saved artifact `16308216166`, including SHA256
`f9fc28ceaaf17b6606fb05e621b613ebfd7ea1e42180bee77a522483d34d123a`.
All 52 packet manifest entries independently matched their recorded sizes
and hashes. Diagnostic manifest SHA256 is
`f495762cdc2748096068455c8fec234ff5cdb81abb5681e573ced313fc04ad81`;
incremental-log SHA256 is
`86659e17f8a945d9b5f3d9c1e343ae5cea75712c3a2d57f7e96bdbc9755a519e`.
These checks bind local diagnostic bytes to the supplied authenticated
metadata; they do not represent a second independent API retrieval.

The common incremental Lake build reported genuine elaboration failures
in `PaperGeometry` and `OriginalConvergence`. Although support modules,
including `HalfAnnulus`, the no-neck chain and `PaperNative`, compiled in
that incremental phase, the fresh gate was never entered. The packet has
neither `strict-results.json` nor `strict-inherited.json`, and contains no
successful final audit. Error recovery introduced `sorryAx` into the
failed original-reading declarations; the unchanged `#guard_msgs`
correctly rejected that output. Those diagnostics are failure evidence,
not an accepted proof or an allowed-axiom audit.

The independently reviewed repairs are pinned by these complete hashes:

| Source in `DiscCollarPreglueCloseness` | SHA256 |
| --- | --- |
| `OriginalConvergence.lean` | `a4afb155e96b055b16eacdafe6e5baef6e0eb819566f9e3529e1f82042c4331e` |
| `PaperGeometry.lean` | `9ea7b9a3efc644ba7f267753430e2348d214b217576499503dfa1f942dc1a675` |
| `PaperApplication.lean` | `da6be3e8ef3f13340c70769c55034f1b9dc60b2a77fbb014a266e786f675c70e` |

Every public and private theorem header in these three files compares
exactly with its failed-run source. The repairs preserve all hypotheses,
maps, domains, readings, scales and conclusions:

- `OriginalConvergence` qualifies the existing
  `DiscFaceBuildings.sideTime`; supplies the explicit complement of the
  same singleton to the locally-uniform helper; unfolds the same closed
  `complexStrip` membership before simplifying its imaginary part; and
  closes the remaining jet-limit equality with `rfl`. Both half-plane
  definitions in that equality are literally `{z | 0 ≤ z.im}`, and the
  limit map is the same supplied marked-disc map. Imports and axiom guards
  are unchanged.
- `PaperGeometry` changes the discreteness goal to the existing
  `chordInitialPoints` abbreviation so the already constructed finite
  instance applies. That abbreviation is the original full intersection
  carrier; no finiteness hypothesis or stage restriction is added.
  Explicit sequencing removes the actual unused-tactic warnings in four
  area calculations without changing their identities.
- Both paper files qualify the intended `_root_.JainFirst.Pairwise`
  namespace, removing ambiguity with `Set.Pairwise`.

No mathematical or manuscript mismatch was found in these proof-only
normalizations. This accepts the repairs at the source-contract level
only. Their successful elaboration, complete fresh receipts, final public
types and recursive-axiom evidence remain pending; the blueprint action
must remain Open until those gates and independent evidence review pass.

## Target-only publication preflight — conditional plan, not acceptance

Read-only preflight against main
`b93f2127ba0af9d8d678be5d6c0066e0428a0a08`. No blueprint metadata, generated
page, layout, source status or source acceptance was changed. The target
remains **Open**. This section specifies a possible publication only after
the actual fresh compilation and exhaustive audit have been independently
accepted.

### Current original contract and prerequisites

The target and all three prerequisites in both `blueprint/milestones.json`
and `blueprint/atomic/catalogue.json` are exactly equal as JSON records to
their preserved records in `original-action.json`. Their canonical hashes
use the unchanged builder's `reviewed_action_digest` convention:

| Action | Current status | Original-record SHA256 |
| --- | --- | --- |
| `collar-coverage--disc-slice-preglue-closeness` | `open` | `24b2e11a0c08ea9debfd78b0672c13fa8914b176886b07d258b1ff2c860de23c` |
| `collar-coverage--disc-native-convergence` | `proved` | `22cfc821c2083d5caea50de1d4579910dad11d7cc071091cfb2b99f152f9cfdc` |
| `face-pregluing` | `proved` | `b736352fefa34ae97eb928bdc1321414d39a34934a0388b27c16bab016a18185` |
| `height-mixed-decay` | `proved` | `fac0cbb12868988497b8b5ded0318af3533c4a32144dd39428f5dc01f65e5802` |

The retained-reading premise is the original strip-level premise. The two
universal supplied-reading applications cover it without constructing a
new reading, including a separately supplied normalized reading. They do
not establish the action constructing that normalization. All three
existing inputs are Formalized; therefore, if the full original conclusion
passes the remaining gates, the appropriate target status is `proved`,
without a `conditionalOn` field. No prerequisite or consumer is promoted.

### Required acceptance before any promotion

The reviewer must receive the original complete successful hosted packet
and authenticated run/artifact/integration metadata, check its exact tested
merge and parents, and inspect all 37 fresh strict records with their source,
compiler, import, output and log bindings. The unchanged common Lake build
and stable inherited inventory supply the recorded dependency producer
chain. Omitted borrowed binaries must not be described as locally rehashed.
The source/configuration closure at publication must remain compatible with
that checked execution; a changed main requires an explicit comparison,
and affected proof inputs require new qualified evidence.

The actual final audit must enumerate all 36 implementation origins and
every private/generated declaration, export all 51 required public theorem
heads with their complete raw types, permit only `propext`,
`Classical.choice` and `Quot.sound` recursively, and print the six complete
original definition bodies recorded above. Actual declaration/private
totals must be read from that successful transcript, not inferred from
source regexes or copied from earlier contributions. Both the complete
evidence review and the original-contract review must accept the same
source/type identities separately from the machine verifier's result.

The following are indispensable mathematical source pointers. All are in
`JainFirst/Unconditional/DiscCollarPreglueCloseness/` and namespace
`JainFirst.Unconditional.DiscCollarPreglueCloseness`; their final line
locations must be resolved from the accepted source bytes:

| Source | Required audited declarations and meaning |
| --- | --- |
| `PaperApplication.lean` | `ordinaryWholeSquareClose_of_suppliedReading` and `trineWholeSquareClose_of_suppliedReading`: original full fibres, both sides, original marked disc, full native sequence, the supplied reading's nodes/scales, and the complete compactified-map distance. Ordinary stages include the empty stage; the trine range is exactly `0 < εL < π`. |
| `OriginalConvergence.lean` | `nativeWholeSquareClose_of_originalReading` and `nativeWholeSquareClose_of_retainedReading`: correct shift `reading.node n - node`, closed-boundary convergence, and area reindexing preserving the original reading. |
| `PaperGeometry.lean` | `ordinaryFibreDisc_area_two_pi`, `ordinaryDisc_chordInitial_discrete`, `trineFibreDisc_area_two_pi`, `trineDisc_chordInitial_discrete`: original geometric premises are discharged, rather than added to the paper conclusions. |
| `CoreExhaustion.lean` | `discCoreExhaustion_of_originalJets`: native energy capture is derived from the supplied jets. |
| `RadialFromCapture.lean` | `nativeDiscAnnulusClose_from_originalCapture`: the insertion neck is controlled for that same native sequence. |
| `WholeSquareReadback.lean` | `nativeWholeSquareClose_of_originalPhysical`: the conclusion includes the complete compactified square and both infinite ends. |

The final evidence retains the entire 51-head inventory, not merely this
explanatory subset. The six definition dumps must retain the literal
`StripDiscReading.node` and `.scale` projections and the original
`fibreDisc`, `fibrePreglue`, `ordinaryPreglue`, and `trineFibrePreglue` bodies.
The archived `research/CarrierApplication.lean` remains uncompiled research
and is excluded from accepted implementation files and declaration counts.

### Exact metadata patch shape

Use the established node schema of accepted actions such as
`discSliceCoordinates56` and `continuationNearbyCoordinates5f89`; no new
progress list or bundled node is needed. A small publisher, written after
proof acceptance, can reuse the token-span JSON replacement and preservation
checks of the existing publication utilities without adopting another
contribution's acceptance assumptions or theorem inventory.

| File | Only permitted substantive updates |
| --- | --- |
| `blueprint/milestones.json` | Replace only the target node's `status`, `files` and `evidence`. Preserve all other target fields and every peer record, including the complete `meta` value. |
| `blueprint/atomic/catalogue.json` | Make the identical target replacement; preserve every peer record and the entire existing `sourceEvidence` value. |
| `blueprint/evidence/complete-source-audit.json` | Update only the target's `activeContracts` entry, append the newly accepted source fingerprints and one uniquely named contribution record, and recompute `statusCounts`. Preserve all peer reviews and pre-existing source fingerprints. |
| `blueprint/index.html`, `blueprint/dependency_graph.svg` | Regenerate with the unchanged normal builder after the three metadata changes and acceptance records are ready. |

For `files`, retain the two original source references and append the exact
36 implementation files and `Audit4b50.lean` from the accepted contribution
manifest, deduplicated. This is a mechanically determined inventory for
the same single action. `evidence` should name the two actual paper theorem
heads, explain the same-reading complete-square conclusion and derived
neck/tail control, and link the accepted compiler packet and independent
review. It must not credit the archived constructor adapter or claim a
collar, inverse, nonlinear correction, normalization or final conjecture.

The target's source-review record retains exactly the existing schema:
`nodeSha256`, `reviewBasis`, `sourceChecks`. Recompute `nodeSha256` with the
unchanged builder convention, append a unique review-basis key, and record
the accepted declarations with `path`, fully qualified `declaration`,
actual `line`, `materialHypotheses` and `role`. The old explicit-preglue
checks may remain as supporting pointers, but their wording must no longer
assert that the newly proved native-sequence bound is still open. The
37 owned files have no existing fingerprint in the reviewed main's global
`sourceSha256` map, so their hashes can be appended without replacing a
peer's review. Recheck that fact at the actual publication base.

The new contribution record follows the existing evidence convention:
original action/status change, proof head, tested integration and parents,
metadata base, run/attempt/artifact identity, packet and review paths plus
hashes, exact owned source/type inventories, actual audit totals, and zero
added/retired actions or arrows. Keep mathematical acceptance distinct
from compiler verification. Durable evidence and a focused report may be
added in this lane; the catalogue's unrelated source-evidence history need
not be rewritten.

### Frozen rendering and exact allowed differences

`AGENTS.md` requires the normal `python3 blueprint/build.py` invocation,
without `--freeze` or `--relayout`. The inspected unchanged builder has
SHA256 `fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3`.
Preserve the builder, templates, organized-layout code, frozen structure,
frozen layout, lock, visual-area file, archive, bundled history, mathematical
reference bindings and header policy. The main header retains only title,
legend, proof-area navigation and zoom/fit controls; no verification prose
or archive link is added. Rebuild the actual `blueprint/index.html`.

Compare peer JSON value spans byte-for-byte before and after the patch.
After rebuilding, decode the HTML's `const data` payload and require exact
equality after removing the target node and only the generated
`meta.generated` and `meta.source_digest` fields. Existing peer source
hashes, mathematical references and other metadata must still match.
Header differences are confined to the computed legend counts.

For the SVG, require identical node/edge inventories, all edge subtrees,
all non-target node subtrees, and all geometry/area/panel data. On the
target alone, first check the expected old/new status styling, then ignore
only shape `fill`, `stroke`, `stroke-width`, the link tooltip, and the
group's eligibility attribute for the geometry comparison. Precisely,
`data-inputs-formalized` must change from `"true"` to `"false"`; the
builder retains the attribute rather than deleting it. This removes the
Open-ready border when the target becomes proved. Do not ignore that
attribute on any peer or whitelist arbitrary target attributes.

At this pinned base the only direct consumer,
`collar-coverage--disc-slice-closeness`, remains Open because
`collar-coverage--disc-slice-normalization` is Open, so no peer style changes
are expected. The projected counters are 607→608 Formalized, 174→173 Open,
10 Conditional unchanged, and 9→8 Open nodes with all inputs Formalized;
791 nodes and 2340 arrows remain unchanged. These are prospective values,
not evidence of acceptance, and must be recomputed against the latest
actual publication base rather than hardcoded.

## Independent review: remaining compact-subset normalization repair

Run `48352147803`, attempt 1, checked integration
`688b25f4e28272dc2d6adef0a54ae4b06685c415`, with actual base
`b93f2127ba0af9d8d678be5d6c0066e0428a0a08` and proof head
`75848a3834d2d4a05e0692eb02020749a021d1cc`. The inspected raw log records a
clean incremental `PaperGeometry` build and one remaining
`OriginalConvergence` proof error: the supplied subset of the intersection
with the singleton complement did not elaborate as the required subset of
the corresponding set difference. Its unresolved proof again caused the
unchanged axiom guards to reject error-recovery `sorryAx`. The incremental
phase failed; no fresh strict phase or final audit ran.

The subsequent `OriginalConvergence.lean` source has SHA256
`96efd3dc27fc0eedb32a396aa92dba58944db0ab059003c2243a251fdab0d6c6`.
Its sole repair expands this subset obligation pointwise: for `z ∈ K`,
`(hKS hz).1` gives the same closed-strip membership, and `(hKS hz).2`
excludes the same node after `Finset.coe_singleton` normalization. This
preserves the full punctured domain, original convergence and selected
data. Public/private theorem headers, imports and axiom guards are
unchanged. The repair is accepted at source-contract level only;
successful elaboration and all final acceptance gates remain pending.

## Narrow source compatibility of the tested second repair integration

The actual local Git object for tested integration
`688b25f4e28272dc2d6adef0a54ae4b06685c415` was independently read after the
root fetched it. Its tree is `00540246e61318fe3a746296c45bc153a003fcc1` and
its two parents are exactly main `b93f2127ba0af9d8d678be5d6c0066e0428a0a08`
and proof head `75848a3834d2d4a05e0692eb02020749a021d1cc`. All 48 exported
source/control entries in that run's packet match the exact integration's
Git bytes; all 37 owned Lean sources also equal the proof head's bytes.
The packet plan SHA256 is
`d07622b9a297986869182763fbca9d6479aa202dc9a230c580c28e438bbe9bb2`.

Compared with that proof head, the integration's only Lean/configuration/
checker/workflow differences are the main-side additions
`NativeDiscFacePreglueCutoffClass.lean`,
`DiscSpliceCutoffLongNeckOldStripBackwardAmbientVariation.lean`, and the
separate 4210 metadata-publisher workflow/script. No tracked Lean source
at the original baseline, proof head or main refers to either added module
name, so those additions cannot enter this contribution's import closure.
The 4210 workflow is restricted to its own publication branch. All three
Lake/toolchain configurations, the common checker and gate, and `AGENTS.md`
are byte-identical across the tested integration, proof head and main.
Conversely, the integration's proof/control differences from main are
exactly this lane's declared implementation repairs/additions, scoped
workflow, manifest and evidence/verifier scripts; the archived constructor
source remains outside the owned roots.

This establishes that precise source compatibility only. The run failed
before fresh checking, and the later `96efd3dc...` normalization repair is
not part of its tested source. Neither compilation acceptance nor any
claim about an unobserved later integration follows from this comparison.

## Prepared publication helper — source review only

Prepared `tools/lean/disc_preglue_closeness_metadata_4b50.py`, SHA256
`6adf1610e3bef874fafd005835ddaa724fcf2e223edcd5f950d5e37a3564e1ca`.
It has not been run, including its check-only mode. Python `ast.parse` and
`compile` validated syntax without executing the helper, builder or Lean.
The root independently read the complete helper and identified a header
legend whitespace mismatch; that was corrected to reproduce the unchanged
builder's four leading spaces on the first legend span as well as later
spans. Real publication validation remains pending.

The helper consumes an explicitly hashed record with schema
`jain-disc-preglue-closeness-contract-acceptance-4b50/v1`, separate completed
mathematical/evidence reviews, and the exact complete successful hosted
verifier report. It neither creates acceptance nor offers a fixture or
override. The accepted `compatibility_base_commit` must equal the explicit
publication base. The tested integration and its actual Git parents,
proof head, owned sources, full public-type hashes, six original definition
hash pairs, actual audit totals, controls and review hashes must agree.
All current imported project sources are compared with the tested Git
objects; pinned Lake configuration controls the external package versions.
This source check makes no claim to rehash omitted borrowed binaries.

Only generic token-span JSON, file and XML helpers are imported from the
unchanged peer publisher, pinned to SHA256
`ef2f81dc2a6c4e8ab7ef4466458fd73697ac960faedee96152e24f87d13a6a5b`.
No peer constant, action identity or acceptance routine is modified or
reused. The three target fields are edited individually, preserving every
other original target field's raw JSON bytes, every peer node, complete
header metadata, catalogue `sourceEvidence`, peer source reviews and
existing fingerprints. Audit totals and declaration pointers come from the
accepted inventories rather than fabricated completion counts.

The normal builder is the sole renderer. Its permitted target eligibility
change is checked as exactly `"true"` to `"false"`, together with the
expected status colors, width and tooltip. All arrows, peer node styles,
geometry, reference bindings and frozen/history files must remain equal.
The header must equal the preserved template with only its computed legend
updated. Exact source and control stability is checked throughout; the
intentional milestones mutation is checked by explicit original-contract,
field-span and rendered-payload comparisons rather than the source
scanner's unchanged-file stamp. Failures after mutation restore the three
metadata inputs and the builder's output files. No commit, remote action,
Git fetch, Lean invocation or acceptance publication is performed by this
helper.

## Independent review: original ordinary-brane instance exposure

Run `48354811271`, attempt 1, checked integration
`9e24827c3fffe0add804216e941a5cb82273eb1d`, with actual base
`1cc4852ed86988042eb290774ae8145a999b4b0b` and proof head
`be7d3c65035138d09ec9286a28bb23ddc01a4788`. Its inspected incremental log
records a clean `OriginalConvergence` compilation in 8.5 seconds, including
the unchanged guards. The only remaining diagnostic is the ordinary paper
application's instance lookup for
`(graphBranes G φ Floer.V2.Label.vertex).model.Boundaryless`. The build
stopped before the fresh strict phase and exhaustive audit.

The subsequent `PaperApplication.lean` source has SHA256
`2412c80beae83c7928c0b3d89ce054e12c77b8cbc986772f2d5a05a6c8b93912`.
It introduces three local proof instances for that same original vertex
brane. Its definition in `NativeInterface/V2/Application.lean` has exactly
the displayed Pi model and carrier `V → TrineLevel`, so the explicit
`inferInstanceAs` calls expose its existing boundaryless and compact
instances. `Floer.V4.graphBranes_valid.1` provides the existing manifold
instance; the underlying `TrineLevel` compactness is already proved in
`TrineLagrangian.lean`. The boundaryless/manifold construction agrees with
the existing `ContinuationChordEnds/Paper.lean` adapter.

Both public theorem headers and all imports compare exactly with the
failed packet's source. No hypothesis, original brane/model, disc, map,
reading, scale or stage restriction changes; the empty ordinary stage
remains included. This accepts the instance exposure at source-contract
level only. The new paper application, complete fresh receipts and actual
full-type/recursive-axiom audit still require successful checked evidence.

## Narrow compatibility of the tested ordinary-instance failure

After fetching by the root, the actual Git object for integration
`9e24827c3fffe0add804216e941a5cb82273eb1d` was compared with its saved
packet: all 48 exported source/control entries match that object's bytes,
and all 37 owned Lean sources equal proof head
`be7d3c65035138d09ec9286a28bb23ddc01a4788`. Its tree is
`c3df36d58605fa1d48791a8045409fe904603e0e`, with the exact two parents
recorded in the preceding section.

The complete Git comparison of tracked Lean files, the three toolchain/
Lake configurations, `tools/lean`, `ci/lean`, workflows and `AGENTS.md`
between that tested base `1cc4852ed86988042eb290774ae8145a999b4b0b` and
latest main `f8779befa0c7cc301fd3b7066b2db58af613dbd9` has no differences.
The common configuration/checker/gate/AGENTS bytes were also compared
directly and agree. Relative to the earlier main `b93f2127...`, the only
additional Lean path is
`DiscNonlinear/DiscSpliceCutoffLongNeckActualMarkedDiscHalfTarget.lean`
(Git blob `838dcbd8d6b24545b37c55746076ae303bf80364`). Neither the tested
proof head nor current repair head `5cafa72e...` contains any tracked Lean
reference to that module name, so it is outside this lane's imported
source closure. No existing source or build control was replaced by it.

This is an exact source-compatibility finding for the failed run. The later
`2412c80b...` ordinary-instance repair is absent from that tested source;
its successful fresh compilation and the complete audit remain pending.

## Independent review: proof-local declaration style repair

Run `48357784080`, attempt 1, elaborated `PaperApplication` and
`Audit4b50` at integration `a9b5ba67c5075309fcc11db56d219cbcd2d1bae7`,
against base `f8779befa0c7cc301fd3b7066b2db58af613dbd9`. Its only reported
rejections were three style warnings on the proof-local `letI`
declarations. The actual linter recommends `let` because these values are
proofs and the inlining distinction is immaterial by proof irrelevance.
The audit's actual incremental summary reports 36 origins, 111
declarations, 53 private declarations and 51 required public types, with
exactly `Quot.sound`, `Classical.choice` and `propext`. The full type and
six original-definition dumps are available for preliminary inspection.
The warning-as-error build nevertheless failed before the fresh strict
phase; these are not 37 successful fresh receipts.

The subsequent `PaperApplication.lean` source has SHA256
`5a7cf2e6ce2c07c15cd56c2a9902c9ae24bef03ed1846feaec26382f5dd349ba`.
Its complete diff changes exactly those three `letI` keywords to `let`,
with identical proof types and values. Both public theorem headers and
all imports are unchanged. No warning suppression, hypothesis, map,
reading, scale or other mathematical contract change is introduced.
This style repair is accepted at source-contract level only. Preliminary
inspection of the actual audit is separate from the still-pending full
fresh-build and independent evidence acceptance; no accepted record is
issued at this stage.

## Preliminary independent review of the actual elaborated contracts

The authenticated incremental log from run `48357784080` has 19,243,661
bytes and SHA256
`e3fad59d9ea2d8592b08aec041dc06b6cf10907ee5ab54005a309cbfaf68c49e`.
It belongs to the failed warning-gate integration `a9b5ba67...` identified
above. This section reviews its actual complete type/body dumps, not a
successful fresh-check packet. It does not issue acceptance or promote
the action.

I compared all 51 required public declarations' complete outer binder
inventories and conclusion argument heads with the source-contract review,
and expanded the material arguments of the final paper and original-reading
adapters. A bounded display reader was used only to expose these spans;
its abbreviated presentation is not a proof checker or a replacement for
the complete original expression strings. Those raw strings contain no
metavariable or free-variable expression nodes.

The actual `ordinaryWholeSquareClose_of_suppliedReading` type has exactly
19 outer binders. It quantifies over the original ordinary stage family,
an arbitrary finite stage `s`, full chord `x`, either side, original fibre
element `a`, native nonstationary strip sequence `w`, supplied reading and
fixed real node. There is no nonempty-stage condition, added geometric
premise, distance bound, or further convergence premise. Its raw type
SHA256 is
`1df91c14f5377eedd712257c9011fb5d199d8ceaa5b6aec7ff28bf235a9b8e80`.
The trine theorem has exactly 11 outer binders, including the original
admissibility conditions `0 < εL` and `εL < Real.pi`, with the same full
chord/side/fibre/sequence/reading/node quantification. Its raw type SHA256
is `423379d37921e716d8099cf80b5383340fd14fd21cd5adba209dddf2ce197fd7`.

In both actual conclusions, the metric is the continuous-map uniform
metric on the entire domain `ChordInterval × ChordInterval`;
`StripDomain.lean` defines `ChordInterval` as `[0,1]`. Thus the conclusion
includes the boundary of the compactified square. The first map is
literally `(w n).val`, shifted by `reading.node n - node`. The other map is
the original ordinary or trine fibre preglue with the exact last four
arguments `a`, `node`, `reading.scale n`, `reading.scale_pos n`. The filter
is `atTop` on the original natural-number sequence, and the distance tends
to zero. There is no replacement sequence, subsequence, scale, fixed node,
or merely componentwise metric in the elaborated conclusion.

Each supplied reading in these actual types has energy index `2 * Real.pi`
and the original marked map
`ζ ↦ (fibreDisc a).disc (((fibreDisc a).mark : ℂ) * standardCayley ζ)`.
The generic original-reading adapter instead uses the area of that same
attached disc; the retained-reading adapter exposes only the equality
between this area and the supplied reading's named energy index. The final
paper types confirm that the original geometry and this area identity
were discharged, rather than exported as new hypotheses.

All six original-definition dumps agree with this identification. The
`node` and `scale` bodies are precisely projections 0 and 1 of the supplied
`StripDiscReading`. `fibreDisc` uses the disc and marked point of the same
original `fibreRepresentative a`. `fibrePreglue` applies the original
`compactifiedMap` to that `fibreDisc a`, fixed node and supplied scale; the
ordinary and trine wrappers pass the same original fibre element, node,
scale and positivity proof. The pre-existing quotient representative in
`fibreDisc` is used consistently on both sides; no new choice is made by
either final theorem.

The actual exhaustive inventory contains 111 distinct names from 36
distinct implementation origins: 51 required public theorems, 53 private
declarations, and seven other public/generated entries. The private
entries include 22 proof helpers and 31 syntax/generated definitions.
The seven other entries are the generated preglue congruence theorem and
six original trine-brane typeclass instances. All are included in the
recursive axiom rows, whose union is exactly `Quot.sound`,
`Classical.choice` and `propext`. Per-origin counts agree with the summary;
no duplicate or unaccounted declaration was found.

These actual contracts support the previously recorded manuscript
correspondence: global uniform comparison supplies a detailed analytic
part of its Maslov-two boundary/gluing argument. No paper discrepancy was
found. Construction of normalized coordinates, inverse/collar coverage,
and nonlinear gluing remain separate actions. Final acceptance still
requires the complete successful fresh run, exact artifact/import/source
binding, final control provenance and comparison of the final actual
types/definitions with this preliminary inspection.

## Final independent mathematical and evidence acceptance

The original action is accepted for the following exact source and evidence.
GitHub run `48361647973`, attempt 1, completed successfully for proof head
`b17191a65c516f34c11684f1329f93f4f46d1468`. The actual checked integration
is `06100d8911f3b65b1de1cb51e262a25080c892d8`, with parents, in order,
`f8779befa0c7cc301fd3b7066b2db58af613dbd9` and that proof head. I checked
the fetched Git object independently of the adjacent JSON metadata. Its
whole tree is `d5f071209d7d42938e5792afe1040f1d7c13b22e`, exactly equal
to the current local merge `d5b539957a4a637bad4a01bcbd34748095ad2bb5`.
The compatibility/publication base is therefore the exact main commit
`f8779befa0c7cc301fd3b7066b2db58af613dbd9`. All 48 source/control files
exported in the authenticated packet compare byte-for-byte with this
integration's Git objects. The only working-tree change at the comparison
was this review document; no proof, configuration or checker change is
being inferred from a similar branch name or earlier integration.

The independent evidence verifier completed with no rejected candidate,
recorded nonpass or missing root. Its durable report is
`docs/validation/disc-preglue-closeness-4b50/hosted-48361647973/verification.json`,
601,797 bytes, SHA256
`c92ea8c2f7b8e0c93c1f081fe90ed6f247104ccacb99c33081aff0c77ef8fd82`.
The report's durable and scratch copies are byte-identical. I checked its
actual plan, integration/source identities, all pass counts, source
inventory, audit inventory and authentication bindings against the saved
packet. It records all 36 implementation roots and `Audit4b50` as fresh
strict passes under the unchanged common checker/gate, warning-as-error
flags and pinned compiler. Every owned output bundle is locally rehashed,
and the audit imports the exact six-file output bundles from those 36
fresh implementation passes. The producer's 32,422-entry inherited-file
inventory remains stable.

The independently obtained service metadata identifies successful
pull-request run `48361647973` and artifact `16312497382`, named
`disc-preglue-closeness-check-4b50-48361647973-1`. The artifact is
6,857,163 bytes with service digest
`017d7944f0d4567525588664f32a3e8030c870063f75bc2ee2b2c84954b2704a`.
Its authenticated manifest binds 314 packet files. The saved run,
artifact and integration API snapshot hashes equal the report's recorded
hashes; the producer, workflow, branch, PR head and integration agree.
This establishes the service provenance of the packet reviewed here.
Local JSON snapshots are not presented as independently signed certificates.

The actual final strict audit log is 19,228,035 bytes with SHA256
`2c40c21e649fc1a2ec2103a2db93efb82e161c4c1083102713306be25399cc23`.
I independently parsed this log and compared it with the preliminary
actual-type review: all 51 complete public-type hashes, all six original
definition type/body hash pairs, all 111 declaration records and all 36
origin summaries are identical. Its actual totals are 111 declarations,
53 private declarations and 51 required public theorems. All private,
generated and auxiliary entries remain included. The recursive axiom
union is exactly `Quot.sound`, `Classical.choice` and `propext`; no other
axiom or error-recovery placeholder is accepted.

The final paper theorems therefore prove the unchanged original
whole-square comparison for every supplied original reading, including
the designated retained reading and any separately supplied normalized
reading. Both original sides, every full chord and fibre element, and the
empty ordinary stage are covered. The same native sequence, marked fibre
disc, reading nodes/scales and published preglue occur literally in the
actual types. The original action and its three prerequisite records are
unchanged. The manuscript correspondence recorded above stands: no paper
amendment is needed, and no new capture, no-neck, geometric-discreteness or
target-confinement premise remains in the paper application.

The cache/evidence boundary is explicit. The final workflow uses the
reviewed standard Lake/common-checker route, with current-source normal
validation before the isolated fresh owned-root phase. Its new receipt
identifies the restored scoped cache from integration `a9b5ba67...`;
earlier pinned main-donor qualification and source/control reviews remain
part of the documented provenance. Borrowed dependency binaries are
validated by that authenticated producer route and stable inventory;
they are omitted from this packet and have not been independently
rehashed locally. Neither this review nor the acceptance record claims
reconstruction of every historical cache key. The current workflow,
packager and verifier have the exact hashes independently reviewed in
`cache-receipt-review.md`; the common checker and gate are unchanged.

The verifier deliberately continues to say `proof_acceptance: false`:
that report establishes scoped compiler evidence. This final review
supplies the separate mathematical, original-contract and provenance
acceptance, and the adjacent accepted JSON binds both records. Its scope
is this action and these bytes. Normalization, inverse/collar coverage,
nonlinear correction and the complete Jain conjecture remain outside
this acceptance. The archived extra `FullConverges` application remains
uncompiled research and contributes no proof credit. No Lean process or
blueprint mutation was run by this independent reviewer.
