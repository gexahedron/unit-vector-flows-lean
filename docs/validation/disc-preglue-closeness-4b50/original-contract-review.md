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

This is a source and original-contract review of the pinned baseline and the
specified adapter obligations. It is not a claim that the new final adapters
exist or pass Lean, nor acceptance of compiler evidence. The action must stay
Open until those adapters, all owned implementation roots, the exhaustive
axiom audit, and their independently checked evidence are complete.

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

The final ordinary statement must quantify every member of
`OrdinaryFaceCarrier P stage`, for every stage including the empty stage. The
local-trine statement must quantify every member of `TrineFaceCarrier F aL`.
These carriers retain the full chord, side, and original Maslov-two fibre
element, hence its actual marked representative `fibreDisc`.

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
`stageCarrierDiscReading` and `trineCarrierDiscReading`. The paper-facing
wrappers must consume those exact definitions. Re-running a generic
`nativeDiscReading` choice is not justified by equality of the represented
limit. A generic theorem for any supplied `StripDiscReading` is useful as a
separate consumer, including for normalized choices; it must not replace the
literal retained-carrier specializations.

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

The active reference locates this obligation in
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, Section 3
(`sec:intersection`, `eq:pair-square`). That argument identifies the ends of
the one-dimensional strip moduli space with broken strips and Maslov-two
discs. Global comparison to the same disc preglue is an analytic input to the
inverse-gluing/collar-coverage part of that assertion. The reviewed result
does not by itself prove a nonlinear correction, inverse uniqueness, a collar
homeomorphism, or the boundary count identity, and those separate actions
retain their scope and owners.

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
