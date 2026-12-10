# Independent review: actual off-centre ordinary frame fields

**Mathematical and inspected-API source review: PASS for the typed-domain revision.**
This report reviews the mathematics of the frozen two-module package at
`3a5e9a2918f6a3e843395e18f7a206e8e9f8328b` and the separate proof-only
revision at `bc89976ab579a27168741c63751fcfcda4b971c7`. The revision addresses
the one historical-diagnostic-backed elaboration concern identified below.
The package remains **UNCOMPILED**: no Lean execution, kernel acceptance,
executed axiom audit, or completed coefficient covariance is claimed.

## Exact frozen source

Both complete public source files were read independently and their SHA-256
values and byte counts verified against their author provenance.

| File under `offcentre-frame-candidate/JainFirst/Pairwise/` | SHA-256 | Bytes / lines |
| --- | --- | --- |
| `NativeContinuationPreglueOrdinaryOffCentreReadout.lean` | `6ab2b22662773ff8c884005ee0461579b6dde1f4997b3a75dd9553b7349a8ae4` | 20,125 / 342 |
| `NativeContinuationPreglueOrdinaryOffCentreActual.lean` | `33bcd067c033f7de3e71d1a9ad4b0a1d89d86af306feecddf296327e6df97b65` | 16,450 / 279 |

The public checkpoint is
[`3a5e9a2918f6a3e843395e18f7a206e8e9f8328b`](https://github.com/gexahedron/unit-vector-flows-lean/commit/3a5e9a2918f6a3e843395e18f7a206e8e9f8328b).
The prefix is `docs/research/continuation-readout-retention-6e96/offcentre-frame-candidate/`.
The immutable public source, rather than an incomplete local write, is the
reviewed object. The author review SHA-256 is
`9445733483dd87d383c63e80b21673b4ec2068d69190ce3dcfae563132920d57`;
the original provenance SHA-256 is
`82c494037d88cbaaa2cde29d896e42a09948f698b3503f3a137d5e6f6d20006b`.

The source declares five public theorems and two public definitions. It has
no explicitly private theorem commands. These are source-command counts,
not an observed inventory of generated constants or axioms.

## Pinned dependencies and interfaces

All seven listed production dependencies were independently read as immutable
Git objects at `feb57f942cde3a9e2825a4074706e3d4eaa96a40`; their Git blob
identities and SHA-256 values match the original provenance. They comprise
the breaking-frame interface, preglue norm identities, ordinary spatial
coefficient domain and identification modules, original spatial recovery
estimate, retained coefficient comparison, and closed-strip helper module.

The analytic parent `RegionalReadoutJets` has the accepted source SHA-256
`a4fd6db12a10b2cd9125d5e6358b0078d744aeb0d4f04d0a0aac51637e6c266d`
at source `823065e09d10b0251c770b0f399ce9424fd15f50`.
Its successful [hosted run 48500224010](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48500224010)
does not compile the present package.

The earlier centre-bound module matches the frozen `43724351` source
`eab05a1e282b48d7461d460c0cc2f9a2480f9050112cbe5b0dc953c20ebeb072`.
The finite first-jet helper and original-radius recovery module match their
frozen `d19f9d00` sources
`83c17191c83c122bf580e91b3134fa3438f8e374a3072560dadffa101de899e8`
and
`233a761a353377ab711e88e16339cf1a770fe1ef7fcaeff1779926426c7954c0`.
Their previous source reviews remain distinct from compiler acceptance.

Direct `import all` makes available the inspected private
`RegionalReadoutJets.contDiff_readout_fiberDerivative` and
`JainFirst.Native.Slice.Block.stripClosed_mem_nhds`.
The declarations used for actual geometry have the required original inputs:

- `mem_coefficientDomain_of_tube` derives domain membership from
  `C.compactTube_eq` and membership in the original tube-radius ball.
- `mixedStageCompatibleCoreSpatialVertical_eq_tube` identifies the true
  vertical derivative with the ambient inclusion differential composed with
  the inverse of the actual off-centre tube frame.
- `mixedStageCompatibleCoreSpatialRead_eq_tube` identifies the actual
  ordinary reader on that physical tangent image.
- `readout_vertical_centre_frame` gives the corresponding literal preglue
  centre identity, using the actual preglue frame.

No new bounded-frame, inverse, physical equality, or coefficient-domain
premise is hidden in these interfaces.

## Finite expressions and uniform first-jet bounds

The two definitions retain the original ordinary feature map and transport.
The forward field composes the preglue centre Gram reader with the ordinary
vertical derivative at the displayed displacement `ξ z`; the reverse field
uses the original ordinary reader at that same displacement and the preglue
centre vertical derivative. Both use the same longitudinal source shift.

The compact carrier is the product of `A.featureSet` and the original
ordinary feature range. The production coefficient-domain theorem gives an
open neighbourhood of that same feature range and an auxiliary positive
radius `ρ`. Smoothness of both expressions is established on that open
product times the ball of radius `ρ`. The auxiliary estimate uses
`r = ρ / 2); it does not change `C.tube.radius`, select a new chart, or
weaken the final original-radius recovery conclusion.

The parameter field is the actual pair

`a(q) = (stripMap W.features q, χ_C(q + (shift, 0)))`.

Its full derivative is bounded by
`max A.jetBound (2 * ‖C.background‖)`.
The first term is the fixed preglue feature-jet bound. The second comes from
the original true bounded background and its equality certificate.
Longitudinal translation and the open-strip neighbourhood identity justify
conversion between `fderivWithin` on the closed strip and actual `fderiv`
at the evaluated interior point.

The finite-difference helper is applied to the two smooth expressions on this
fixed compact carrier. Its hypotheses require only local differentiability
and small displacement at the evaluated point; no global smallness of the
displacement field is assumed. It bounds the value difference and the full
source operator norm of its derivative by

`B_difference * (‖ξ z‖ + ‖fderiv ℝ ξ z‖)`.

Both the off-centre and zero-displacement fields are locally smooth, so the
derivative of their difference is the difference of their derivatives.
The existing uniform centre estimates then give absolute first-jet bounds
by the triangle inequality. The chosen analytic constant is positive and
precedes every preglue member, shift, displacement field and source point.

This is a full source first-jet estimate, retaining both source directions.
It is not an estimate of only the longitudinal derivative or only the field
values. Finite-dimensionality of the feature space is explicit and supplies
the required proper jet space.

## Actual off-centre frame identity and mutual inverses

At a point in the original radius ball, the proof first derives membership
in the original ordinary coefficient domain. It then uses the actual
off-centre frame

`C.tube.tube_frame (z + (shift, 0)) (ξ z) hx`.

This frame is never replaced by `C.tube.frame 0`. The supplied physical
coincidence puts the ordinary and preglue calculations at the same target
point. Applying the two existing reader/vertical identities gives the
opposite compositions of this ordinary frame and `W.tube.frame 0 z`.

Both inverse identities follow by cancellation of the same continuous linear
equivalences in the correct order. The proof does not infer invertibility
from injectivity of unrelated ambient vertical maps. It uses no Hamiltonian
identity and no equation or residual-zero premise: these are geometric frame
identities.

The bounded derivatives refer to the displayed smooth finite fields. The
actual-splice theorems identify their values with the literal frame
compositions and also retain the physical source germ and local coordinate
smoothness. They do not define or assert a global completed coordinate state,
a boundary trace map, or a completed derivative conjugacy.

## Same recovery function, original weight and neck quantifiers

Each final theorem invokes the corresponding frozen actual-splice recovery
theorem once and destructures its one witness `Q`, its positive rate, and
its positive state bound. The later analytic estimate supplies an auxiliary
radius and frame constant; it does not supply or select another recovery
function.

The recovered coordinate remains exactly the original formula. The negative
case uses `z + (R, 0)`; the positive case uses `z - (R, 0)`, with the
proof's `(-R)` representation normalized explicitly. The same original
`T.frames R hR`, coefficient datum, section `C`, stage, endpoints and weight
`δ` occur throughout.

Every recovery certificate is retained together at this exact `Q`:

- Membership in the ball of the whole original tube radius.
- Membership in the original ordinary coefficient domain.
- Equality to the literal physical preglue centre.
- Equality of those physical maps as a full source germ.
- Local smoothness of the recovered coordinate.
- The recovered coordinate's full first-jet exponential bound.

The original rate is retained, with both `0 < rate` and `δ < rate`.
The decay estimate tends to zero, so increasing only the eventual neck
threshold makes the recovered first jet smaller than the auxiliary radius
and than one. This preserves the whole original tube radius and the
original width-two splice window, including its horizontal endpoints.

One final constant is chosen as

`B = max Bstate (max (2 * Bframe) (Bframe * Bstate))`.

It is positive because it dominates the original positive state bound.
Its three terms respectively preserve the coordinate-decay certificate,
give the absolute value-plus-derivative bounds when the coordinate jet is
at most one, and bound both exponentially small first-jet differences.
The same final `B` therefore controls all retained conclusions without
changing the rate.

The choices `Q`, `rate`, and `B` precede the eventual quantifier over
`R`, every original proof `hR : T.start ≤ R`, and every splice point.
There is no point-dependent or neck-dependent reselection of the chart,
recovery function, radius, or constant.

## Original-source elaboration concern

The original readout proof constructs `hΦ₀` and `hΦ₁` by composing
`hPre.contDiffOn` or `hOrd.contDiffOn` with an inline lambda that projects
from a domain membership proof, then calls `.clm_comp`. At that stage the
source set can remain a metavariable.

This concern is tied to actual prior compiler evidence. In
[run 48484351109](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48484351109),
the earlier `RegionalReadoutJets` source at `4152c8c1` failed on the same
composition shape with an invalid projection because the membership proof's
type still depended on an unknown source set. The original 4,796-byte
incremental log has SHA-256
`f361305124a36e6b6197a320b8cec7969abaaa08c6567832fa553f7401fa0da4`.

No compiler error has been reproduced for the present off-centre source.
The bounded remedy is explicit `ContDiffOn ... Ω` and
`MapsTo ... Ω ...` intermediate facts for the two source maps, followed by
the same composition proof. This changes proof typing only, not the
mathematical inputs or conclusions. The frozen original remains identifiable
by its original hash.

## Independent check of the typed-domain revision

The separate revision is
[`bc89976ab579a27168741c63751fcfcda4b971c7`](https://github.com/gexahedron/unit-vector-flows-lean/commit/bc89976ab579a27168741c63751fcfcda4b971c7),
under
`docs/research/continuation-readout-retention-6e96/offcentre-frame-typed-domain-candidate/`.
I independently read the complete new public source and compared it with the
original frozen bytes.

| Revised file | SHA-256 | Bytes / lines |
| --- | --- | --- |
| `NativeContinuationPreglueOrdinaryOffCentreReadout.lean` | `fdd9925c59f544d068f67b7d9e4bea23a48fd8a6661b98ede5733f30a6169a45` | 20,622 / 354 |
| `NativeContinuationPreglueOrdinaryOffCentreActual.lean` | `33bcd067c033f7de3e71d1a9ad4b0a1d89d86af306feecddf296327e6df97b65` | 16,450 / 279; unchanged |

Exactly one contiguous local proof block changes. It introduces
`hPreOn` and `hOrdOn` with explicit domain `Ω`, and
`hPreRange` and `hOrdRange` with explicit `MapsTo` domains and codomains.
The first membership proof uses the original first product projection; the
second uses the original `hProduct` and the original ordinary feature/fibre
projection. The two smoothness proofs then pass these named facts to
`.comp` before forming `.clm_comp`.

The change adds twelve lines. Every other byte of the readout module is
unchanged, and the entire actual-splice companion is byte-identical. In
particular, all five public theorem headers, both definition bodies, imports,
section parameters, compact carrier, original tube, auxiliary radius, bounds,
rates and recovery witnesses are unchanged.

The new named facts provide the source-domain information before the
membership projections are elaborated. This addresses the identified
source-level concern without adding a mathematical premise. I found no
further concrete source/API blocker in the bounded review. The change is a
typing precaution based on the historical failure, not a claimed successful
compiler run or a reproduced failure in the original off-centre package.

The revision README has SHA-256
`6b8cafee46b36733d40793bd6e9bec2f5e39f92477ebbf4391a9759b2ea29c91`;
its provenance has SHA-256
`443ed4fc88cd4a6498d488efdb890baf3dc9ed608c7bfa474a699058d8fa205b`.
The original `3a5e9a29` source and author records remain unchanged.

## Scope and acceptance

The mathematical contracts remain faithful to the original-radius,
original-weight ordinary/pre-glue comparison. No paper mismatch was found in
this bounded result. No geometric or analytic bound is assumed where the
conclusion purports to derive it.

The package does not prove residual-aware coefficient covariance. On the
splice the physical residual may be nonzero; the reader-residual correction
must still be retained in any later covariance argument. The package also
does not prove trace preservation on strip boundaries, a weighted source
translation isometry, a cut/patch estimate, an index or phase statement,
surjectivity transfer, or a sliced inverse.

The review was read-only on all proof files and production controls. Source
mathematics and pinned-interface inspection are not compiler acceptance.
