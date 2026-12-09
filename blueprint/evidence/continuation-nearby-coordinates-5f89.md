# Nearby continuation strips in the retained weighted coordinates

Reviewed mathematical report, **2026-12-09**. The full nineteen-root Lean
check, exhaustive actual-origin axiom audit and independent original-artifact
verification succeeded for source
[`95dbf685145cff27685b7b7686850f3c06427dc4`][accepted-source]. Independent
source and original-contract review accepts the mathematical scope described
below. The original evidence is published at
[`98b390a0c948c9e42676f0c6460cbcabcb61cd45`][published-packet]. Main-branch
integration and the one-node blueprint promotion are recorded separately and
remain pending at this report's preparation.

The manuscript was read directly from
`paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex`, whose unchanged Git
blob is `4abf5fbc99229a6d8eac2d6201aad6423053d418`. All mathematical source
links below use the accepted proof commit.

## The original action

This contribution addresses exactly
`continuation-maps--breaking-nearby-coordinates`. Its original statement and
hypotheses are preserved in `ContinuationNearbyCoordinates/CONTRACT.md`.

Fix one stored family member and a matched breaking configuration consisting of
a continuation strip and an autonomous strip. Retain its existing family of
frames and tubes parametrized by the neck length. There are positive constants
η and C and an eventual neck threshold N. For every R ≥ N and every native continuation strip v
with the same complete endpoint paths, if its compactified map has distance
d < η from the original preglue U_R, there is a state y in that family's original
`StripW1p δ ... 4` source, coordinate region and smooth core such that its original
tube map is exactly v and its continuous coordinate values have sup norm at most
C d. The constants are chosen before R and v and may depend on that fixed
member, breaking configuration and retained frame family. The quantifiers are
explicit in [Main.lean, lines 54–64][main-contract],
[CompactFamily.lean, lines 53–61][compact-quantifiers],
[MovingFamily.lean, lines 68–76][moving-quantifiers] and
[Paper.lean, lines 68–81][paper-cases].

The selected problem, retained packet weight, preglue, admissible frame family,
full endpoint paths and physical strip coordinate are unchanged. The proof does
not assert a bound on the weighted Sobolev norm from uniform map distance. Phase
alignment, correction existence and collar construction remain their separate
actions.

## Uniform recovery of the actual native point

The retained frame family supplies a compact set of finite-dimensional features
and a smooth ambient readout F(a,x). At x = 0 its vertical differential is
the differential of the original ambient embedding composed with a genuine
native tangent-frame equivalence.

`exists_uniformDisplacementInverse` uses the existing compact-parameter inverse
theorem and a smooth left inverse L_a of that vertical differential. It constructs
one smooth Q(a,e), with Q(a,0) = 0, on a uniform ambient displacement ball and proves
the projected equation

\[
 L_a\bigl(F(a,Q(a,e))-F(a,0)\bigr)=L_a e.
\]

For actual native displacements e = ι(y) − ι(x),
`exists_uniformNativeRecovery` then uses the existing uniform
native projection theorem to recover the actual manifold point. Both the nearby
native point and the reconstructed tube point are placed in the same injectivity
neighborhood before their projected equality is used. It also supplies the
uniform estimate ‖Q(a,e)‖ ≤ C ‖e‖. The hypotheses and the two distinct conclusions
are visible in [UniformInverse.lean, lines 40–53 and 140–158][uniform-inverse].

For the moving problem, `MovingGeometry` differentiates the exact ambient
inclusion identity of the original planar gauge diffeomorphism. It transports
the actual native tangent frame through that diffeomorphism. The transported tangent calculation is in
[MovingGeometry.lean, lines 53–102][moving-geometry]. Native recovery then
uses the retained full readout-to-tube identity explicitly at
[Main.lean, lines 119–130][native-readout]; agreement of a center and a
derivative is not used to infer an identity of nonlinear tubes.

## Weighted membership at the same retained weight

For a nearby native strip, define the ambient difference e between its physical
map and the physical preglue, and set ξ(z) = Q(a_R(z),e(z)). The uniform inverse
gives actual pointwise native recovery on the closed physical strip and the
desired continuous-value bound.

Membership in the original weighted source is a separate argument. The original
end-rate certificates give the native strip and the preglue's actual exterior
pieces decay, with their physical derivatives, toward identical full endpoint
profiles at rates strictly above δ. Subtracting these identical profiles cancels
the nonzero chord contributions. The exact exterior preglue identities and
longitudinal translations then give weighted first-jet integrability of e at the
original δ. The preglue is used through its smoothness and exact exterior
formulas; it is not assumed to solve the continuation equation. Tail constants
and cut thresholds may depend on the strip and neck; no uniform weighted norm
estimate is inferred. The negative and positive arguments are in
[JetPreglue.lean, lines 48–158][preglue-jets].

The existing coordinate-jet estimate applies to Q because it is smooth,
Q(a,0) = 0, and the retained feature derivatives are uniformly bounded. It bounds
the original weighted first jet of ξ by a constant times that of e. Thus ξ has
the required weighted integrability without changing δ or assuming the desired
coordinate membership.

## True traces and equality on the compactified strip

Native recovery identifies the tube point with v on the closed physical strip.
The original reverse boundary-trace equivalences therefore put ξ on both actual
trace planes. `exists_weighted_state_of_coordinates` constructs the weighted
state whose continuous representative agrees with those literal inverse
coordinates on the closed physical strip, proves membership in the
coordinate region and core, and recovers equality of compactified maps. This
includes the full ends, not only values in the open strip. Its statement records
the closed-strip representative equality explicitly in
[CoordinateJets.lean, lines 45–76][coordinate-state]. The original tube's
bounded continuous extension to ℝ² carries the sup-norm and pointwise bounds
displayed by [Consumer.lean, lines 49–69][consumer].

For moving ambient spaces, the endpoint-readback argument obtains compactness
from the image of the strip's own compactified map. The closure of its closed-strip
image is a closed subset of that compact range. No global compactness assumption
on the moving ambient space is added. This is the compactness argument in
[EndChords.lean, lines 45–74][end-chords].

## The original paper application

`paperNearbyCoordinates_of_retained` applies to any already-retained admissible
frame family and its actual boundary traces. `paperNearbyCoordinates` applies it
to the original named retained choices. Every endpoint-rate and geometric input
introduced by the generic lemmas is discharged from the original packet and
the already formalized retained families. Their public signatures are in
[Paper.lean, lines 93–99 and 212–221][paper-theorems].

The generic assembly theorem explicitly takes nonnegative δ, the ambient
inclusion isometry, actual center/tangent data, actual boundary traces and
weighted first-jet membership of the ambient difference; see
[Main.lean, lines 70–82][generic-assembly]. The compact and moving family
adapters additionally receive complete limit levels, both endpoint-jet
suppliers and exact equation/boundary collars, as their signatures show in
[CompactFamily.lean, lines 65–79][compact-inputs] and
[MovingFamily.lean, lines 80–94][moving-inputs]. The paper theorem supplies
these inputs for the original selected data and original positive δ. The
intermediate lemmas do not introduce new hypotheses into the final paper
application.

All nine `PaperContinuation` constructors are covered under their original
stored hypotheses, as defined in
[NativeSelectedContinuationRegularityPaper.lean, lines 63–82][paper-problem-type]:

| Constructor | Retained problem |
| --- | --- |
| `ordinary` | Ordinary-stage continuation, including the empty stage |
| `compactPhysical` | Physical cylindrical compact family |
| `compactFinal` | Final cylindrical compact family |
| `ordinaryToIncoming` | Ordinary-to-incoming comparison |
| `incomingToOrdinary` | Incoming-to-ordinary comparison |
| `selectedCompact` | Selected compact continuation members |
| `ordinaryToSelectedIncoming` | Ordinary-to-selected-incoming comparison |
| `selectedIncomingToOrdinary` | Selected-incoming-to-ordinary comparison |
| `selectedMoving` | Selected moving comparison, both orientations, with its original `edge ∉ s` hypothesis |

Each required negative and positive breaking direction is included.
`nearby_original_contract` expands the conclusion to display the original source
state, region and core, exact map equality, continuous representative and
pointwise bound. The generic retained-family theorem remains usable by a later
compatible coherent selection without reselecting frames here.

## Paper correspondence and remaining proof

This action supplies an analytic ingredient of the manuscript's continuation
gluing argument; the manuscript does not name this particular coordinate result
as a separate theorem. The fixed-boundary continuation argument appears after
`eq:pair-square`, at [manuscript lines 796–809][paper-fixed-continuation], and
the original end asymptotics are invoked at
[lines 831–832][paper-end-rates]. The moving-boundary comparison retains full
parametrized end paths and boundary-plane identifications under its change of
variables at [lines 1317–1327][paper-moving-ends]. The subsequent breaking and
gluing claim giving chain maps and inverse homotopies appears at
[lines 1422–1435][paper-gluing]. These are the passages used for the source
correspondence review.

There is an endpoint-naming difference that should be explicit. The manuscript
calls a strip x → y when x is its limit at s = −∞ and y its limit at s = +∞,
at [lines 783–785][paper-arrow-convention]. The existing native Lean API names
the negative face `output` and the positive face `input`, as recorded by
`ContinuationStrip.atOutput` and `.atInput` in
[ContinuationCore.lean, lines 75–79][native-end-names];
[StripDomain.lean, lines 39–42][strip-parameter] defines the increasing
compactification parameter. Thus manuscript x corresponds to Lean `output`,
and manuscript y to Lean `input`. The nearby-coordinate theorem fixes both
complete endpoint paths and treats both breaking sides, so this naming
difference does not change its conclusion. A later count or chain-map
comparison must use this dictionary. This review does not establish a mismatch
in those downstream constructions.

The independent source reviews found no additional mathematical hypothesis or
weakened conclusion in this action requiring a manuscript amendment. This is a
review of the stated ingredient and these passages, not a new audit of the
entire paper.

The action's three original inputs are the formalized uniform frames, actual
boundary traces and native end jets. The subsequent phase-slice closeness,
boundary gluing, compactification and final conjecture retain their own
obligations and statuses. Completing this action alone does not establish the
whole Jain conjecture.

## Accepted compiler, audit and original evidence

The full scoped workflow succeeded at the exact proof source. Its original
provider artifact, independently retrieved provider/run metadata and the
unchanged receiver bind the following results. This is the complete action
workflow; the earlier one-root and four-root diagnostics are not used as its
acceptance evidence. See the [full run][full-run], [original provider record][provider],
[original producer record][producer] and [receiver result][verification].

| Item | Observed result |
| --- | --- |
| Proof source | `95dbf685145cff27685b7b7686850f3c06427dc4` |
| Full workflow | `continuation-nearby-check-5f89.yml` |
| Full run / attempt / job | `48257053864` / `1` / `148141260179` |
| Fresh strict roots | 19: all 18 implementation modules and `Audit` |
| Owned output companions | 114; six per fresh root |
| Input stability | Every fresh root passed with stable recorded inputs |
| Warning policy | Warnings treated as errors |
| Project source closure | 3,107 modules, with exact source/import-header binding |
| Actual-origin audit | 199 declarations in 18 implementation origins |
| Private declarations | 121; private and generated declarations are included by actual origin |
| Required authored public heads | All 41 present and checked |
| Recursive axioms | Only `propext`, `Classical.choice`, `Quot.sound` |
| Original artifact | `16262056007`, `continuation-nearby-check-5f89-48257053864-1` |
| Original ZIP bytes | 28,280,794 |

The pinned compiler is Lean 4.36.0, with executable SHA256
`db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.
The original ZIP has SHA256
`9f8fc89a660dd22e5adf034c8915124b0578116c133e863beefd8559845fc574`.
The receiver's SHA256 is
`f6cbf7773b6dc45c03cdcd94ae2458dc0b3f87c0575955dc8baa3d6fcae5aaee`,
and its preserved verification receipt has SHA256
`7255496ec5524eaa7327dff21ece5ef4d1b8c554c79180c6ba103eabc4921410`.
These identities are retained in the [publication binding][binding].

The successful run reused 3,011 legacy dependency modules and 77 previously
fresh dependency modules after exact input qualification. Every owned root
was checked freshly. The receiver verifies the preserved original dependency
receipts and logs and their source/import/output bindings. Borrowed dependency
bodies are omitted from this bounded packet, so its replay does not claim to
rehash those omitted bodies or repeat the dependency compilation. This boundary
is explicit in the original [verification result][verification].

The receiver verifies original evidence and exhaustive audit consistency;
mathematical acceptance additionally uses independent review of the unchanged
original action and all nine applications. The
[source-contract review](continuation-nearby-coordinates-5f89-review/source-contract-review.md)
and [artifact review](continuation-nearby-coordinates-5f89-review/artifact-review.md)
record those distinct checks. The original action snapshot retains digest
`5bc3cab8a940c277c1005b93419b7e6800faef1ac9c0ef9116c839c18a9a76dc`.

## Durable publication and offline replay

The original evidence packet was published in commit
[`98b390a0c948c9e42676f0c6460cbcabcb61cd45`][published-packet], whose sole
parent is the accepted proof commit. Publication run
[48259703357][publication-run], job `148150177608`, succeeded. Independent
public readback checked all 224 published blob identities and bytes and
reconstructed the exact original ZIP; see the
[publication receipt](continuation-nearby-coordinates-5f89-review/publication-receipt.json)
and [public readback](continuation-nearby-coordinates-5f89-review/publication-readback.json).

The packet preserves the complete provider ZIP as 216 ordered parts, together
with the original metadata, unchanged receiver, reviewed transport and exact
inventory. It is not a repacked compiler result. Its binding SHA256 is
`21e10044dfe5bbc0b0de3e0bdbd59e00ee16f8d5a715fe37bbcf56e03e5603e2`;
its inventory SHA256 is
`9d4f60af024a653752fe0f92908425ab39d289c424ab88d4de6be9f9dae55260`.
The [fixed replay instructions][replay] and [packet inventory][inventory]
are part of that immutable publication.

For offline replay, the published packet, pinned proof/controller objects
and every referenced historical source object must already be present in the
local Git repository. The controller commit is
`c57f16fc987819adb053edacba3c5bf4faba15af`; it fixes both reviewed transport
and receiver sources. An ordinary Git read in a partial or promisor clone may
otherwise fetch a missing object. With the required objects available locally,
run the following command from the repository root and choose a new output
path outside the packet.

```bash
NEARBY_REPO="$PWD"
NEARBY_PACKET="$NEARBY_REPO/blueprint/evidence/continuation-nearby-coordinates-5f89"
NEARBY_REPORT=/tmp/continuation-nearby-replayed-verification.json
python3 "$NEARBY_PACKET/transport.py" replay \
  --packet "$NEARBY_PACKET" --repo "$NEARBY_REPO" \
  --binding-sha256 21e10044dfe5bbc0b0de3e0bdbd59e00ee16f8d5a715fe37bbcf56e03e5603e2 \
  --inventory-sha256 9d4f60af024a653752fe0f92908425ab39d289c424ab88d4de6be9f9dae55260 \
  --output "$NEARBY_REPORT"
```

Replay reconstructs the original ZIP in temporary storage, verifies it with
the pinned receiver and requires the resulting report to agree with the
preserved verification result. It does not run Lean; the checks are local
when the required Git objects are already available. The output must not
already exist. Reports and acceptance reviews
remain siblings of the exact packet directory, preserving its fixed inventory.

## Integration boundary

The accepted source is distinct from its eventual publication on main. A
source-preservation check against main
`865466c3e74ad12c1d6324ebe893cc3ef743a424` verified all 3,107 project source
files and exact import headers in the accepted closure. All 3,088 pre-existing
dependencies agree with that main commit; all 19 owned roots agree with the
accepted proof. The prepared integration worktree also matches all those
source bytes, and ten common build/control files agree across proof, main
and worktree. See the
[source-preservation review](continuation-nearby-coordinates-5f89-review/source-preservation.json).

Later main advances and the final one-node metadata/render diff require their
own preservation record. The final integration commit, current graph counts
and renderer result are intentionally recorded separately. No fresh
whole-integration or whole-project Lean build is claimed by this
source-preserving publication.

[main-contract]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/Main.lean#L54-L64
[compact-quantifiers]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/CompactFamily.lean#L53-L61
[paper-cases]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/Paper.lean#L68-L81
[paper-problem-type]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean#L63-L82
[uniform-inverse]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/UniformInverse.lean#L40-L158
[moving-geometry]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/MovingGeometry.lean#L53-L102
[preglue-jets]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/JetPreglue.lean#L48-L158
[coordinate-state]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/CoordinateJets.lean#L45-L76
[consumer]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/Consumer.lean#L49-L69
[end-chords]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/EndChords.lean#L45-L74
[paper-theorems]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/Paper.lean#L93-L221
[paper-fixed-continuation]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L796-L809
[paper-end-rates]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L831-L832
[paper-moving-ends]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1317-L1327
[paper-gluing]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L1422-L1435
[paper-arrow-convention]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex#L783-L785
[native-end-names]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Floer/ContinuationCore.lean#L75-L79
[strip-parameter]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Floer/StripDomain.lean#L39-L42

[moving-quantifiers]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/MovingFamily.lean#L68-L76
[native-readout]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/Main.lean#L119-L130
[generic-assembly]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/Main.lean#L70-L82
[compact-inputs]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/CompactFamily.lean#L65-L79
[moving-inputs]: https://github.com/gexahedron/unit-vector-flows-lean/blob/95dbf685145cff27685b7b7686850f3c06427dc4/JainFirst/Unconditional/ContinuationNearbyCoordinates/MovingFamily.lean#L80-L94

[accepted-source]: https://github.com/gexahedron/unit-vector-flows-lean/tree/95dbf685145cff27685b7b7686850f3c06427dc4
[published-packet]: https://github.com/gexahedron/unit-vector-flows-lean/tree/98b390a0c948c9e42676f0c6460cbcabcb61cd45/blueprint/evidence/continuation-nearby-coordinates-5f89
[full-run]: https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48257053864
[publication-run]: https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48259703357
[provider]: https://github.com/gexahedron/unit-vector-flows-lean/blob/98b390a0c948c9e42676f0c6460cbcabcb61cd45/blueprint/evidence/continuation-nearby-coordinates-5f89/artifact-provider.json
[producer]: https://github.com/gexahedron/unit-vector-flows-lean/blob/98b390a0c948c9e42676f0c6460cbcabcb61cd45/blueprint/evidence/continuation-nearby-coordinates-5f89/producer-run.json
[verification]: https://github.com/gexahedron/unit-vector-flows-lean/blob/98b390a0c948c9e42676f0c6460cbcabcb61cd45/blueprint/evidence/continuation-nearby-coordinates-5f89/verification.json
[binding]: https://github.com/gexahedron/unit-vector-flows-lean/blob/98b390a0c948c9e42676f0c6460cbcabcb61cd45/blueprint/evidence/continuation-nearby-coordinates-5f89/binding.json
[replay]: https://github.com/gexahedron/unit-vector-flows-lean/blob/98b390a0c948c9e42676f0c6460cbcabcb61cd45/blueprint/evidence/continuation-nearby-coordinates-5f89/REPLAY.md
[inventory]: https://github.com/gexahedron/unit-vector-flows-lean/blob/98b390a0c948c9e42676f0c6460cbcabcb61cd45/blueprint/evidence/continuation-nearby-coordinates-5f89/packet-inventory.json
