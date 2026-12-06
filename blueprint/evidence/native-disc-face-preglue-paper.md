# Disc-face pregluing at the original ordinary and trine inputs

**Status: source reviewed; strict compilation and execution of the paper audit are pending.**
The original `face-pregluing` action remains **Open**. This report records two
concrete paper bindings of the explicit geometric construction; it does not
close the complete required-face pregluing action or assert the Floer equation for the
trial maps.

The reviewed source consists of three new roots:

| Source | Role | Required public heads |
| --- | --- | ---: |
| [NativeDiscFacePreglueOrdinary.lean](../../JainFirst/Native/NativeDiscFacePreglueOrdinary.lean) | Every stage of the same original ordinary family, with its complete original disc fibres | 9: 3 definitions, 6 theorems |
| [NativeDiscFacePreglueTrine.lean](../../JainFirst/Native/NativeDiscFacePreglueTrine.lean) | The retained original disc, node and principal strip of an actual trine critical configuration | 19: 2 definitions, 17 theorems |
| [NativeDiscFacePregluePaperAudit.lean](../../JainFirst/Native/NativeDiscFacePregluePaperAudit.lean) | Exhaustive actual-origin and recursive axiom audit of the two adapters | 2 implementation origins, 28 required public heads |

The 28-head count is a source inventory: five definitions and 23 theorems.
It is not a successful compiler or audit result. The accompanying
[JSON inventory](native-disc-face-preglue-paper.json) binds the reviewed source
bytes, exact public names and kinds, assumptions and pending validation.

## The ordinary binding uses the full original fibres

The input is the existing `OrdinaryStageFamily G φ axes F aL`, a stage
`s : Finset E`, an original `mixedStageChord G (P.data s) s`, a physical side,
and an element of its Maslov-two evaluation fibre. The stage is unrestricted;
the protected empty stage is included.

`mixedStageChord` is the actual Hamiltonian chord for `P.data s` between
`G.vertexConstraint` and `edgeStage s`. The new `ordinaryFaceMaslov` uses the
existing determinant Maslov character on the selected side. The two
`ordinaryFaceFibre_lower` and `ordinaryFaceFibre_upper` identities identify
`OrdinaryFaceFibre` literally with the existing vertex and stage evaluation
fibres at the original chord endpoints. No smaller class carrier or additional
disc-existence premise is substituted for those fibres.

The existing
`OrdinaryNativePotentials.boundaryStructure_eq_round` theorem identifies the
round product structure with the frozen boundary structure of this same
`P.data s` at times 0 and 1. Consequently
`ordinaryFibreDisc_physicalHolomorphic` concerns the actual datum used by the
construction, including at the empty stage. Nondegeneracy comes from
`sphereProductForm_isSymplectic (Dart E)`.

The generic fibre construction selects one marked representative of the
supplied quotient element before the node and scale are supplied.
`ordinaryPreglue` then uses that fixed representative and the original
Hamiltonian flow at every positive scale. Its finite-strip readback is the
explicit `physicalMap`; its physical restriction is smooth through the closed
strip, both compactified end edges carry the entire original chord, and the
two boundary edges lie on the original lower and upper branes, including
corners. The inserted representative has the original full relative disc
class and its original Maslov value two.

This ordinary adapter starts from a quotient fibre element. Equality with a
previously selected representative is not asserted. The trine adapter below
instead consumes its retained representative directly.

## The trine binding keeps the retained critical configuration

The input is `TrineHeightCriticalDiscConfiguration u` for the original
sequence `u : ℕ → Strip D input output`. This is the existing conserved
critical configuration with its own profile, physical disc, boundary side,
marked attachment and original class. The adapter does not replace that
input by an abstract preglued map.

`trineAttachedDisc` sets its disc to the literal `C.disc.val`, its mark to
`1`, and its node condition to the original `C.marked_node`. It uses `C.upper`
and the longitudinal coordinate `C.profile.point.re`. The attachment theorem
refers to `C.profile.principalStrip` at the original profile point. The
disc is holomorphic for the original boundary-frozen structure of `D`.
Its original integral minimal class and the original native Maslov value two
are retained. No quotient representative or new disc is chosen in this
adapter.

The original principal strip is stationary. Applying
`stationaryStrip_endpoints` to that exact strip proves `output = input`, so
the new compactified map has the original output chord at its negative end
and the original input chord at its positive end. The construction uses
`isSymplectic_trineProductForm.isNondegenerate`; it does not add a
nondegeneracy assumption to the configuration.

For every positive insertion scale, `trinePreglue` has the same physical
readback, smoothness and original boundary labels as the generic construction.
For a point `p` in the closed physical strip satisfying
`1 / 4 ≤ |p.1 - C.profile.point.re|`, its strip map is exactly the strip map
of the retained `C.profile.principalStrip`.

The inverse flow reads back the same retained disc at every physical strip
point. On a valid rescaled core, with `z.im ≥ 0` and `‖ε * z‖ ≤ 1 / 8`,
the readback is exactly `C.disc.val (standardCayley z)`. Membership of the
rescaled point in the original closed strip is proved by the generic domain
construction. The upper insertion coordinate reverses both real coordinates,
as required by the holomorphic upper-half-plane orientation.

The class and Maslov statements here concern the inserted original disc.
They do not yet compute the relative polygon class of the smoothed square.

## Audit contract and independent review

The paper audit directly publicly imports and directly imports all declarations
from both adapter modules. Its explicit table includes `OrdinaryFaceFibre` as
a definition (`defnInfo`), despite its `abbrev` source syntax. It checks all
28 required heads for the actual module owner, export visibility and
`ConstantInfo` kind. Independently of that table, it inventories every
declaration originating in each adapter, including private and generated
declarations, and recursively checks their axioms against `propext`,
`Classical.choice` and `Quot.sound`.

The audit emits per-declaration records, a summary for each of the two origins,
and one aggregate summary. These records must come from an accepted strict
compiler run and be bound to that run's exact source and log hashes before
they can support acceptance.

The root and coordination reviewer independently reviewed the trine binding;
the coordination reviewer independently reviewed the paper audit. The domain
agent independently checked the ordinary binding against the original chord,
Maslov and round-boundary APIs. These reviews found the intended mathematical
contracts and witness identities preserved. Lean elaboration, warning-free
strict compilation, exact-artifact review and execution of the paper audit
remain pending for all three roots.

## Source base and isolated validation

A read-only source comparison against the published generic revision
`d580d86da894dca20ac996f9ce4d1792ffd6d668` found no additional upstream source
requirement. In the three-root source-import inventory, the only changed
existing dependencies were the ongoing generic `Map` and `Compactification`
repairs; the three paper roots are new. Every non-disc dependency present on
`main` at `866f7bd2365e60bfd1fead1ea54019b719e80189` matched the local source.
The intended paper base is the settled generic revision
`cf710d3af9bc60c29540c1d7a9389e6eb9c5884b`, containing those repairs. This comparison is source-review evidence; hosted acceptance uses
the actual Lean import parser and recursive source-bound receipt checks.

A separate hosted helper is being prepared under the exclusive
`04dd-disc-paper` identity. It will freshly compile these three roots and
validate the two-origin, 28-head audit. Its proof revision remains disabled
until the exact paper source is published and pinned. It reuses the already
authenticated 2,539-module checkpoint only through the preserved
compiler/source/import/output and recursive replay guards. A local estimate
of missing prerequisites is a resource-planning snapshot and grants no proof
acceptance.

## Remaining mathematical obligations

These adapters supply actual geometric trial maps at the original paper
inputs. Weighted-section and native-gauge membership, quantitative weighted
residual estimates, the smoothing class and energy calculation, nonlinear
correction, the complete coherent face family, collar/exhaustion properties,
and full-building convergence remain separate obligations. No blueprint
status, equation, residual, collar or `FullConverges` claim is changed by this
report.
