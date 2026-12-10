# Actual V10 ReferenceAdoption diagnostic repair

This is an uncompiled candidate against immutable proof `8b58ed06c72d5c2501f7f0242c073159b252b9b2`. It is outside the active repository. No source ref, inventory, theorem contract, blueprint status or compiler setting has been changed.

## Authenticated failure

V10 run `48499944792`, attempt 1, job `148991467608` passed twelve owned incremental modules, including CertifiedIdentity, CertifiedMovingIdentity and ReferenceGeometry. ReferenceAdoption failed and its two descendants were blocked. No strict fresh acceptance or Audit result is asserted.

The retained raw log is `compiler.log`, SHA-256 `d7b9c86d9e0450998b5f3ece2b2082176ebec2521b5acf35dc36a542aab30e57`. It identifies the dependent compact-tube mismatch at line 110, positional use of an implicit readout argument at 132, trace-plane equality failure at 167, unavailable norm instance at 168, and transported-frame comparison failure at 177. Its unused-simp warnings are in the same failing trace-plane proof.

## Data-preserving repair

The original `Fr₀` was a whole frame record transported by a simplifier-generated `Eq.mpr`. Its matrix and frame projections therefore retained a dependent cast. That cast prevented the subsequent compact tube and physical frame clauses from being compared to their original supplied values.

The candidate constructs the local wrappers explicitly:

| Local wrapper | Literal retained data | Equality used only for proof fields |
|---|---|---|
| `Fr₀` | `Fr.frame`, `Fr.matrix` | `matrix_eq`; `matrix_smooth` is copied |
| `Tc₀` | `T.radius`, `T.tube`, `T.smoothReadout` | `physical_smooth`, `center_eq`, `exact_readout`, `center_deriv`, `readout_deriv_injective`, `lower_exact`, `upper_exact` |

All remaining compact-tube proof fields are copied from `T`. The transport equality is exactly the existing `sectionGaugePhysicalMap_reference W forward 0 u.map`. Tangent spaces have the same model fibre, so the original frame function is used directly. No new frame, compact tube, state space, weight or radius is selected. In particular, the raw compact-tube and radius obligations now use the original `hCompact` and `Q.radius_le_compact` directly.

The actual returned record still has literal `planes := planes`, `tube := Q.restrictedTube` and `rawTube := Q.restrictedTube`. The three exported projection theorems and their `rfl` proofs are byte-identical. The original full chord endpoints, boundary carriers, finite features, readout, tangent identities and all native fields are retained.

The readout smoothness field now supplies its already implicit parameter with `(T := T)`. The first-jet bound branch introduces only the canonical `NormedAddCommGroup (CobordismFixedBoundarySpatialJets Fibre Ambient)` by unfolding that alias and inferring the product instance. This is the exact recipe already compiled in ReferenceReadout. It adds no premise and does not change the metric/norm used there. A NormedSpace instance is not added because the failing norm-only witness does not require it.

## Checked source scope

The source prefix, imports, namespace, options, section variables and exact main definition statement are unchanged. All three following projection theorems, including complete statements and proof bodies, are unchanged. The same four public heads remain. Only the constructor body changes, so the prospective 15-origin/81-head/11-definition inventory remains intact; its one source hash must be rebound on integration.

Relevant accepted owner definitions are `CobordismFixedBoundaryAmbientFrame`, `CobordismFixedBoundaryCompactTube`, `cobordismFixedBoundaryTracePlanes`, `sectionGaugePhysicalMap_reference`, and `contDiff_certifiedReferenceFiniteReadout`. This candidate applies their existing definitions; it does not modify them or introduce any mathematical assumption.

The accompanying manifest binds the exact original/candidate/patch/log bytes. Independent static review is requested. Compiler success, elaborated signature identity, unused-section-variable acceptance and the final actual Audit remain pending the next controlled validation.
