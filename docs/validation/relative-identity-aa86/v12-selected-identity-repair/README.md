# V12 SelectedIdentityAdoption repair candidate

This is a source-only candidate against proof commit
`2c4efc30e1ae9765bc23910c353b79ac030068a8`. It has not been compiled and does
not establish action or Audit acceptance. No active checkout, proof ref,
helper ref, inventory, blueprint record, or paper file is changed.

## Actual diagnostic binding

The preserved `compiler.log` is the authenticated V12 owned-14 log,
6,779 bytes, SHA256
`5f8cb7b245503a7130baa160de76de9579039218902877f633a501b4806c1ac8`.
The run passed ReferenceAdoption and reached this module: 13 owned passes,
one failure here, and the final MovingSelectedAttachment root blocked.

The log reports a density-function mismatch at line 251, the resulting
failed registration of zeroNeckOrdinaryStrip at line 225, a downstream
v.map/u₀.map frame mismatch at line 256, and two profile-transport
mismatches at lines 366 and 379. The final frame mismatch is treated as a
possible cascade; its proof is left untouched until the strip definition
can be checked successfully.

## Exact changes

1. In zeroNeckOrdinaryStrip.finiteEnergy, form the whole density-function
   equality by `funext (identity_density Datum u₀.map)`. Rewrite only the
   translated datum in u₀.finiteEnergy, then rewrite the entire integrand
   with that equality. The region is explicitly Floer.openStrip and the
   original map, datum, measure, and energy predicate are preserved.
2. Inside exists_startingProfileRegular, introduce a proof-local
   implication transporting the complete existential regularity packet
   between two equal smooth profiles. `subst g` makes the profiles
   literally the same; proof irrelevance identifies the smoothness proofs.
   Apply this implication to the already proved profile equalities and
   the exact existing incoming/outgoing hOriginal witnesses. Their original
   radii, limits, S.inSelect/S.outSelect, parameters, weight, full-chord
   quantifiers, and edge-not-in-stage restriction are unchanged.

No public declaration is added or removed. The two modified public
signatures are byte-identical to the original. All imports/options and all
other declarations, including zeroChosen's entire definition and proof,
are unchanged. The candidate introduces no new selected member, chart,
certificate, hypothesis, or axiom.

The equality-induction transport and the density rewrite still require an
actual compiler rerun. The unchanged zeroChosen call must then be checked
with the successfully registered same-map strip definition; there is no
claim that the prior cascade is already resolved.

## Packet

`original/` preserves the exact source2c4 file. `candidate/` holds the one
replacement file. `repair.patch` is a unified diff. `manifest.json` binds
these files, the raw compiler log, and this note by SHA256 and Git-blob ID.
