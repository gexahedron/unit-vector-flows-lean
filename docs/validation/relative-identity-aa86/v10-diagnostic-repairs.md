# Repair from the actual V10 ReferenceAdoption diagnostics

V10 tested source 8b58ed06 and completed with failure. All 64 dependency
targets and the complete non-owned boundary passed. Twelve owned modules
passed; ReferenceAdoption failed and its two consumers were blocked. No
full fresh build, Audit or runtime acceptance verification ran. The earlier
CertifiedIdentity, CertifiedMovingIdentity and ReferenceGeometry repairs now
have their actual warnings-as-errors incremental passes.

The new repair changes only the implementation of the reference constructor.
The local frame keeps the literal original frame and matrix. The local compact
tube keeps the literal original radius, tube and readout. Only their proof
fields use the existing whole-map identity. This avoids the data projections
of the former simplifier-produced dependent record casts. The original planes
and Q.restrictedTube assignments remain unchanged, including the three public
projection theorems proved by rfl.

The smooth-readout theorem receives its already implicit T argument by name.
The first-jet bound proof uses the exact canonical product norm instance for
SpatialJets already present in compiled ReferenceReadout. No alternative norm,
frame, tube, datum, weight, state space, operator or new witness is chosen.

The author packet preserves the original source, candidate, exact patch and
complete compiler log. The error placeholder printed by Lean in the failed
elaboration is diagnostic output, not an admitted declaration in the source.
The candidate has independent source review and still requires compilation.

The inventory changes only ReferenceAdoption's source hash. The fifteen
implementation origins, 81 public heads, eleven expanded definitions and
sixteen fresh roots remain required. Audit, runtime verifier, contribution,
common controllers, compiler configuration and limits remain unchanged. The
identity action stays Open pending full fresh, actual Audit and contract review.
