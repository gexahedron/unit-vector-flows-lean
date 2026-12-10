# Actual V11 ReferenceAdoption transport repair

**Uncompiled candidate.** Base source `a14704f62ecdfda050ceb353c2e7cb522b1807fe`; no active checkout, ref, import, option, public statement or mathematical assumption has been changed.

## Actual diagnostic binding

V11 run `48507908824` passed all 64 dependency targets and the complete non-owned boundary. Twelve owned incremental modules passed, ReferenceAdoption failed and two descendants remained blocked. No strict fresh cohort or Audit acceptance is asserted.

The exact retained log is `compiler.log`, 8,195 bytes, SHA-256 `a129d84991610aec3a59912091379f834a297e6244f1092af8051dfd28a773ba`. It reports failed matrix-basepoint simplification at 105, an implicit-transparency failure in the trace-plane simplifier at 198, the proposition-level letI style warning at 199, first-jet-bound comparison at 204, centre-frame projection comparison at 211 and a remaining constructor goal.

The literal data fields from the previous repair did elaborate. The failing steps attempt to simplify dependent tangent-space arguments, opaque derivative expressions or local frame projections. The candidate keeps those original data fields and replaces only the failed proof routes.

## Exact repairs

| Obligation | Candidate proof |
|---|---|
| Ambient matrix at the reference basepoint | Obtain pointwise equality by evaluating `sectionGaugePhysicalMap_reference` at q. Apply `congrArg` to the explicitly homogeneous function from Target to Ambient given by the derivative `Fibre →L[ℝ] Ambient` on the original frame vector. Compose its reverse equality with `Fr.matrix_eq`. |
| Trace planes | Prove a local statement for a fresh map v with v=u.map, substitute that map, then close by reflexivity and proof irrelevance for the two boundary-membership witnesses. Apply it to the exact reference-gauge equality. This avoids simplifier traversal of the dependent frame argument. |
| First-jet bound | Change the goal to the original physical-feature function with the reference map and literal Fr.matrix, rewrite only the reference-map identity, then apply the already proved bound. No simplification inside fderivWithin is requested. |
| Centre frame | Change the goal to the explicit original tube_frame and Fr.frame equality in Fibre, using the unchanged narrowed-ball inclusion proof. Apply C.centreFrame directly. |
| Local canonical norm instance | Replace letI by the ordinary anonymous let required by the actual proposition-proof style diagnostic. The instance type and body are unchanged. |

The matrix transport orientation is original matrix = derivative at u.map = derivative at the reference physical map. No operator or surjectivity premise is assumed. The local planes equality is proved inside the constructor from an actual map equality; it is not a new external compatibility condition.

## Preserved source and mathematics

The entire source prefix, including imports, options, section variables and the main definition statement, is byte-identical. The complete Tc₀ record is byte-identical. In particular, Fr₀ still uses literal Fr.frame/Fr.matrix, Tc₀ uses literal T.radius/T.tube/T.smoothReadout, and the returned planes, tube and rawTube remain the original planes and Q.restrictedTube. No weight, radius, member, chord, map, completion, frame or readout is reselected.

All three following projection theorems, including their statements and rfl proofs, are byte-identical. The same four public heads remain, with the prospective total scope unchanged at 15 origins /81 heads /11 expanded definitions /16 strict roots. Only this one constructor body and its source hash need rebinding if the repair is integrated.

Root has reviewed the exact candidate positively at source level; independent cross-review is requested against these frozen bytes. The source-level checks do not assert successful elaboration. The next controlled compiler run must still confirm the local equality-induction proof, homogeneous model conversions, remaining instance elaboration, all lint gates and the downstream selected capstone. No heartbeat or transparency setting is changed, and no linter is disabled.

Do not rebind publication or acceptance metadata from this candidate alone. Actual compiler and exhaustive Audit acceptance remain pending.
