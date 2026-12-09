# Independent review: exact native-convergence consumer

Reviewer: `claims_audit`, 9 December 2026. The reviewer did not author `Consumer` or `FamilyConsumers`; the strip-lift prerequisites were authored by this reviewer and independently reviewed by `paper_audit`. This is a source-contract and mathematical assembly review, not current-source kernel or recursive axiom acceptance.

## Exact targets

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/NativeLimitUniqueness/Consumer.lean` | `f06ce93a3341d50297cac920e303e96090811a83e74ffd403dd29e3d9b20d43e` |
| `JainFirst/Unconditional/NativeLimitUniqueness/FamilyConsumers.lean` | `47eef703bea6114f9652212bb301536b483848112f195245a2c1e30c0bc1c336` |

## Comparison with the original consumer

The published `Gluing.nativeConv` in `Gluing/CollarAcceptance.lean` existentially chooses an original configuration sequence `u`, requires each original `moduliPoint (u n)` to equal the supplied one-dimensional moduli point, and asks for original `FullConverges` to the assigned `toFull` building. The fourth conjunct of `Gluing.FibreConvergence` universally quantifies one such moduli sequence and two points of the original class-stratified stable compactification, then requires those points to agree when both native convergence statements hold.

`Consumer.nativeConv_unique` has exactly that uniqueness shape for the unary assembled assignment. It opens both independent existential witnesses, `u` and `u'`. Their equality at each original quotient point is proved by `(hu n).trans (hu' n).symm`. It does not assert literal equality of the configurations, does not choose a new common representative of the moduli sequence, and does not assume general source invariance of `FullConverges`.

The premise fed to `assembled_unary_fullConverges_unique_lifts` is precisely this pointwise quotient equality. Its four outer stable-carrier cases use interior equality, the two ordered interior/face exclusions, and face equality. The face equality theorem explicitly separates the two strip cases, the two strip/disc orders, and the disc/disc case. Reversing the supplied lifts also reverses the equality premise using symmetry. Thus both convergence witnesses are compared throughout, with the original complete endpoint chords and original class `B` retained.

For disc/disc comparison, the stationary-face data yields the original complete input/output chord equality before the endpoint substitution. This is obtained from the supplied face, not a fresh hypothesis. The final identification is of the original stationary-bubble faces and hence of the original sum/subtype carrier. No assertion of Hausdorffness for all possible full-building representatives is introduced.

## Closed family contracts

`UnaryNativeLimitUniqueness` introduces carrier nonemptiness from the first actual moduli point in the supplied sequence. `unary_nativeConv_uniqueness` supplies the same witness locally. Hence the closed family statements do not add a separate `Nonempty (FullBuilding ...)` premise. Direct convenience wrappers accept that instance because their literal `nativeConv`/`toFull` expressions already use it; the closed contracts are the substantive statements without that extra premise.

`stage_nativeConv_uniqueness` discharges the compact-mass reading from the accepted ordinary family, the symplectic and embedding/immersion data from the actual sphere product, the two-point charts from the same target, the marked-disc/native stability data from the original stage, and the exact area identity from the accepted stage area theorem. The labels are the literal distinct `none` and `some s`; this remains valid at the empty stage. `base_nativeConv_uniqueness` is that exact empty-stage specialization. The trine theorem uses the actual retained trine datum and its corresponding compact-mass, symplectic, immersion, chart, stability and area theorems with the literal distinct Boolean labels.

No analytic uniqueness input, extraction input, source-translation premise or common-lift premise remains in the displayed family conclusions. These theorems close only the uniqueness conjunct; they do not claim the other `FibreConvergence` conjuncts, gluing acceptance, or the full conjecture.

## Verdict and verification boundary

The earlier mismatch between a same-configuration action theorem and a different-lift native consumer is addressed in these source statements by a concrete physical source-translation bridge. No manuscript correction is indicated. Complete exact-source Lean checking and the exhaustive actual-origin/axiom audit are still required before accepting this consumer bridge. Successful strict checks of the physical components alone do not certify these heavy native consumer modules.

## Section-hypothesis retention

The reviewer inspected the subsequent include-only correction in `Consumer`: each theorem explicitly retains its intended proof-only section hypotheses, including the area identity only on the disc/disc and assembled uniqueness statements. This prevents Lean from omitting hypotheses used only in proof bodies. Original parameter order and proof bodies remain unchanged, and the closed family theorem statements and proofs are unchanged. The only `FamilyConsumers` edit is documentation of the independently verified endpoint dictionary. The hashes above and the JSON dependency hashes have been refreshed.
