# Independent review of the V11 ReferenceAdoption repair

## Source-only decision

The frozen candidate is positively reviewed at source level. It preserves the original data and mathematical contract while replacing the concrete proof steps reported by V11. It is **uncompiled**; this review does not assert elaboration, full fresh, Audit or action acceptance.

| Binding | Identity |
| --- | --- |
| Base proof | `a14704f62ecdfda050ceb353c2e7cb522b1807fe` |
| Source | `JainFirst/Unconditional/RelativeIdentityRegularity/ReferenceAdoption.lean` |
| Original SHA256 | `6e92dc111c7b8ffc9a736f1fc7198c18b7a638c13212aba79c773bcb453098bf` |
| Candidate SHA256 | `aad301b3a4b15f5f5ebfab84e6c4bb3ab888e3ad15c5ab15a1fc483f283d7f25` |
| Candidate Git blob | `9ff6396c799bc5c481a6bd663c2d8cbf8791465a` |
| Patch SHA256 | `df6fc221f98b59bd5a0b1c1bd6a88f5a18622c5db3428eed053e0a95dc5f8948` |
| Final author manifest SHA256 | `c02952c13831032d660a2ce275792849f8fc6b13c813d6d6e93972860c762d95` |
| Final author README SHA256 | `36f9f35e9163aee6aef18c497ea5945d7b9633db022637c1c6b0908ee791f4ab` |

I independently matched the original with the published a14704f6 Git tree and checked every final manifest member's size, SHA256 and Git blob identity. The diagnostic copy is byte-identical to the complete authenticated V11 failure log: 8,195 bytes, SHA256 `a129d84991610aec3a59912091379f834a297e6244f1092af8051dfd28a773ba`, from run 48507908824, attempt 1, job 149018399842.

## Exact preservation checks

The complete import/options/section-variable prefix and explicit constructor statement are unchanged. All three subsequent projection theorem statements and their `rfl` proofs are byte-identical. The same four public heads remain.

The entire local compact-tube record `Tc₀` is byte-identical. The candidate still assigns literal `Fr.frame`, `Fr.matrix`, `T.radius`, `T.tube` and `T.smoothReadout`. The final record's planes, tube and raw tube retain the same original assignments, including `Q.restrictedTube`. There is no added choice, external premise, import, resource limit, transparency setting, linter suppression or admitted proof.

The prospective contribution remains 15 implementation origins, 81 public heads, 11 expanded definitions and 16 fresh roots. This is a change to one existing definition body and its source hash, not a change to that definition's public contract.

## Review of the changed proof routes

The matrix proof evaluates the existing full-map identity at q to obtain equality from the identity-gauged point to the original point. Its `congrArg` acts on the explicitly homogeneous function from the target manifold to the ambient vector space, using the existing derivative as `Fibre →L[ℝ] Ambient` and the original frame vector. Reversing that equality and composing with `Fr.matrix_eq` has the correct orientation. No new derivative or operator premise is supplied.

The local trace-plane lemma quantifies a fresh map v together with an actual equality v = u.map. Equality induction removes v before the planes are compared; the lower and upper membership proofs then have the original propositions and are proof-irrelevant. This uses the given gauge identity inside the constructor, without adding a compatibility hypothesis to its interface.

For the first-jet bound, the explicit target is the original physical-feature function with the literal original matrix. The map identity rewrites its reference centre to u.map, after which the existing certified bound is used directly. I checked the physical-feature and bound declarations: they express this same finite-feature function. The canonical product norm is preserved; changing `letI` to the anonymous `let` follows the actual proposition-level style diagnostic without changing the instance type or body.

For the centre-frame equality, the explicit E-valued target contains exactly the original tube-frame expression with the narrowed-ball proof. NativeRadius.shrink retains that original tube_frame with the same inclusion proof, and the frame wrapper's data field is still the original frame. The existing `C.centreFrame` supplies the resulting equality directly.

These are mathematically faithful proof transports. The controlled compiler must still verify their exact elaboration under the pinned instance and transparency rules, including the fresh-map lemma and homogeneous type annotations. All existing warnings-as-errors, full fresh, exhaustive Audit, runtime and independent original-contract gates remain necessary.

No active source, helper, manuscript or blueprint status was changed by this independent review. The original action remains Open.
