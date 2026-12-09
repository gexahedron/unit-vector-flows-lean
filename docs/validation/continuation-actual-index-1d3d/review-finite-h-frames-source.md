# Independent source review: finite-H copied ends and analytic loop

Reviewer: `/root/paper_gap_review`; implementation owned by `/root`.

Status: **PASS for mathematical source contract at the hashes below.** This is a source review only, not a Lean acceptance record, cache receipt, or original-action closure certificate.

## Exact source snapshot

| Source | SHA256 |
| --- | --- |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHEndFrames.lean` | `10c5be0416b73bd9cde6bd2efdebcc5f7be356eff05faeb1e748c2d87b150c25` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHRoundReadback.lean` | `48207c25e8dfa0204cb19d9e026ba5e655332c27f9ca9fab1ec346fe21da33aa` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHPhysicalFrame.lean` | `dda29f78f497ca372f64273bde25f67307962031d8647cdb9984de0c8b39d525` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHPairedRoundEnds.lean` | `470a6da819b3efad3af72a2eca3fa44a04d909c5c2acc4f36ab6563a5390d6d3` |
| `JainFirst/Unconditional/ContinuationActualIndexAttachment/FiniteHAnalyticLoop.lean` | `d2f3d4b3857bb67f445c150494278a73f79e0ce991ba94f8927f65d8802950f0` |

## Mathematical checks

- The inverse-tapered center may vary in its planar coordinate along a stationary physical end. `FiniteHEndFrames` freezes only the sphere coordinates and their certified rotations; constancy of the raw complex frame follows because the planar complex coordinate derivative does not depend on the planar base point. No false constancy of the whole inverse map is asserted.
- `FiniteHRoundReadback` reads the exact selected rotation matrix into the same physical frame using the injective derivative of the ambient inclusion. Its area-form identity and planar-shear commutation concern this unchanged frame.
- `finiteHPhysicalVerticalFrame` differentiates the original absolute target gauge and composes it with the original inverse-center frame. Its application theorem is a literal derivative readback. A missing namespace-open issue in the first source draft was reported to the parent for correction; it does not change the mathematical contract.
- `FiniteHPairedRoundEnds` allows independent necks. The only clock identification is at the two true endpoint faces, where compact clock values agree. The entire copied endpoint maps identify the two physical tangent spaces. Their exact raw frame change maps both endpoint trace planes and commutes with the retained shear.
- The paired Euclidean normal form is an internal coordinate comparison. The common compatible form, complex readouts and endpoint unitaries are derived from the exact selected frames; the native operators and original weight are not replaced in the theorem statement.
- `FiniteHAnalyticLoop` accepts independently derived normalized packets and actual normalized endpoint tangent readbacks. It constructs the loop, restores the original raw trace frames and proves that its degree is the difference of the original weighted indices. No analytic-loop/index-difference equality is supplied as a premise.

## Limits

The loop theorem still requires normalized packets and endpoint tangent readbacks. The selected local-chart producer now derives those from the original packet. These helper files do not themselves identify the numerical degree with the original collared class; the native-phase and prism consumers perform that separate geometric comparison. Compiler acceptance remains pending.
