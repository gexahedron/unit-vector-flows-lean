# Original disc-face physical equation

This contribution completes the pointwise-equation implication for the original
disc correction maps. Exactly one blueprint action changes from Open to
**Conditional**: `face-pregluing--disc-coherent-physical-equation`.

The original statement, assumptions and three prerequisite arrows are unchanged.
The two remaining construction inputs are the original coherent correction family
and closed-strip smooth recovery of its literal physical maps. The
physical-coefficients prerequisite is already proved. This contribution does not
assert existence of that correction family or a proof of the complete Jain
conjecture.

## Mathematical result

For the supplied coherent correction family, every face of its complete original
carrier and every `0 < ε ≤ ε_C`, the same tube map of the same measured zero
satisfies the original Hamiltonian-perturbed Cauchy–Riemann equation at every point
of the open strip. In the paper's convention this is

\[
\partial_s g_\varepsilon
  + J\bigl(\partial_t g_\varepsilon-X_H(g_\varepsilon)\bigr)=0.
\]

The ordinary theorem covers every stage, including the empty stage. It derives
coordinate smoothness from the given physical-map smoothness through the actual
tube inverse. It retains the full zeroth coefficient, including the potentially
nonzero preglue residual, converts the same weighted weak zero to a classical
equation, and applies the original frame identity. No physical equation or native
`Strip` membership is supplied as a premise.

The local-S case reuses the established
`RetainedJointOriginalDiscW.actual_trine_measured_zero_regular`. The family
consumers keep the supplied `W`, datum, weight, nodes, state family, full endpoints
and original scale range. No geometric witness is reselected, and no uniform
inverse bound is asserted.

The independent source and actual-type review found no discrepancy requiring a
manuscript amendment for this implication. See
[the complete current review](source-review-current.md) and
[the original-contract acceptance](contract-acceptance.json). The original action
record and the historical initial review remain in
[`docs/validation/disc-physical-equation-1da18`](../../../docs/validation/disc-physical-equation-1da18).

## Proof sources

The checked mathematical source commit is
[`5f1978d14fd9caef9506e1492b15a154604e0185`](https://github.com/gexahedron/unit-vector-flows-lean/commit/5f1978d14fd9caef9506e1492b15a154604e0185).

| Source | Contribution |
| --- | --- |
| [OrdinaryGeometry.lean](../../../JainFirst/Unconditional/DiscPhysicalEquation/OrdinaryGeometry.lean) | Actual coefficient domain, coordinate smoothness from the physical map, smooth background jets, and the full coefficient identity. |
| [OrdinaryNative.lean](../../../JainFirst/Unconditional/DiscPhysicalEquation/OrdinaryNative.lean) | The weighted weak zero implies the pointwise physical equation in the same tube and frame. |
| [Ordinary.lean](../../../JainFirst/Unconditional/DiscPhysicalEquation/Ordinary.lean) | The literal original measured/native adapter for every ordinary stage. |
| [Trine.lean](../../../JainFirst/Unconditional/DiscPhysicalEquation/Trine.lean) | The original local-S equation, credited to the existing regularity theorem. |
| [Consumer.lean](../../../JainFirst/Unconditional/DiscPhysicalEquation/Consumer.lean) | The same-family, all-face, all-admissible-scale conclusions and an explicit empty-stage specialization. |
| [Audit.lean](../../../JainFirst/Unconditional/DiscPhysicalEquation/Audit.lean) | Exhaustive actual-origin axiom checks and exact complete public-type evidence. |

The unchanged credited local-S implementation is also a fresh root in the
[single-action contribution manifest](../../../ci/lean/contributions/disc-physical-equation-20261209-1da18.json).

## Accepted execution and independent review

| Check | Accepted evidence |
| --- | --- |
| Original compiler run | [48289869307, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48289869307), job `148257613448`, producer controller `33186ea158397852b0c0f7de5123300bf8104abc`. |
| Fresh checks | Seven fresh roots with warnings as errors, stable recorded inputs, and 42 original output companions. |
| Exhaustive audit | Six mathematical origins, 75 declarations including 59 private declarations, and 11 required exported theorems. Recursive axioms are limited to `propext`, `Classical.choice` and `Quot.sound`. |
| Complete types | Eleven exact expression DAGs, with strict Lean roundtrips and independent structural and mathematical review. No pretty-printer placeholder is accepted. |
| Independent receiver | [48293923493, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48293923493), job `148268220746`, controller `9bc02569c6a17792d9448f60cb7e588740bb2706`. |
| Original input evidence | 282 recorded imported input paths and their 282 original bodies checked in the complete original checkpoint. |
| Source boundary | 2,437 immutable project modules and the pinned compiler, configuration, helper and contribution files. Imported caches supply dependency progress; no second compiler replay of those dependencies is claimed. |

[verification.json](verification.json) records the executable result.
[independent-final-packet-review.json](independent-final-packet-review.json) records
the independent inspection of the received original evidence and its equality
with the actual theorem types. Only the separately bound
[contract-acceptance.json](contract-acceptance.json) grants the mathematical
Conditional application.

The initial pretty-printer attempts remain failed historical attempts. The final
Audit preserves exact name, universe and expression constructors, binder names
and kinds, let flags, literals and projections in a lossless DAG; it reparses the
serialized graph and requires strict `Expr.equal` with the original elaborated
type. The independent receiver validates the actual closed graphs and binds their
hashes to the original fresh compiler log and immutable Audit source.

## Permanent evidence and restoration

The exact original successful reception artifact has **22,187,361 bytes**, SHA256
`27f8389f3d8dc2cad933deb24bf1db534e9451866be3241d916dc15093d04f44`.
It is preserved without changing a byte as three consecutive binary parts in
`original-reception.zip.parts/`. Their order, sizes and hashes are pinned by
[archive-manifest.json](archive-manifest.json). The split is only a transport
representation of the same ZIP.

The archive contains all 2,518 original received files: the verification record,
2,517 retained bindings, all 42 fresh compiler outputs, raw logs and receipts,
complete types, immutable source bodies, inventories and provider records. Key
text records are also checked in separately for convenient review. The
restoration helper verifies the full original ZIP and all received hashes before
materializing missing files; it rejects conflicting existing bytes and unsafe
paths. It can read the parts directly and does not create acceptance records.

```bash
python3 tools/lean/disc_physical_equation_restore_evidence_1da18.py \
  --manifest blueprint/evidence/disc-physical-equation-1da18/archive-manifest.json \
  --manifest-sha256 cd09335fd63112d7f51b527308772c934ba012654b47ed5925ef318d256932eb
```

Add `--check-only` to verify without writing. See
[restore-evidence-validation.json](restore-evidence-validation.json) for the actual
parts-only restoration, idempotence check and focused rejection tests.

The large original **producer** checkpoint is a distinct artifact:
`16277987292`, 3,617,195,038 bytes, SHA256
`4b5f72d4804c397e6cecc06f5a40bd5ccac6c5f3e8ec1d88c79349efd4a2abd2`.
The pinned hosted receiver streamed and verified that complete original archive,
including the original imported bodies. Bulk caches and those imported-body
copies are not republished wholesale in this small packet; their original
provider artifact is subject to GitHub retention. The permanent packet retains
the exact original inventory, provider identity and verification boundary.

## Blueprint publication

[publication.json](publication.json) binds the accepted target-only update to the
exact metadata base and the unchanged blueprint builder.
[publication-independent-review.json](publication-independent-review.json)
independently checks the actual resulting files.

The originally reviewed generated HTML was not uploaded before the workspace
went offline. Its original expected hash remains recorded in those immutable
reports; the unavailable generation timestamp is not invented. The current
`blueprint/index.html` is a separately reviewed display-only reconstruction.
[render-recovery.json](render-recovery.json) and
[render-recovery-independent-review.json](render-recovery-independent-review.json)
supersede only that display-file binding. They bind the same accepted target,
source fingerprints, complete diagram, peer payloads and references, with a new
truthful generation timestamp. No additional compiler run or publisher execution
is claimed. All original mathematical, build and acceptance records are unchanged.

The resulting graph has **606 Formalized / 177 Open / 8 Conditional** actions,
with **791 nodes and 2,340 arrows**. Every peer action and existing fingerprint is
preserved. The latest frozen files, every peer SVG node and arrow, the target's
geometry, and the archive/bundled pages remain unchanged. No refreeze or relayout
was performed. The separately owned correction-existence and smooth-recovery
actions remain open.
