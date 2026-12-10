# Uniform cylindrical continuation energy

Claim [#228](https://github.com/gexahedron/unit-vector-flows-lean/issues/228); contribution [PR #229](https://github.com/gexahedron/unit-vector-flows-lean/pull/229).

## Accepted mathematical result

The original action, statement, assumptions and five prerequisites are preserved in [original-action.json](original-action.json). The accepted proof constructs one nonnegative constant with

$$E(u)\leq 2\pi\ell(u)+C$$

for both original selected one-way continuation directions and both relative round-trip orders, every complete ordered endpoint pair, every nonnegative neck length, and every auxiliary parameter in each prechosen closed ball. The actual strip, datum, selected families, caps and collared class are unchanged. The degree is literally the sum of the original `movingEvaluation` of that same `actualCollaredClass`.

The constant may depend on the fixed graph, proper edge stage, window, retained data, selected members and ball radii. No bound uniform over the entire unbounded auxiliary parameter space is claimed. No energy bound, finiteness of solutions, regularity, fixed-index assumption or supplied reference strip is introduced.

The proof first recovers the physical full-strip area from the actual Floer equation and exhausting cap windows. The original cap corrections tend to zero; the geometric collar needs only a uniform lower bound. The fixed-end area/degree identity absorbs the sewing defect in a constant chosen across the complete parameter-and-neck carrier. An empty endpoint fibre is vacuous; otherwise the proof selects one reference over that entire fibre. Finiteness of the complete endpoint carriers then gives a common constant, and the final theorem combines the two directions and two round-trip orders.

The final public theorem is `JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_selected_cylindrical_continuation_energy_bound` in [Paper.lean](../../../JainFirst/Unconditional/CylindricalContinuationEnergy/Paper.lean). Seven implementation modules and one exhaustive audit root are owned by this contribution.

## Actual compiler and independent acceptance

The accepted source is [`a28a9a0d9208e82a3b438a48ca3500458aa3a452`](https://github.com/gexahedron/unit-vector-flows-lean/commit/a28a9a0d9208e82a3b438a48ca3500458aa3a452). [Producer run 48502473923, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48502473923) completed successfully. All eight roots passed fresh strict compilation with `warningAsError=true`; the original evidence includes 48 fresh owned compiled companions. The existing Lean 4.36 dependency cache was reused. This is a scoped eight-root check, not a fresh whole-project build.

The original provider archive is preserved byte-for-byte as [run-48502473923/original.zip](run-48502473923/original.zip), 8,157,898 bytes, SHA-256 `0b11a3368b2038845c3313163f463ea58a64ba904ff823d52af72e4571699411`. Its provider authentication, executed verification and source inventory are retained beside it. The [verification report](run-48502473923/verification-report.json) is tied to the unchanged [verifier](verify_evidence.py) and [audit extractor](extract_audit_review.py).

The [complete original-contract acceptance](actual-full-contract-acceptance-a28.json) joins independent review of all 244 originating declarations: 35 exported and 209 private. It covers all 244 complete elaborated types, all 213 definition bodies and all 17 required public heads. The private definitions are generated notation parsers, macros and unexpanders; every quotation and template was inspected. Recursive axioms are exactly `propext`, `Classical.choice` and `Quot.sound`, with no `sorryAx` or new implementation axiom. Detailed [exported-contract](actual-exported-contract-review-a28.json) and [generated-definition](run-48502473923/generated-definition-review.json) reviews are preserved with the complete extracted audit data.

The three earlier failed candidates and their original archives, diagnoses and verifier rejections remain in the `failed-*` directories. The accepted repairs correct namespaces, quotation binder spelling and unreachable tactic tails; they do not weaken theorem contracts. Earlier progress and source-review documents retain their historical dates and do not supersede the actual acceptance above.

## Integration and manuscript conventions

The [current input-preservation review](integration-input-review-extension-4dd1228.json) verifies all 10,802 existing accepted proof inputs against main commit `4dd1228086df80016978474e1fbf9650dcb23a5b`, retaining all later peer source additions. The common compiler and gate tools are unchanged. An upstream standard-CI donor-restore addition is preserved and explicitly recorded; its guard applies only to two other PR branches. The energy producer workflow and contribution manifest remain the accepted originals.

The blueprint integration changes this one action from Open to Formalized and preserves its statement, assumptions, all five arrows, every other action, and the frozen geometry. The normal blueprint builder and independent generated-output review provide separate integration evidence. This proves the energy action; the fixed-index, regularity, compactification, gluing and complete Jain theorem obligations retain their separate status.

The manuscript now explicitly translates its convention `i_X_H omega = -dH` to the formal library's `i_X_K omega = dK` by `K = -H`. This preserves the actual Hamiltonian vector field and Floer equation. Formal `input` and `output` name the positive and negative ends, respectively. The [paper and reading-location review](manuscript-reference-review-d855-convention.json) checks the rebuilt 54-page manuscript and all 88 active reading locations; [paper-rebase-d855](paper-rebase-d855/) retains the exact source, PDF and three successful build logs.
