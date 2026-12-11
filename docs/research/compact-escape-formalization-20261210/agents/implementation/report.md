# Compact escape implementation and actual-origin audit — uncompiled drafts

The proposed files are under `proposed/`, ready for coordinator review and copying to their named canonical paths:

- `JainFirst/Analysis/CompactEscape.lean`: `9a17dbca6400fffdf6bb689d718d3f75a07dc48bed19b14cde99352a3d042e16`.
- `JainFirst/Analysis/CompactEscapeAudit.lean`: `d3d396c0f5da2bdea53835e409566efc3b46b8aab6cf4d529e46cac84afd88ae`.
- `ci/lean/contributions/compact-escape-20261210.json`: `000be44cd8526957d2d78747e152f777217194576817d4edc06365cd7b7c65b8`.

The manifest names exactly the required action `generic-topology--escape-from-unique-limits`, implementation root `JainFirst.Analysis.CompactEscape`, and audit root `JainFirst.Analysis.CompactEscapeAudit`. The actual Open action was saved verbatim as `original-action.json`. Its status remains Open at inspection. No canonical source, graph, acceptance, controller or manifest was written by this agent.

## Implementation contract

The primary head is `JainFirst.Analysis.CompactEscape.eventually_not_mem_compact_of_no_divergent_subsequence`. It uses exactly the original premise: for every `s : ℕ → Set.Ici (0 : ℝ)` with divergent real values, every strictly monotone `φ : ℕ → ℕ`, and every `x : X`, the sequence `c ∘ s ∘ φ` does not converge to x in X's given topology. Failure of escape selects s(n) >= n in one compact; the pinned `IsCompact.tendsto_subseq` produces φ and x. The proof invokes `hNo s hsTop φ hφ x` directly. It does not replace the supplied native subsequence contract by a newly selected map or uniform exclusion premise.

The second head, `JainFirst.Analysis.CompactEscape.exists_ray_bound_of_no_divergent_subsequence`, returns an actual nonnegative time bound for the same compact set. Both heads retain the original closed half-ray and same map. First countability suffices; continuity and Hausdorffness are not added. The generic result constructs no native geometry or proper map. Only two external Mathlib modules are imported; there are no Jain implementation dependencies.

The old `EscapeCompactDraft.lean` remains byte-identical at SHA256 `1e8e7c6a543b8d231bc7878f58f8e741761e78298be9a0102ba024abb0b4388a`.

## Audit coverage

The audit imports the implementation through both `public import` and `import all`, plus external `Lean`; it imports no in-house audit helper. Actual origin is obtained from `getModuleIdxFor?` and the module-name table. Every originating implementation declaration is included regardless of public/private/generated names. No prefix or visibility filter limits the scan.

Exactly the two named exported heads must be nonprivate theorems with one universe parameter. The audit independently elaborates each complete original type in a quoted proposition, substitutes the actual universe parameter with the audit's explicit u, and checks definitional equality. It rejects open/sorry types, incomplete type rendering and any extra exported implementation head. Full public types and every originating declaration's type, kind, privacy/export flags, recursive axioms and diagnostic fingerprint are emitted as machine-readable JSON.

All originating types and available bodies must be closed and free of sorry; new axioms, unsafe and partial declarations are rejected. `collectAxioms` recursively allows only `propext`, `Classical.choice`, and `Quot.sound`. Counts are computed from the actual inventory: total, private, exported, required public, auxiliary/nonrequired, and internal-name diagnostics. The auxiliary count includes every extra originating name; the internal-name classifier is not a coverage filter or a claim that arbitrary names can certify compiler provenance.

The audit's current-module meta machinery is reported separately. It supplies no implementation owner or required mathematical head and receives no mathematical credit. Later compiler-created audit helpers are explicitly not claimed as implementation coverage. A fresh audit root still needs the controller's actual output qualification.

Machine transcript prefixes are `COMPACT_ESCAPE_PUBLIC`, `COMPACT_ESCAPE_DECL`, `COMPACT_ESCAPE_SUMMARY`, `COMPACT_ESCAPE_AUDIT_LOCAL`, and `COMPACT_ESCAPE_AUDIT_SCOPE`. No guessed transcript or guessed declaration/axiom counts are asserted in this draft.

## Checks performed and remaining qualification

Twelve bounded textual checks passed in `inspection.json`, including exact imports/heads/subsequence clauses, manifest shape, no hole/axiom/unsafe source tokens, actual-origin scan structure, full-type guard structure and old-draft preservation. These are source checks, not Lean parsing or type checking. Exact inspected Mathlib/Lean API hashes and audit-template provenance are in `source-bindings.json`.

The implementation imports are identical to the earlier source-inspected 2693-module external closure with zero Jain/TauCeti modules. That earlier inventory found all source and old olean paths; it is retained by exact SHA. The audit adds only its own implementation and external Lean. Old artifact presence is diagnostic only and does not qualify lineage or freshness.

No Lean, build, provisioning, copying of caches, Git command, network or model/subagent consultation was used in this task. Neither module has been compiled or syntax checked, and the actual-origin audit has not run. The coordinator must pin the final source commit, qualify its compatible dependency baseline, compile the two fresh owned roots with the pinned controller, inspect the actual JSON rows/output inventory, and complete independent original-contract/evidence review before any action status changes.

Anticipated first-compile checks: the exact scoped-universe quotation and `Term.elabType`/`Meta.isDefEq` glue are new audit code, though their pinned APIs were inspected; the strict two-exported-head rule may expose genuine compiler auxiliary export behavior and must be reconciled from actual rows without dropping private/generated coverage; actual universe parameter names/counts, proof elaboration, and recursive axiom sets must be observed. The complete proof/type syntax and pretty-printer options remain uncompiled. Do not treat these source drafts as an audit pass.
