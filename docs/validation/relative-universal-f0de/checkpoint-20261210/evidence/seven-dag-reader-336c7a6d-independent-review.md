# Independent source review: strict V2 evidence reader

Reviewed file: `integration-tools-v2-json-strict/read_dag_evidence_v2.py`, 37,434 bytes, SHA256 `336c7a6d505717e973311d6873b60e5474aeb390eec0d8116b0d1f69e902d91c`, Git blob `5d90fcc5ca958a5765536ea51bd7015134ee2114`.

Source review passed for representation and accounting only. The earlier a2f13dfe reader is superseded. No actual V2 compiler or full-Audit evidence is qualified by this review.

I read the full V1-to-V2 role/state/inventory delta and the subsequent JSON-echo correction. I independently applied the twenty-one inverse operations and recovered exact corrected V1 reader SHA256 `0714898fd4e3f4bfe18642b818b6f80c1fa68d9f89635df24960842ffe0ee432`. Literal ref/decode/add, JSON parsing, canonical natural parsing, exact fields, Name display guard and type-sensitive `same_json` helpers are byte-identical to that base.

The reader requires the exact source-prescribed seven owners and twenty-four required head/kind pairs, plus the exact packet constructor and sectionMap definition-body inventories. V1 schema is rejected. An expected role is bound to each payload; IDs 0–23 must be required types, 24 the constructor type and 25 the definition body. The strict phase chain binds owner, declaration, role, encoding/roundtrip/root and the appropriate AXIOMS, SUPPLEMENTAL_TYPE or DEFINITION_BODY record.

The supplemental records additionally require their original unique exhaustive AXIOMS row, matching actual owner/kind/public flags, and the exact expected constructor/definition identity. The body cannot replace the required sectionMap type; both roles are retained independently. Outer universe-parameter lists must match the descriptor's decoded ordered Names. The existing display guard permits only unambiguous ASCII string-component Names for this outer comparison; unsupported forms fail rather than being normalized, omitted or guessed.

All echoed descriptors use the exact same type-sensitive JSON comparison as corrected V1. I specifically reviewed both required_type and the shared supplemental type/body call sites. Boolean-to-number coercion cannot satisfy those bindings.

The terminal summary requires seven complete origins, all twenty-four required heads, one constructor payload, one body payload, twenty-six total completed payloads and exact role/phase counts. Private/generated originating rows and their recursive axiom lists remain included in the original inventory. The complete DAG tables and each role's record are preserved separately; reduced summaries are additional views.

The author's synthetic-check report expressly sets `proof_acceptance`, `compiler_acceptance` and `actual_audit_evidence` to false. Its invented minimal expressions can exercise parser/state rejection but cannot qualify the actual kernel types or body. I have not treated those synthetic checks as actual evidence.

No source-level defect remains identified in this exact reader. It still does not recompute Lean's environment, recheck the kernel, or establish the mathematical contract. Before final use, the genuine V2 log, exact Audit source, all twenty-six complete actual payloads, source/compiler/input/output receipts, exhaustive origins/axioms and the retained-witness/native-atlas/Fredholm boundary require independent acceptance.

