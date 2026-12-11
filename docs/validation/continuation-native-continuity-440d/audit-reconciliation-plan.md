# Owned audit output reconciliation plan

Source inspected: Audit Git blob 966e32d2a22a747ec5b4f4ecb50114cbb088b780.
This note describes that source's existing checks and a lossless reconciliation of its output. It adds no acceptance policy and is not a successful audit result.

## Scope each execution separately

Retain the complete original log and identify the actual audit invocation within its executed build/fresh-driver context. Reconcile each complete marker batch separately, ending with its TOTAL row. Do not combine incremental and fresh output, cached/replayed output, command/source echoes, or two audit executions into one inventory. A successful incremental output alone is not a fresh audit result. Preserve raw marker JSON alongside any parsed representation.

## Marker schemas

All markers have prefix CONTINUATION_NATIVE_CONTINUITY_.

| Suffix | Exact JSON fields |
| --- | --- |
| PUBLIC | name, module, kind, level_parameters, type_fingerprint, type |
| CONTRACT | name, module, body_fingerprint, body |
| AXIOMS | name, module, kind, private, exported, required_public, type_fingerprint, axioms |
| ORIGIN | module, declarations, private, exported, required_public, required_theorems, required_definitions, required_inductives, distinct_axioms |
| TOTAL | modules, declarations, private, exported, required_public, required_theorems, required_definitions, required_inductives, allowed_axioms, distinct_axioms |

PUBLIC renders the complete elaborated type for every required head, including definitions. CONTRACT renders the definition body only for the 13 named contract definitions. AXIOMS is one row for every declaration whose actual module origin belongs to the eight owners, including private/generated names. There is no separate generated flag.

## Source-declared inventories

All owner names begin JainFirst.Unconditional.ContinuationNativeContinuity.

| Owner suffix | Required public | Theorems | Definitions |
| --- | ---: | ---: | ---: |
| Core | 1 | 1 | 0 |
| Interfaces | 7 | 1 | 6 |
| Families | 8 | 2 | 6 |
| Paper | 1 | 0 | 1 |
| EquationAdapter | 2 | 2 | 0 |
| RetainedAdapter | 2 | 2 | 0 |
| PaperAdapter | 2 | 2 | 0 |
| CoherentAdapter | 3 | 3 | 0 |
| Total | 26 | 13 | 13 |

The source requires zero required inductives. Match PUBLIC by the exact 26 (name, owner, kind) triples in required, not merely the above counts. Match CONTRACT by the exact contractDefinitions set, which here equals the 13 required definition heads. There must be eight ORIGIN rows for these owners and one completed TOTAL row per execution. Do not invent an expected number of actual AXIOMS declarations: derive it from the emitted inventory.

## Cross-row reconciliation

For every PUBLIC name, require its matching actual-origin AXIOMS row to have the same module, kind and exact type_fingerprint, with required_public true, exported true and private false. The set of AXIOMS names marked required_public must equal the required head set. Each CONTRACT name/module must match the corresponding PUBLIC definition row.

Use the actual module field, not a textual namespace-prefix test, for every AXIOMS row. The source finds owners through getModuleIdxFor?, so compiler-generated or private names outside the visible namespace prefix still belong to the audit. Preserve all such rows. Count globally unique declaration names and per-origin rows. Recompute each ORIGIN declarations/private/exported count directly from its rows; recompute required-kind counts from the declared inventory. Sum those counts across the eight origins and reconcile TOTAL. Treat private and exported as independently reported booleans; do not assume they are complementary.

The only allowed recursive axioms are propext, Classical.choice and Quot.sound. Reconcile each AXIOMS axioms array as a subset of this set, each ORIGIN distinct_axioms as the union for its rows, and TOTAL distinct_axioms as the union across origins. TOTAL allowed_axioms must match the source allowlist. No requirement says that every allowed axiom must actually appear.

## Lossless fingerprints and semantic inspection

type_fingerprint and body_fingerprint are Lean hash Expr values converted to Nat and printed as JSON integer literals. They can exceed 2^53. Parse originals with arbitrary-precision integers (for example Python json integers), or retain exact decimal token strings using a JSON-aware integer parser. Do not first use JavaScript JSON.parse on these numeric fields, and do not attempt to recover precision with BigInt after Number rounding. If an analysis JSON serializes them as decimal strings, label that representation explicitly and preserve the unmodified original records.

PUBLIC.type_fingerprint and AXIOMS.type_fingerprint are directly comparable for each required name. CONTRACT.body_fingerprint has no counterpart in PUBLIC or AXIOMS; compare it only with an independently bound expected compiled-body record for the same source and toolchain, if one exists. This Audit source hardcodes names/owners/kinds, not numeric expected type or body fingerprints. A decimal hash cannot be independently obtained by hashing the pretty-printed type/body text. No fixed numeric baseline should be invented.

Inspect the complete emitted theorem types and all 13 contract bodies against their source-declared contracts, including hypotheses, original-source/gauge data, regional conditions and conclusions. Fingerprints bind expression identity within the recorded compiler context; they do not replace semantic inspection, source/runtime identity binding, or successful execution of the existing fresh gate. The source itself rejects open required types/bodies, wrong kinds/origins, missing exports and ellipsis-truncated renderings before completing TOTAL.
