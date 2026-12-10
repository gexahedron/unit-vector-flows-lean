# Author-independent source review: inactive metadata-free DAG V1

Status: source/schema review passed; inactive and uncompiled. This is not proof acceptance, authorization to replace the active Audit, or evidence of a resource improvement.

## Exact review boundary

The reviewed V1 Audit is Git blob `a6d6131dc3a202e48b08ffbe59781f7e6468e320`, 38,394 UTF-8 bytes, SHA256 `5168729ebc21dc6e8fc8e8ce9909b48a363814b5ce200902985a341c91d7054f`. Its schema file has SHA256 `bea35e959de8744797bde1d39e51fbe566921e0ad702984ef1cfdd10a75bdbc0`; the review packet manifest has SHA256 `196eb55f63ecc0f8f011988c922b5ffddc6b69b0a80a3711dfd4bd31cd79e3ad`.

I independently compared the saved base Audit with the actual Git object at proof commit `4e224fb62480570f0f8e6fe581c974ee676ac762`. They are byte-identical at SHA256 `9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31`. I reviewed the full V1 helper and remaining Audit integration, checked the six inverse operations against those actual base bytes, and independently removed the helper region to inspect every remaining changed span. The inverse recovers the entire active base. The only V0-to-V1 change moves the completed-payload counter assignment from the nested monadic expression to its enclosing loop after successful serialization.

## Original Audit obligations are retained

The six implementation imports, six actual-origin scopes, twenty public head/name/kind entries, direct public/import-all checks, full-environment constant fold, private/generated inclusion, required-head owner/export/kind checks, duplicate/missing/empty-origin checks, recursive `collectAxioms` call for every originating declaration, and the exact whitelist `propext`, `Classical.choice`, `Quot.sound` are unchanged. The old six-origin and twenty-head guards and original summary counters remain. The existing preceding `stderrAsMessages false` command and uncaptured stderr emitter remain.

Only the required-type representation is replaced. A successful required head obtains its payload from the same `ConstantInfo` used by the AXIOMS record, with its actual `info.type` and ordered `info.levelParams`. The added payload-count guard requires one completed payload for every checked public head. Nonrequired declarations still receive their complete recursive-axiom record with a null required-type field. No theorem statement, proof premise, implementation source, selected witness, native chart, or geometric Fredholm hypothesis changes here.

## Literal representation and equality

The encoder and separate decoder preserve all three Name constructors, all six Level constructors, all nonmetadata Expr constructors, both literal variants, all four BinderInfo cases, binder names, the let `nondep` flag, ordered universe operands and constant universe lists, projection name/index, free/metavariable names, and exact strings. Natural values and IDs use canonical decimal JSON strings, so their value is not limited by an external floating-point JSON number representation.

The implementation uses raw constructors and `Expr.equal`, not definitional equality, alpha equivalence, a pretty-printer, a normalized universe expression, or a name-to-string reconstruction. I independently read the pinned Lean source at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`:

- `src/Lean/Expr.lean`, blob `fed5307e77dafbc437a79f6c9a5803495764c64a`: `ExprStructMap` keys use `Expr.equal`.
- `src/kernel/expr_eq_fn.cpp`, blob `13758f26ed448f9f246e8672d7ad32e7da32a983`: the structural comparator retains binder names/annotations, ordered expression fields, and the let nondependency flag; `lean_expr_equal` uses the strict comparator.
- `src/Lean/Level.lean`, blob `92ee15f08233fc420974e2cb1121fffac56baf17`, and `src/kernel/level.cpp`, blob `8a0dc80e691ff0e43b411b5824ae243d6975e8f1`: Level equality is literal structural equality, including ordered max/imax children.
- `src/Init/Prelude.lean`, blob `93cc20f0a801552ea7ca6ecfca2238c13ea48c5d`: Name constructors and equality distinguish numeric components, string components, and hierarchy.

The preserved value is the complete metadata-free kernel expression and its explicit universe-parameter list. Physical allocation/sharing and derived cached hash/data fields are not separately serialized; literal reconstruction regenerates those fields.

## Metadata exclusion is checked, not assumed

Every `Expr.mdata`, including empty metadata, is rejected. The preflight traverses children before certifying a subtree and inserts into its structural memo table only after that traversal succeeds. It checks the current constructor before consulting the certified cache. Consequently an uncertified subtree cannot acquire a successful metadata-free result from a previously visited but unfinished node. Encoder traversal and the explicit encoder/decoder metadata cases reject metadata again.

This is an additional acceptance gate. There is no claim that an imported declaration is metadata-free merely because it came from the kernel. If any actual required type contains metadata, this candidate must fail; silently dropping metadata or accepting a partial audit would require a new, unacceptable weakening.

## Schema and serialization readback

Node rows have exact schema/payload/table/id/value fields. Table IDs are sequential and local to their specified table and payload; references are decoded through the table prescribed by their field and must already exist. Exact constructor field sets, known tags, canonical naturals, table counts, payload and role are checked. The root also binds structural owner/declaration names and the original ordered universe-parameter list.

Each row is compressed once, parsed from that exact serialized string, decoded into separately constructed arrays, and then emitted using the same serialized string. The decoder has no access to the original expression maps or environment. The completed root descriptor is also serialized and parsed; the wrapper compares its decoded provenance and requires `Expr.equal decoded.expr original` before emitting DAG_ROOT or returning the descriptor to AXIOMS.

I independently read `src/Lean/Data/Json/Basic.lean` (blob `72a8a3069c7495306122dc16db118a8bfa033a58`) and `Parser.lean` (blob `a1c3a3f2c8ed32a548f69e2875b9d710fabef68e`). The parser explicitly rejects duplicate object keys before insertion and requires complete input. This supports the exact-field cardinality checks. I also checked the pinned StateRefT run/lift/state APIs in blob `5150269359a0a65aeede44f84d2e8b24709af089`; this is source feasibility, not an elaboration result.

## Remaining gates

No source-level semantic defect was found in this exact candidate. It remains inactive. A helper-only diagnostic can establish elaboration and behavior on its synthetic fixtures, but cannot establish metadata absence, exact roundtrips, completeness, or resource success for the twenty actual project types.

If subsequently selected, the exact reviewed source must pass the normal fresh project compilation and all original artifact/provenance checks. Independent acceptance must retain and reconstruct every DAG_NODE row, completed DAG_ROOT and matching AXIOMS descriptor, verify all counts and provenance, inspect the full reconstructed types against the original mathematical contract, and require the complete origin/axiom/global summary and successful Audit outputs. A root ID, claimed roundtrip flag, earlier completed payload, or truncated log is insufficient.

The representation may reduce repeated tree expansion, but it retains original expressions, maps and decoded expressions; no measured memory improvement or success under any budget is inferred. This V1 covers six origins and twenty heads only. The inactive seventh consumer's separate seven-origin/twenty-four-head audit, full packet constructor type and literal section-map body remain additional mandatory work. Active Audit 9746, the six-root manifest and the reviewed 10000-MiB controller were unchanged when inspected.

