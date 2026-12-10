# Inactive metadata-free DAG Audit fallback

This is a prepared source-only alternative if the separately reviewed resource-only trial cannot complete the existing raw-expression Audit. It is **inactive and uncompiled**. It changes no active proof source, branch, manifest, common controller, compiler setting or blueprint status.

## Exact candidate and baseline

- Candidate file: `Audit.lean`, 38,394 UTF-8 bytes.
- Candidate SHA256: `5168729ebc21dc6e8fc8e8ce9909b48a363814b5ce200902985a341c91d7054f`.
- Immutable candidate Git blob: `a6d6131dc3a202e48b08ffbe59781f7e6468e320`; fetched readback equals the original local bytes.
- Baseline Audit SHA256: `9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31`.
- Compiler/API sources: Lean v4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.
- Scope: the original **six implementation origins and twenty required public heads**. The inactive seven-origin/24-head candidate and its constructor/body obligations remain separate and untouched. This file cannot replace a future seven-origin Audit without a separate exact extension and review.

The original 4e224 run passed all six implementation modules and failed in Audit after emitting `kernel_type` for `JainFirst.Pairwise.NativeRelativeContinuationUniversal.moving_section_surjective_of_fredholm`. The completed raw log has SHA256 `4d9254da9c99c2cf7c20f90e3c42072b2dfb625998c4d28f26c5af50017a9723`; the strict receipt records `-M6000`, exit -6, stable inputs and no Audit outputs. This localizes the failure to required-type processing, without distinguishing raw repr construction, indentation removal, pretty rendering, JSON allocation or emission inside that phase. No successful Audit follows from the sixteen earlier required-type payloads.

## What this source changes

The old complete raw-repr string becomes a versioned, reconstructible expression DAG. All original inventory and proof-audit guards remain. The exact source change is recorded in `inverse-operations.json`: reversing its six operations recovers the entire baseline byte-for-byte. `source-proof.json` identifies each change and every preserved guard; `schema.json` specifies the complete protocol and the unchanged twenty heads.

The original `required_type` JSON field is now a completed DAG root descriptor for a required head, and remains null for every other declaration. Its full payload consists of all associated `DAG_NODE` rows plus its `DAG_ROOT` row. This is an explicit format change. A root ID, hash, descriptor or roundtrip flag alone is not a complete type.

The final existing summary gains the schema identifier and completed payload count. An added guard requires that count to equal the already-checked public-head count. The original six-origin and twenty-head guards, all actual-origin/private/generated inventory, direct public/import-all checks, public visibility/kind checks, recursive axiom checks and allowed three-axiom set are unchanged.

## Complete wire values

Each payload has four independent zero-based ID tables. IDs and all natural-number values are canonical decimal JSON strings; unbounded values do not pass through floating point. Strings retain their exact contents through JSON encoding. Node IDs must be the next unused table index; references must already exist in the indicated table.

| Table | Exact preserved values |
| --- | --- |
| string | Exact Lean String |
| name | anonymous; str(parent, string); num(parent, Nat) |
| level | zero; succ; ordered max; ordered imax; param(Name); mvar(LMVarId.name) |
| expr | bvar; fvar(FVarId.name); mvar(MVarId.name); sort; const with ordered universe arguments; app; lam; forallE; letE; both literal variants; proj |

The expression encoder and child traversal explicitly match all twelve Expr constructors. Eleven are accepted; the literal constructor has two wire tags, natVal and strVal. Every metadata constructor fails, including an empty map.

The four BinderInfo values are default, implicit, strictImplicit and instImplicit. Binder names and annotations, let nondep, numeric versus textual Name components, projection type name/index, de Bruijn indices and max/imax operand order are retained. Literal constructors reconstruct the values; there is no normalization, unfolding, annotation stripping or pretty-printer omission. Name.hash, Level.data and Expr.data are computed fields and regenerate from their original constructor inputs.

`schema.json` lists every tag and exact field set. Unknown tags, missing/extra fields, duplicate JSON object keys, noncanonical naturals, invalid/forward references, wrong payload IDs, wrong roles and inconsistent counts fail decoding.

## Metadata precondition and safe sharing

Before emitting any DAG node for a required type, an explicit postorder traversal visits the complete expression graph. It rejects metadata before consulting its cache. Its `ExprStructMap Unit` contains only subtrees whose children have all passed. A cache hit therefore certifies a metadata-free subtree: native Expr.equal checks constructor tags, so a metadata-free cached value cannot equal an expression containing a metadata constructor.

The encoder repeats metadata rejection. It interns expressions with `ExprStructMap Nat`, whose equality is Expr.equal, preserving binder names and annotations. Ordinary BEq Expr is alpha equivalence and is not used for this interner. With all metadata excluded, Syntax.structEq's omission of SourceInfo is unreachable. The decoder also rejects a metadata tag unconditionally.

Names, levels and expressions use explicit work stacks. Preflight state is local to the preflight call; encoding/decoded tables are local to one completed required-type payload. Tables are not accumulated across twenty types.

Imported kernel provenance does not establish metadata absence. The actual source may legitimately contain metadata. If any required payload does, this restricted fallback fails the whole Audit; it does not strip the annotation or accept a partial inventory.

## Independent decoding of actual serialized JSON

The decoder is separate from the encoder. It receives only parsed JSON and arrays of values decoded from prior rows. It has no access to the encoder's original-expression maps or to the environment.

For each node, the implementation compresses the JSON object once, parses that exact JSON suffix with Json.parse, validates/decodes it and emits that same string through uncaptured stderr. The emitted prefix is the fixed protocol tag, followed by the checked JSON suffix and a newline. It never decodes a different in-memory wire object and assumes that serialization was faithful.

The root descriptor is separately compressed, parsed and decoded. It names the exact original owner and declaration through structural Name IDs, includes the original ordered ConstantInfo.levelParams, and records all table sizes. The wrapper compares the decoded owner, declaration and universe-parameter list against their originals, then requires:

```lean
unless Expr.equal decoded.expr original do
  throwError "DAG required type does not structurally roundtrip for {name}"
```

Only after this check does it emit DAG_ROOT and return the descriptor for the ordinary AXIOMS record. A successful root check is runtime evidence, not a replacement for the original kernel compilation, recursive axioms or final Audit gates.

The public decoder functions use only exact constructors. They do not call Expr.eqv, definitional equality, normalization, a pretty-printer or an environment lookup. Json.parse rejects duplicate object keys; explicit field-count and required-field checks reject extra/missing fields. Each table reference is checked before lookup.

## Completion and failure rules

Payload IDs are sequential, starting at zero. The completed payload count increments only after a successful root return. Metadata, malformed rows, missing references, wrong provenance or a failed structural equality raise an error and prevent that payload's completed AXIOMS row and the final summary.

Previously emitted nodes or successful earlier roots remain partial evidence when a later payload fails. An independent artifact reader must retain all node records and reject missing/truncated lines, conflicting IDs, incomplete descriptors, absent required heads, absent final summary or a failed strict process. This source's self-decoder does not replace that artifact readback.

## Pinned API support

The exact constructors, ExprStructMap and native equality were read at the pinned compiler revision. Additional implementation API checks cover:

- `Lean/Data/Json/Basic.lean`: Json objects, getObj?, getObjVal?, getArr?, getStr?, getBool?, and raw-map foldl.
- `Lean/Data/Json/Parser.lean`: Json.parse and duplicate-key rejection.
- `Init/Control/StateRef.lean`: StateRefT.run, MonadLift and MonadStateOf.
- `Init/Prelude.lean`: liftM and exact Name constructors/equality.
- `Init/Data/Array/Basic.lean`: back!, pop and reverse for explicit stacks.
- `Lean/Declaration.lean`: ConstantInfo.levelParams and ConstantInfo.type.
- `Lean/Level.lean`: structural BEq and Hashable Level.

Pinned constructor/equality evidence is preserved in the existing metadata-free design packet. The extra API excerpts are in `pinned-api-excerpts.json`. These source checks are not a substitute for elaborating this candidate.

## Pending review and practical limits

This V1 has passed only mechanical byte/source checks and Git readback. It has not been compiled, executed against real types, tested for metadata absence, measured for memory usage, or accepted by an independent source/schema reader review.

A later, separately authorized trial must check Lean elaboration and all strict linters, then all actual twenty payloads and every unchanged Audit guard. Independent artifact reconstruction must verify the complete versioned payloads. No status promotion can rely on this inactive file.

Sharing avoids repeated tree expansion, but does not guarantee a fit within any memory limit. The simultaneously retained original graph, reconstructed graph, maps, equality work, an intrinsically large unique graph or a large literal string can still require substantial memory. Parsing and flushing one row per node also adds runtime. No asymptotic runtime guarantee or successful -M6000 bound is claimed.

## Early checkpoint

The early V0 source remains Git blob `0efd6fabcd4f1dccbbe1672f1436c7c3c1e2bd6b`, SHA256 `f9a218ffc690c7285020c2ef8111a615e9dfb26ec5b3d2be6b515762063b4d84`. V1 moves the successful completed-payload counter assignment from a nested monadic RHS into the surrounding loop. Payloads, provenance checks and all original guards are unchanged. Neither version has been elaborated.
