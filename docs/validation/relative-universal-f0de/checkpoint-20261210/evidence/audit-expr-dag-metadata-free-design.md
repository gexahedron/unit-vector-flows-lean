# Metadata-free Expr DAG fallback: pinned source design

**Status: inactive source/API design only.** The active Audit remains SHA256 `9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31`. This note does not authorize an implementation, format change, new imports, compiler run, controller change or memory-limit change. Fresh streamed PHASE evidence must first localize the remaining failure to a complete type/body expression representation or its formatting/JSON serialization. An inventory or recursive-axiom failure requires a different diagnosis.

This is a narrower alternative to `audit-expr-dag-fallback-plan.md`. It deliberately accepts only expressions whose complete constructor graph contains **no `Expr.mdata` node**. Encountering even an empty metadata map must raise an error. No annotation is stripped, ignored, flattened or replaced.

Pinned primary source: Lean `v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. Reproduction excerpts and exact Git blob identities are saved in `audit-expr-dag-metadata-free-pinned-sources.json`, SHA256 `c505b9b9613b865bbdebe684d7961e64f202eed9aae9586f1de29a430a5c33d9`.

## 1. Equality is sufficient only after the metadata check

Lean's ordinary `BEq Expr` calls `Expr.eqv`, which ignores binder names and annotations. The existing `ExprStructMap α` is a `Std.HashMap ExprStructEq α`; its key comparison calls `Expr.equal` and uses the expression's cached hash. The native implementation compares the complete expression constructor and, for binders, the name and BinderInfo; it also compares the let nondep flag, projection name/index, ordered universe arguments and recursively ordered children. Hash equality is only an initial filter. [Expr API](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Expr.lean), [native comparison](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/expr_eq_fn.cpp).

For arbitrary metadata, `Expr.equal` is not a complete source-data comparison: metadata can contain `DataValue.ofSyntax`, and `Syntax.structEq` explicitly ignores SourceInfo. Rejecting every metadata constructor removes this ambiguity altogether. It is unnecessary to serialize Syntax, SourceInfo, Substring or KVMap in the restricted schema, because a successful payload certifies that none is reachable through an expression metadata node. [Metadata values](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Data/KVMap.lean), [syntax equality](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Meta/Defs.lean).

Use an explicit work stack for a complete metadata preflight. Match the twelve Expr cases explicitly; the `mdata` case always fails with declaration, payload role and constructor-path context. Do not use `consumeMData`, `removeMData`, a pretty-printer, an expression normalizer, or a helper that skips metadata.

If the preflight memoizes, its cache must contain **only fully checked metadata-free subtrees**. Check an encountered metadata constructor before cache lookup; for another constructor, insert its entry only after every child has passed. A successful cache hit is safe by induction: a metadata-free cached value cannot be `Expr.equal` to a value containing a metadata node, since the native comparator checks constructor tags recursively. Never insert a merely visited, pending or failed subtree. This permits bounded sharing without assuming that all kernel expressions are clean.

After root certification, either release the preflight cache before encoding or reuse its certified entries to attach IDs. The encoder still has an explicit failing `mdata` branch. For normal interning, `ExprStructMap Nat`, `get?` and `insert` are existing public APIs; Lean's own closure traversal demonstrates the same insert-after-success pattern. [Closure traversal](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Meta/Closure.lean).

## 2. Complete restricted wire schema

Use separate string, Name, Level and Expr tables. Each payload has its own tables and IDs, assigned in deterministic child-before-parent order. Structural sharing may merge constructor-equal values; it must not merge values merely because they are alpha equivalent or definitionally equal.

Encode every natural number and table ID as a canonical unbounded decimal string. This preserves values for readers that otherwise parse JSON numbers through fixed-width or floating-point types. Preserve strings exactly through JSON escaping, with no Unicode normalization. Decode Name structurally rather than from a displayed `Name.toString`.

### Expr: twelve matched cases, eleven accepted

| Constructor | Complete wire fields |
| --- | --- |
| bvar | exact de Bruijn index |
| fvar | FVarId.name as Name ID |
| mvar | MVarId.name as Name ID |
| sort | Level ID |
| const | Name ID and ordered list of Level IDs |
| app | function Expr ID, argument Expr ID |
| lam | binder Name ID, domain Expr ID, body Expr ID, BinderInfo tag |
| forallE | binder Name ID, domain Expr ID, body Expr ID, BinderInfo tag |
| letE | declaration Name ID, type Expr ID, value Expr ID, body Expr ID, exact nondep Boolean |
| lit | explicit natVal with exact Nat, or strVal with string ID |
| mdata | **error; no output encoding or decoder acceptance** |
| proj | type Name ID, exact field index, structure Expr ID |

BinderInfo has exactly four cases: `default`, `implicit`, `strictImplicit`, `instImplicit`. Literal has exactly two: `natVal` and `strVal`. Support fvar/mvar fields faithfully even though checked declaration types normally disallow unresolved variables; do not change the Audit's declaration or kernel validity checks. [Exact constructors](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Expr.lean).

### Auxiliary types

| Type | Complete alternatives |
| --- | --- |
| Name | anonymous; str(parent Name ID, string ID); num(parent Name ID, exact Nat) |
| Level | zero; succ(Level ID); max(left ID, right ID); imax(left ID, right ID); param(Name ID); mvar(LMVarId.name ID) |

Numeric and textual Name components must remain distinct, including components used for private and hygienic names. Preserve max/imax operand order and tree shape. Decode through the literal constructors, not simplifying maximum/level helpers. Pinned Level equality compares exact constructors, ordered operands and identifier names. [Name constructors](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Prelude.lean), [Level constructors](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Level.lean), [native Level equality](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/level.cpp).

Expr.data, Level.data and Name.hash are computed cache fields, not independent constructor arguments. Literal reconstruction regenerates them. The intended equality preserves all value constructors and fields; physical addresses and the original allocation-sharing pattern are not part of the kernel expression value.

## 3. Decode the actual wire rows before accepting a payload

The strongest bounded design checks the emitted representation, rather than merely converting an internal wire datatype back to Expr:

1. Obtain the original `ConstantInfo.type`, or the exact required definition body, from the same already-validated declaration info.
2. Complete the metadata preflight. Failure aborts the entire audit; it cannot produce a successful type record.
3. Intern and serialize one shallow table record at a time. Compress that JSON row once into its actual output string.
4. Parse that same string with `Lean.Json.parse`, validate the exact row schema and decode it into a second set of Name/Level/Expr arrays. Then write that exact checked string through the approved uncaptured stderr stream and flush. The parser is an existing public API returning `Except String Json`; it rejects duplicate object keys. [JSON parser](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Data/Json/Parser.lean).
5. The decoder requires contiguous unique IDs, the declared table type, already-decoded children, canonical naturals, all mandatory fields, correct tags and no extra/missing fields. It rejects any metadata tag. It reconstructs solely from decoded scalar fields and child IDs, never by returning an original cached Expr pointer.
6. Decode the final root descriptor and check table counts, ordered declaration universe-parameter names, owner/name identity and payload role. Require `Expr.equal decodedRoot original` to return true before emitting the normal accepted Audit record. This is a runtime check of the exact metadata-free constructor value; `Expr.eqv`, definitional equality and pretty-printed equality are insufficient.
7. Release that payload's tables and temporary strings before processing the next required type/body.

The implementation should keep the metadata-free precondition explicit in both encoder and decoder. A root roundtrip is not a justification for silently removing metadata: for this schema, seeing metadata is a hard failure even if the erased expression is definitionally equal.

Use a versioned payload ID and role, e.g. required_type, supplemental_constructor_type or definition_body, plus exact Name identities and the ordered `ConstantInfo.levelParams`. Preserve existing readable name/module/kind/private/required/axiom fields as well. The complete authenticated node rows and completed root descriptor constitute the full expression payload; a hash, root ID or successful equality flag alone does not.

An interrupted run can leave diagnostic/node rows. They remain **incomplete evidence** until the payload descriptor, all original Audit checks, final summary and successful strict process record are present. An independent artifact reader must reject truncation, missing rows, duplicate IDs, bad cross-table references, inconsistent counts and missing descriptors. It must reconstruct the same complete value without access to the environment or to a pretty-printer.

This is a proposed versioned serialization change. It cannot be called preservation of the old raw-repr JSON field's bytes. Its schema, reader and exact type/body readback need independent review before activation. The generic strict controller, source/output qualification and memory limit remain unchanged.

## 4. Metadata retention: no blanket absence assumption is justified

The source establishes capability and preservation, not a frequency estimate for our required declarations:

- The kernel's type checker accepts an MData node by checking its underlying expression. Declaration checking does not reject metadata; definitions, theorems and opaque declarations are stored by adding the original ConstantInfo derived from the declaration. [Kernel checker](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/type_checker.cpp), [kernel environment](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/kernel/environment.cpp).
- The ordinary predefinition path places the resulting predefinition type/value directly in the declaration passed to addDecl. Its visible recursive-application cleanup removes a particular syntax annotation from values; that is not a universal metadata-free certificate for all types and bodies. This inspection does not assert that no earlier elaboration helper ever removes metadata. [Predefinition path](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Elab/PreDefinition/Basic.lean), [addDecl](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/AddDecl.lean).
- At private export level, mkModuleData gathers the stored ConstantInfo objects. finalizeImport inserts the imported ConstantInfo objects into the private constant map. Those functions do not strip type/body metadata. Thus imported kernel provenance itself is not a metadata-free precondition. [Export/import implementation](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Environment.lean).
- The bundled LeanExport explicitly offers exportMData, defaults to removing metadata, and its default removal path also resets let nondep. Its cache is ordinary HashMap Expr. Its parser's metadata branch reconstructs an empty map. These choices make it unsuitable as an unchanged exact-field exporter/roundtrip implementation for this Audit, although its literal constructor parsers are useful API examples. [Exporter](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport/Basic.lean), [parser](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/LeanExport/Parse.lean).

No successful full-type readback is yet available for the current twenty owned heads. There has been no metadata census, no local Lean probe and no proof that the future packet constructor type or section definition body is metadata-free. It would be unsupported to say that these imported expressions “typically contain no metadata.” The per-payload complete guard must establish the property on the actual objects. A single failure rules out this restricted fallback for the complete audit; it does not permit partial acceptance or an automatic switch to lossy stripping.

## 5. Coverage and acceptance remain unchanged

For the active six-origin boundary, retain all twenty required public kernel types. For a future activated seven-origin boundary, retain all twenty-four required types, the public owned packet.mk full constructor type, and sectionMap's full definition body. Apply exactly the same guarded encoder, decoder and roundtrip to every required payload.

Keep exhaustive actual-origin inventory, private/generated declarations, direct public/import-all checks, declaration kind checks, recursive axiom collection, the allowed three-axiom set, duplicate/missing-head failures, required counts and final summary. There is no new mathematical hypothesis, new admitted declaration or axiom. This fallback only concerns how a complete inspected expression could be represented.

Meaningful eventual implementation checks include unequal binder names, all BinderInfo tags, unequal let nondep flags, reversed max/imax operands, numeric versus string Name components, huge Nat literals, JSON escape-sensitive strings, and a metadata node nested below otherwise shared expressions. A metadata node with an empty map and two Syntax metadata nodes differing only in SourceInfo must all reject. These checks are a future design requirement, not tests run during this research.

The memory benefit is limited to avoiding repeated expansion of shared subexpressions and retained giant Format/JSON/message trees. One intrinsically huge unique DAG, a very large literal string, native equality work or the simultaneous original/decoded graphs can still exceed the existing limit. No successful elaboration, memory bound under -M6000, artifact qualification or final Audit acceptance is claimed.
