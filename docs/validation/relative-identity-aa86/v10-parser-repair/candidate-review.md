# One record-label parser candidate

**Uncompiled source repair; no v9 compiler result or proof acceptance is claimed.**

This report preserves the reviewed candidate after the local workspace went offline. The source was independently fetched from immutable proof `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b` through GitHub. The exact one-label substitution, original and candidate UTF-8 hashes, Git blob hashes and reversible patch match the previously frozen local candidate.

ReferenceAdoption declares local notation `planes` at line 88 and uses the same spelling as a record-field label at line 122. The pinned compiler's structure-field grammar uses ordinary `ident`, which rejects reserved notation tokens. The repair escapes only the field label as `«planes» := planes`. Its right-hand-side notation still denotes the same trace-plane family.

Root and the independent paper reviewer separately checked the one-label-only change against the immutable original. The original is 9,368 bytes and the candidate 9,372 bytes. Reversing the substitution recovers every original byte. No import, explicit type, construction field value, theorem, proof step, selected witness, hypothesis or resource limit changes.

## Pinned compiler evidence

Compiler commit: `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`.

- [src/Lean/Parser/Term.lean:475-477](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term.lean#L475-L477): Brace structure instances parse every field with structInstField.
- [src/Lean/Parser/Term/Basic.lean:282-294](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term/Basic.lean#L282-L294): The record lvalue path uses ident; it does not use rawIdent.
- [src/Lean/Parser/Basic.lean:1298-1315](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Basic.lean#L1298-L1315): identFn expects identKind.
- [src/Lean/Parser/Basic.lean:1085-1089](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Basic.lean#L1085-L1089): rawIdentFn is the separate parser explicitly accepting keywords.
- [src/Lean/Parser/Term.lean:1016-1017](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term.lean#L1016-L1017): Named arguments also use ident, matching the actual v8 ReferenceGeometry diagnostic.
- [src/Lean/Parser/Term.lean:1042-1043](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term.lean#L1042-L1043): Dot projections use rawIdent, so the later .planes projection is not changed.

This is a source inference extending the authenticated v8 parser-error family. It is not an observed failure of run 48487997383. The existing helper concurrency rule may supersede that run after a new immutable source/helper binding is reviewed; it does not supply acceptance.

The public inventory changes only this implementation's source hash. All 15 implementation origins, 81 public heads, eleven expanded definitions and sixteen fresh roots remain required. Audit, verifier and shared build controls are unchanged. Full fresh compilation, exhaustive actual declaration and axiom checks, and independent original-contract review remain mandatory.

Candidate SHA256: `44515b887db3fa9f899445a1e995d48fb93c7a725ce245b9078b639d5c8a3ec0`; Git blob: `0bfde8fc7d116c0c03ca1be8e4e862ad6f41688e`. Patch SHA256: `32a2a35bbe6e785ea66391071990d37293514937f4b8251acfdf6495f18cbf6c`.
