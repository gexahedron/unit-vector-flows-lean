# Independent review of the v10 parser repair

**Source-only approval. No observed v9 failure, compilation or proof acceptance is claimed.** The immutable base is `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b`.

The executor became unavailable before the final local six-file check ran. I completed the review remotely against unreferenced candidate `cbc481b33a981efcb8211eae61c99ce6c23ccf57`, tree `d881f22429ac262519c9e85ed1ffc4b4ca58aa11`, parent `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b`. I independently fetched the exact commit, complete six-path comparison and every changed file, and recomputed all Git blobs and SHA256s. The mathematical source and inventory also match my independent reconstruction from the immutable base.

The only source change is the record label `planes := planes` becoming `«planes» := planes`. Its right-hand-side expression and every other source byte are unchanged. The candidate adds four UTF-8 bytes; inverse replacement restores the original file exactly.

- Candidate source SHA256: `44515b887db3fa9f899445a1e995d48fb93c7a725ce245b9078b639d5c8a3ec0`.
- Candidate Git blob: `0bfde8fc7d116c0c03ca1be8e4e862ad6f41688e`.
- Candidate bytes: 9,372.
- Inventory SHA256: `d7938559de0c4eb00af1759a6900a0ab2783baa92013d16abf01c06c83103119`.
- Inventory Git blob: `fb10563c7e73e5a11fe51eb85b3fa34084fca3aa`.

The inventory is exactly the original byte string with only ReferenceAdoption's SHA256 replaced. Its public-head and expanded-definition arrays are unchanged. The scope remains 15 implementation origins, 81 public heads, 11 expanded definitions and 16 requested fresh roots including Audit.

The pinned [record-field grammar](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term/Basic.lean#L282-L294) uses the ordinary identifier parser. That parser [requires an identifier token](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Basic.lean#L1298-L1315), while the local notation reserves this spelling. The [projection grammar](https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Lean/Parser/Term.lean#L1042-L1043) instead uses raw identifiers; the later `.planes` projection therefore stays unchanged. This is a source-level continuation of the authenticated v8 named-label parser error, not a new diagnostic from the queued v9 run.

The approved change set does not modify imports, resource limits, any mathematical hypothesis or selected witness, Audit, runtime verifier, contribution manifest, shared controllers, compiler configuration, manuscript or blueprint status/layout. Publication must preserve those boundaries and bind the reconstructed source/inventory bytes above; final immutable helper binding remains a separate check.

The identity-face action remains Open. Fresh compilation, exhaustive actual Audit/type/body/axiom evidence and independent original-contract review are still required.

## Completed six-file remote check

The complete comparison contains exactly one commit and the six approved paths. ReferenceAdoption is the only changed Lean source. The checkpoint change is one inserted explanatory block after its first seven lines; all previous remaining 325 lines are preserved. Its SHA256 is `d5069f59889870dff5d476c25b69e0f98dc86ff6af9897fc7a430dde3bfacee4`.

The frozen candidate manifest and patch match SHA256s `8271b57d2c4853688adaa5ed4fc0ad146ea5a37ec1fe18c0f65f91eab29a506a` and `32a2a35bbe6e785ea66391071990d37293514937f4b8251acfdf6495f18cbf6c`. The reconstructed candidate review, SHA256 `4d9a8008ce4b8476b4d532148eb6b02e33c3636dc883102683d6a19946db172a`, truthfully identifies the offline reconstruction and source-inference basis. It preserves the exact compiler-source citations and does not claim a v9 diagnostic or acceptance.

These remote checks complete the aggregate source review despite the unavailable local executor. Final publication may add this independent review record while preserving the checked implementation, inventory and control boundaries.
