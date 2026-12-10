# Independent review of the v10 parser repair

**Source-only approval. No observed v9 failure, compilation or proof acceptance is claimed.** The immutable base is `9e6cc3f1308d2f65b5cab1ff145ea2fce3636e9b`.

The executor became unavailable before the final six-file filesystem check ran. Before that failure I read the six-path staging manifest. I then independently re-fetched ReferenceAdoption and the public inventory at the immutable base and reconstructed the proposed changes without relying on inaccessible local files.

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
