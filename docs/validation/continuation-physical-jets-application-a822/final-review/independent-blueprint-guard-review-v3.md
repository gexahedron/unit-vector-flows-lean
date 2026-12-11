# Independent blueprint scope-guard review, revision 3

**Verdict: accepted for its scoped preparation purpose.** The helper is suitable for the mandatory comparison of a future rebuilt, reviewed Conditional candidate against freshly observed main. This review does not accept a mathematical theorem, compiler result, or actual metadata promotion.

## Exact reviewed inputs

- `blueprint_scope_guard_a822.py`: SHA256 `0c9ec95000b37b088d7b24a6a7855cca99ccd4b1cbcf69ce19c15604fbf2befb`.
- `blueprint-publication-procedure-a822.md`: SHA256 `31ff5bcf184ace76c29405a2115027a4036c2c374af6ac898a73a8dc4e88822b`.
- `test_blueprint_guard_synthetic_a822_v2.py`: SHA256 `a0cb3ed73504fd6e7ef455d4e7ed6cd02bddb15f16ee2580c4574a16aec4021f`.
- `blueprint-guard-synthetic-v3.json`: SHA256 `317c7085499001d4306dc4cc98bbec2280be1565272fa57d278bf1f784df2c21`.
- `blueprint-guard-synthetic-v2-control.json`: SHA256 `5f5ca9d09074bc6dc407accaaac82e32dc8c17ae3461fa8a8da020614f8c938a`.
- `blueprint-guard-synthetic-v1.json`: SHA256 `a7cd515de1731c21c5824018c36364b835690d25c8f7faeb9b99d859c0207135`.

The current-schema inspection was against main snapshot `60e808a671e742c07fa49545a5c8bb7c0c133638`: 791 active nodes, 1,293 catalogue nodes, and 2,997 registered source fingerprints. The unchanged builder hash is `fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3`. Main must be observed again for the actual integration.

## Concrete findings and repairs

The original helper accepted six malformed synthetic views: duplicate and reordered published nodes, a wrong target rendered source hash, a duplicate manifest root maintaining the same count, an altered previously fingerprinted Lean blob with an unchanged recorded hash, and discarded target review history. Those were reproduced before repair. The second version also accepted an index-only alteration of the target mathematical-reference note while the reference catalogue was frozen. The final version rejects all of these cases and checks exact target generated-reference presence and values.

- Exact ordered twelve implementation roots plus the one audit root are required, not just a count or namespace.
- Original immutable target and ordered four prerequisites are preserved against both stores and the archived contract; every peer node and catalogue record is unchanged.
- Every old source fingerprint is preserved and every candidate registered source hash is checked against its actual Git blob; active citations/source checks must be covered.
- Target reviewBasis preserves its prior ordered prefix and has no duplicates; Conditional requires all thirteen owned citations and fingerprints.
- Published node order/uniqueness, exact ordered source records and hashes, target generated mathematical-reference fields, all peer generated fields, and frozen template are checked.
- SVG status and readiness decoration is validated first; the remaining canonical XML including geometry, labels and edges must be identical.
- The unchanged ordinary builder remains mandatory; archival outputs and all other pre-existing blueprint files must be byte-identical.

## Bounded regression results

The complete 16-case suite passed its expectations: the no-change control and a valid synthetic Conditional transition were accepted; all 14 malformed views were rejected. Both Open and Conditional variants of the original six counterexamples were exercised, together with missing owned citations and an altered target reference note. The valid Conditional fixture preserves all four predecessors and all peer records, adds the 13 owned citations and actual source hashes, and updates the actual index/SVG representation in memory. It explicitly contains no mathematical acceptance.

The fixture harness reads immutable Git blobs through one `git cat-file --batch` process, retains at most 24 raw blobs, and constructs one candidate at a time. It does not invoke Lean, execute the builder, write Git objects, or mutate the repository. The earlier unbounded attempt was killed with exit 137; no result was inferred from it.

## Scope and limitations

- This is source review and synthetic regression testing of a publication-scope helper, not a check of any real Conditional publication candidate.
- Synthetic tests use immutable f7a5042 as the base, fake candidate Git views in memory, exact real source bytes, and builder-equivalent status rendering; no repository files, Git objects, blueprint metadata or hosted resources were changed.
- Latest-schema inspection is pinned to 60e808a, not a permanent freshness claim. A real integration must freshly observe main and rerun the normal builder and guard against exact real commits.
- The guard intentionally does not judge the mathematical truth, provenance, or adequacy of the acceptance record or hypothesis prose. Those require the separate original-contract and hosted-evidence reviews.
- Exact structural preservation can reject already-promoted target work or changed baseline rules. This is intentional re-coordination, not permission to transplant old metadata.
- The original unbounded expanded harness was externally terminated with exit 137 and gave no acceptance result. The completed bounded replacement produced checkpointed results and exited zero.

No blocking scope defect remains in the reviewed helper. The real publication still requires the unchanged normal builder, exact fresh-main ancestry, successful source-bound proof and audit evidence, independent acceptance of the original four-premise action, and a final real-commit guard result. Only the target may become Conditional; peers, original contract text, original four needs, frozen presentation, and history remain protected.
