# Independent post-pull integration review

This is a separate review of publication integration onto upstream commit
`4631cc4119ace4cb4f16f4afdf9072bbbace43ed`, including cylindrical formalization
`093e873` and general-correction contribution `c1a8ab4`. The earlier 97-open
snapshot remains historical evidence; it is not the final graph count.

**Mathematical/metadata verdict: PASS.** No upstream contract or incoming
formalization was lost or weakened. The current graph has **498 Formalized,
84 Open and 4 Conditional actions**, 586 in total. The 13 incoming
Open-to-Formalized records are exactly equal as parsed records to
upstream, and are disjoint from the six supporting-evidence edits.

The independent read-only `check_post_pull.py` compares against the frozen
upstream Git revision, without a checkout, rebase or other Git mutation. It
establishes:

- All active IDs/order and milestones metadata are unchanged from upstream.
  Exactly six records differ, only in `files` and `evidence`. Every statement,
  status, prerequisite, assumption and selected witness remains unchanged.
- The 1,076-entry atomic catalogue has the same six record differences and
  exact active-record mirrors. Its prior source-evidence entries are preserved;
  only `paperlibReuseFollowup` is added.
- Every upstream atomic-manifest field remains exactly equal; only the new
  follow-up receipt field is appended.
- The complete source audit retains every existing fingerprint, receipt field
  and active contract. Only the six affected `nodeSha256`, `reviewBasis` and
  `sourceChecks` records change, preserving their previous review/check entries
  as prefixes. All 586 final review digests recompute correctly. The only seven
  added fingerprints are the six new implementation/audit sources and the
  existing `JainFirst/ParametricTransversality.lean` supporting source.
- All five other incoming evidence files changed between the previous source
  checkout and upstream remain byte-identical to upstream. The source-audit
  JSON is the sole incoming evidence file with the permitted additions above.
- `StageGluing/Recovery/General.lean`, `GeneralAudit.lean` and
  `GeneralInvariants.lean` are each byte-identical to upstream. Their hashes
  are recorded in the JSON result.
- The actual rebuilt `blueprint/index.html` contains the current mathematical
  records, including the 13 incoming promotions and the six supporting edits.
  All eight protected hashes still match the original baseline: frozen graph,
  frozen positions, area layout, header template, build script, toolchain,
  dependency manifest and umbrella import.

The restored ParametricTransversality fingerprint was checked against the
actual source. Its restoration changes no theorem or node contract.

**Final source/artifact verdict: PASS after the audit hygiene rebuilds.** All
nine current strict receipts match the current sources, all 27 output-artifact
hashes and all 33 recorded direct-local-dependency artifact hashes. The three
implementation files remain byte-identical to their initial accepted versions.
For each audit source, direct comparison with publication commit `da4f213`
confirms that only trailing blank lines were removed. All three audits were
strictly rebuilt and their current source/artifact bindings were rechecked.

All three raw audit outputs are now independently parsed and match the
published `axiom-inventory.json`: **38 distinct originating declarations,
23 private and 10 required public theorem heads**. Their recursive axiom sets
are empty or subsets of `propext`, `Classical.choice`, `Quot.sound`.
Per-owner counts are exactly 11, 3 and 24. The parameter-block definition's
separate public export/definition-kind guard is unchanged and remains present.

The final audit-source hashes, superseding the pre-hygiene hashes in the
historical receipt-check result, are:

| Audit source | Final SHA-256 |
| --- | --- |
| `HamiltonianImageContinuationParameterFredholmAudit.lean` | `71bba5aab5ac4807029a2210330a9e4d203965b3e5fcfb52b99559ef3834c781` |
| `GluingNodalMatchingNormAudit.lean` | `bade2e13b12905d24e3a84c02f579ac52d9cd8e985befccb1fb660fa1def840a` |
| `HamiltonianImageContinuationChartEnergyAudit.lean` | `443e5db0e36ee64e994a71c6a5e52339d84ad7086152136483401d3fc1362a0b` |

The coordinator's final builder rerun is recorded as passing with 586 nodes,
1,312 arrows and 235 archived nodes. The independent final HTML-data comparison
and protected-hash check also pass. No further source build is needed for this
review. The combined receipt's historical 97-open section is supplemented by
its `postPullIntegration` section with the final 84-open graph.

Final combined receipt SHA-256:
`077506089af017bfea892544f693df8b74673b9edc5660e52e400acd25ad45be`.
Its metadata now distinguishes unchanged implementation hashes and unchanged
audit proofs from the separately recorded, strictly rebuilt whitespace edits.
The final independent result is **PASS_POST_PULL_INTEGRATION**, with no
remaining must-fix issue.

The referee ran no Lean build, blueprint build, Git mutation, canonical edit,
network request or subagent. `post-pull-review.json` records the independent
comparison and bindings; build execution is the coordinator's recorded result.
