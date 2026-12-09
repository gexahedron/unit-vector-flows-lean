# Local runtime publication review: continuation physical jets

**Approved for diagnostic publication. No new application theorem or audit root passed locally.** Keep `continuation-maps--breaking-physical-jets` Open while hosted verification and mathematical acceptance remain pending.

## Archive and review scope

Publish `local-runtime-evidence-a822.tar.gz` unchanged: **5,264,767 bytes**, **31 regular files**, SHA256:

```text
e48ee6ace28d52f75c16c971426211cd0e579182fb312e1ee264b14f66b00300
```

This review recomputed archive and member digests, inspected all member paths and contents, checked the frozen driver/plan/receipt/log/output bindings, and compared the recorded sources with the current committed source. It found no absolute archive paths, traversal paths, links, special files, credential-pattern matches, or unrelated files. The archive contains only task compiler drivers, diagnostic evidence, input inventories, and the six compiled facets of the successful smoke root.

The reviewer also authored the private driver and package. This is a separate integrity inspection of the resulting archive, **not an independent mathematical acceptance review**. Independent bfe9 payload qualification is recorded separately in `bfe9-cache-qualification-review-v1`.

## Exact local outcomes

| Run | Checked root | Recorded outcome |
|---|---|---|
| `1796830522363062356` | `ContinuationJets.CorrectionDecay` | Passed fresh strict elaboration; exit 0; 368.7 seconds; empty log; stable inputs. This is an existing smoke root. |
| `1796830950653296580` | `ContinuationSmoothRecovery.Ends` | Exit 247 after 582.7 seconds; empty Lean log; four downstream roots blocked. |
| `1796831794720206888` | `ContinuationJets.CentralRecovery` | Exit 247 after 450.3 seconds; empty Lean log; `CoherentFamilies` and `RetainedFamilies` blocked. |

All names above have prefix `JainFirst.Unconditional.`. The two failures produced no Lean proof-error diagnostic and no accepted output facets. Exit 247 is consistent with the Python gate propagating child return code −9 (SIGKILL); the archive does not establish the exact cause. The last run's observer recorded 45 Lean samples, maximum RSS **211,947,520 bytes**, and maximum observed CPU time **113.44 seconds**.

The smoke's temporary action label is diagnostic only. It supplies no blueprint acceptance. The other runs use the exact action identifier above.

## Sources and input commitments

The complete pending source is durably present at [`f7a5042f886387b56f6c3574d0072e1dee2bdaba`](https://github.com/gexahedron/unit-vector-flows-lean/commit/f7a5042f886387b56f6c3574d0072e1dee2bdaba). Every pending source file was compared with its Git blob at that commit. All **3,090 distinct project source hashes** recorded across the three runs also match the current source, and **48 direct imported-payload instances** were rehashed successfully. Frozen driver hashes, receipt source hashes, log hashes, and the smoke's six archived output hashes agree exactly.

The first run's local base `317a7d1c7332221fd0604496a37d538d55014806` has the same tree as durable commit `3aa02bb58edf08cee3ec950ebaefb4753e951fbb`. The middle run names that checkout base before the three new application files were committed. Their exact worktree hashes are recorded; the matching bytes are subsequently committed in `8dc6e9ca34c986f491581557b3a4636b1e88e5d7` and the complete checkpoint above. The middle run must not be described as verification of only its named base commit.

| Input | SHA256 |
|---|---|
| Lean 4.36.0 compiler | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| Unchanged common checker `tools/lean/ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| Final contribution manifest | `c57d0ad02a9cec16648c993e1394791bbef18f8ad7c64b2a44b54b84ff343bd9` |
| Exact 106-module cache request | `0b5ea75f0f7a98a96bb5d76565db4479cf26499a3cb06ee3fbb225ce6083688e` |
| Authentic bfe9 proof ZIP | `5a08fa4a5a38953bae73e58fb1b4ac928fa3fc8927b774d2d6bce2d320ed7890` |

The archive records complete borrowed-input inventories. It does not embed the entire compiler, package cache, or borrowed dependency namespace and therefore is not a standalone replay environment. The bfe9 source checkpoint is `84a38cf7e411084a7c2b0c036bb61591786d3087`, producer run `48297215790`. All 106 missing dependency source hashes match that checkpoint. The >30-fresh-module guard prevented a broad local rebuild.

## Pending implementation and audit roots

All names below have prefix `JainFirst.Unconditional.ContinuationJets.`:

| Root | Local status |
|---|---|
| `CentralRecovery` | Terminated with code247 and no Lean diagnostic |
| `CoherentFamilies` | Blocked by the failed owned import |
| `RetainedFamilies` | Blocked by the failed owned import |
| `CentralFixed` | Not executed |
| `CentralMoving` | Not executed |
| `CentralPaperGeometry` | Not executed |
| `CompactApplication` | Not executed |
| `EndpointEquation` | Not executed |
| `EndpointJets` | Not executed |
| `EndpointPaperGeometry` | Not executed |
| `Paper` | Not executed |
| `PaperClosedLabels` | Not executed |
| `ApplicationAudit` | Not executed; required after implementations pass |

The accompanying JSON records each pending file's exact SHA256, all 31 archive member digests, each strict receipt digest, and the source-closure commitments. The next verification step is the hosted run using the compatible dependency checkpoint and the unchanged common checker. Publication of this package records progress and blockers; it does not change mathematical status.
