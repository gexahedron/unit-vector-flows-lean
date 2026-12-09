# Independent executable-evidence review

**Decision:** pass for the final partial contribution and its executable evidence. The original action remains **Open**.

The reviewer did not operate the compiler, qualify the cache, generate the packet, or implement `FullAudit`. The reviewer authored the five native bridge modules listed in the JSON report; this is not an independent mathematical authorship review of those modules.

## Accepted execution

The accepted run is `strict-acebf497-20261209-m4000`, bound to commit `acebf497e0c0b448596740d74eec7d48cf442302`. All **20 fresh roots** passed with warnings as errors, one worker, and a 4000 MiB Lean memory limit. These comprise **17 implementation origins** and **three audit roots**. The unchanged repository `ci.py` and `lean_gate.py` match both the initial baseline and the frozen Git commit. The real compiler matches the recorded SHA-256 below.

Each root's receipt records stable source/import inputs. Independent file checks matched every current recorded import hash, all 20 frozen source blobs, all 20 stdout logs, and all **120 output facets**: `.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, and `.ir.sig`. Owned imports come from earlier fresh roots in this run. Owned outputs have separate inodes from any existing previous diagnostic artifacts; 6 facets had no such previous file. The strict namespace retained only those owned facets after borrowed links were removed.

| Bound artifact | SHA-256 |
| --- | --- |
| Original `ci.py` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| Original `lean_gate.py` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| Real Lean executable | `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00` |
| Final strict results | `2182a56261a168dfa6e83b397065c5e7ce84a27ab1c65cff4bab54dc0b6fbb9d` |
| Final FullAudit stdout | `f7777ca05c9472303c0e56fb7c35eb4345d42a8ba2f077ca3924ac8e0f925108` |
| Evidence archive | `b73e6487e299bdb9e3c495021de15c7c9d903755f7d5f70567f2550714d6852f` |
| Packet manifest | `2217ba1b7e5c7fa0596b4965f39dd4bb5ee935f3dd6050ab61432b079eec6083` |

## Cache and prerequisite distinction

The fresh namespace borrowed **3095 project dependency modules**, each with six verified facets: **3082 qualified cached modules** and **13 separately rebuilt prerequisites**. All **18,570 inherited facets** were matched against current files and the original qualification or successful prerequisite receipts. The qualification's **25750** recorded source/artifact hashes were independently checked, and pinned package revisions match the repository manifest.

The donor run's overall conclusion was failure. Only its separately qualified successful dependency progress was reused. No cached module is represented as a newly compiled root. The 13 prerequisites have current source hashes, stable input diagnostics, archived stdout and receipts, and all 78 output facets. Earlier versions of the diagnostic driver are retained by their recorded hashes where applicable. The two missing but unused modules are listed in the JSON report.

The archive deliberately excludes the 3082 cached dependency bodies. It includes their qualification and original donor provenance. Consequently the packet provides the complete fresh contribution and prerequisite evidence, but is not a self-contained offline copy of the entire cache.

## Rejected first attempt

The prior 3000 MiB attempt is **not accepted**: 11 roots passed, three exited with `lean::memory_exception`, and six were blocked by those failures. Every executed root still recorded stable inputs. The failed modules were `CoordinateJetsAudit`, `Framed`, and `NativeCoefficientBackground`. The retry used identical sources and original checker/gate bytes, changing the resource limit and fresh output directory. The rejected attempt's receipts and logs are included separately in the archive.

## Audit and archive verification

The final FullAudit stdout is byte-for-byte identical to the already semantically reviewed diagnostic transcript. It again contains **217 actual-origin declarations**, including **45 private declarations**, **96 required public heads**, **17 origins**, and **nine expanded contract bodies**. The only recorded axioms are `propext`, `Classical.choice`, and `Quot.sound`. All 17 implementation-source hashes match the prior contract review; its 23 reviewed public types and nine definition bodies are unchanged. The separate exhaustive audit-transcript review remains the detailed declaration inventory.

The archive is **19,048,985 bytes**. Independent streaming verification checked all **323 regular members**, including the internal manifest, against the external manifest: exact names, byte lengths and SHA-256 values, with no extra, duplicate, nonregular or unsafe-path entries. Coverage includes all 20 fresh sources/logs, all 120 owned facets, all 13 prerequisite sources/logs/receipts and 78 facets, original tooling/configuration, donor provenance, and rejected-attempt history.

This acceptance concerns the 20-root contribution, not a clean rebuild of the entire repository. It does not complete issue #149 or identify the original `RetainedNativeChart.stateLinearization`; that remaining mathematical attachment is still Open.
