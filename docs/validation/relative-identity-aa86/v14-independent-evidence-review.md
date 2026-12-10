# Independent V14 fresh-build, exhaustive-audit and runtime-evidence review

**Mechanical evidence verdict: passed.** This review independently read the complete diagnostic and status archives, reconciled the actual strict compiler receipts and all six output facets for each root, and checked every emitted audit row against the frozen source inventory. It does not itself change the blueprint status. Independent mathematical review of the original local-section contract remains a separate acceptance step.

## Immutable evidence

| Item | Exact identity |
|---|---|
| Tested proof | `2a2f3e7872c69b925ab55e7051879c1602fb64f5` |
| Helper | `7b01294632671a39873a09c6ac104b09c17b907c` |
| GitHub run / attempt / job | `48525338043 / 1 / 149078480457` |
| Final producer result | Run and job completed **success**, independently read from GitHub |
| Common fresh run | `1796899948931049764` |
| Diagnostic artifact | `16397803649`; 19,134,955 bytes |
| Diagnostic ZIP SHA256 | `59e5e6c4b6f220a2ff718c59e97905f798b4a5a217144ac2bf75941f1b360245` |
| Status artifact | `16398224100`; 17,407 bytes |
| Status ZIP SHA256 | `21e4e32c1752815263acf448a3c783594383ad72fdceba6f01110eca31ebbcd2` |
| Actual guard SHA256 | `1f7fb3cac033e365c1356e7cb3e649d286c7118982572a01f32307bfb9d77967` |
| Actual Audit log | 569,598 bytes; SHA256 `fcabe63513f701c54984ceef3000acdd914aa3f909c9449dd5e67cf873efcf65` |
| Actual runtime output | 1,632 bytes; SHA256 `c855942325f9f9dbfbd485fbcf33df6a392584298be7c91bf3f4d562aa8cf24e` |
| Complete decoded producer job log | 132,333 bytes; SHA256 `cf8bf314946a46d88004408154be4993f27e8b08d3e2989098a381a0f3538426` |

The run is [available on GitHub](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48525338043). The compiler identity is Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, binary SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, native ABI `46bc52e7df9951794fac271d46a5013a`.

## Complete transport and current-source binding

The independent pass read all **311 diagnostic ZIP members**, totalling **75,655,586 expanded bytes**. Every member was checked for safe unique paths, permitted file type and compression, no encryption, declared length, complete CRC read and SHA256. It retained all **214 UTF-8 bodies**. The only omitted text body in the compact transport classification is the explicitly identified donor checkpoint map, which was completely read and hashed. All **96 owned native output facets** were read completely and hashed directly from the original archive.

This successful fresh artifact exceeds the older reader's 64 MiB expansion bound. The local independent pass used the exact observed 311-member / 75,655,586-byte bound and retained the existing 48 MiB per-member bound. Its nontext allowlist is precisely the production verifier's six facets—`.olean`, `.olean.private`, `.olean.server`, `.ilean`, `.ir`, `.ir.sig`—for precisely the 16 owned root stems in this fresh run. It did not run the older remote reader or silently omit the additional facets.

All **80 guarded Lean source blobs, SHA256s and direct-import lists** match the immutable proof pin and helper control. The four verification inputs, five compiler/configuration/controller inputs and contribution manifest bring the independently reconciled total to **90 inputs**. The 15 implementation source hashes agree with the public inventory. The inventory, contribution and Audit required-name arrays agree exactly, including source-declared public heads and their owners/kinds.

The status archive's three members were independently read completely with CRC/SHA checks. Its guard is byte-identical to the diagnostic guard.

## Compiler and runtime evidence

All **27 exact no-build boundary probes** passed. They cover all 11 bounded dependency stages, each owned root's direct imports, and the complete non-owned import boundary. The 64 dependency targets and all 15 owned incremental roots passed through the unchanged common wrapper with warnings treated as errors.

The evidence contains **26 complete incremental common-run receipts**, followed by the common fresh contribution run. Their plans, source hashes, identities, commands and outcomes match the guard; every required plan/build/probe/common-receipt body is present. The full coverage set contains **210 required bodies**.

The fresh run has exactly **15 implementation roots plus Audit**, no whole-project scope and no additional audit root. Each of its 16 strict receipts records exit zero, stable inputs, the exact current source hash and the pinned compiler hash. The actual compiler command for every root has `-DwarningAsError=true -j1 -M6000` and the expected fresh namespace output/source paths. All 96 emitted native facets match their strict receipt hashes. The strict per-root logs contain no warning or error diagnostic.

The inherited namespace records 38,090 dependency metadata entries and **zero borrowed owned outputs**. The independently reconciled strict receipts contain 570 distinct direct-import fingerprints: 585 borrowed-dependency occurrences, 204 freshly built owned-output occurrences, 102 toolchain occurrences and 13 facets of the explicitly imported, pinned TauCeti almost-complex-family module. The latter is checked against the exact direct import in the source control.

The unchanged runtime verifier ran successfully on the runner while the original compiler, gate and imported dependency paths were available. Its complete JSON and log are byte-identical and match the guard hash. It rehashed those actual runtime paths, and its result agrees with the independent archive reconciliation. I did **not** rerun it locally using substituted paths or retrieve the external native dependency cache; the independent local checks authenticate every owned output facet and reconcile the archived external-input fingerprints and provenance. The executed verifier and frozen expected payload are preserved below.

## Exhaustive actual Audit reconciliation

| Check | Actual result |
|---|---:|
| Implementation origins | 15 |
| Required public heads | 81 |
| Public theorems | 66 |
| Public definitions, all expanded | 11 |
| Public inductives / constructors | 2 / 2 |
| Actual origin declarations, including generated/private declarations | 653 |
| Actual AXIOMS / PUBLIC / CONTRACT / ORIGIN / TOTAL rows | 653 / 81 / 11 / 15 / 1 |
| Complete fresh output facets | 96 |

All 81 public names, kinds and actual owning modules agree with the frozen inventory and corresponding actual-origin records. Their type fingerprints agree, and every required head is public and non-private. Every full rendered type and all 11 expanded definition bodies are present without omission markers. All actual-origin names are unique; each module's counts and axiom union reconcile with the final total.

The audit's `private` and `exported` flags are independent predicates. There are **349 private-only declarations, 300 exported-only declarations and four with both flags**, totalling 653. Thus the reported 353 private flags and 304 exported flags overlap in four generated `.eq_1` theorems; they are not disjoint category counts.

For every one of the 653 actual declarations, the recursively collected axioms are a subset of **`propext`, `Classical.choice`, `Quot.sound`**. The actual union is exactly those three. No `sorryAx`, additional axiom or unreviewed declaration kind occurs. The source Audit engine remains the previously reviewed exhaustive enumeration by actual module origin, including private and generated declarations.

## Final status and native metadata

The authenticated status receipt records a successful common native checkpoint pack with 102,253 files, inner archive size 3,661,353,417 bytes and SHA256 `7aef0dfeea692f923f0db5e7cf57e2f33d47f684bdf73f86fbf28e5e687db1b9`. Live artifact metadata names native artifact `16398279125`, outer size 3,661,353,775 bytes, SHA256 `e778d9397ffa53aef1548a8eb43edf4ee2a98d0ce7faeb250f56d911105900cc`. These are authenticated metadata and producer receipts. The large native archive was not downloaded locally and its bytes are not claimed as independently rehashed here.

## Transfer to the integration snapshot

The tested 90-input set is byte-for-byte preserved in integration commit **`326fc2cd1d70f36c44de18abebe731923423f0ca`**, tree **`93b59ca3d1f85e29405b3320f727599d02d30f52`**, with parents `e10b5486d5ea0d78f01ebba7cc900d2561c7024c` and the reviewed current-main snapshot. The independent complete Git-tree comparison checks every one of the 90 paths' blob, mode and type against tested `2a2f3e7`; all match. It does not claim a compiler rerun at the integration commit.

Current-main mathematical/action compatibility is covered by the separate paper/root review. This mechanical review introduces no additional premise, changes no source or validation controller, and changes no blueprint status.

## Preserved execution records

The accompanying files contain the exact successfully executed read-only verifier, its frozen 90-input payload, actual result, final-status check, per-origin Audit totals and complete 90-path integration parity. The verifier never invokes Lean or Lake and never edits proof source, caches, claims or status. The preliminary local reviewer implementation was corrected to the unchanged common wrapper's actual `incremental-build-passed` label and the exact pinned TauCeti package-facet paths before its final successful run; no proof gate or source was changed.

| File | SHA256 |
|---|---|
| `verify.py` | `341da743c68153b098335fa09886c7bb18b1bdc8dc8cf41f84965be15b43f758` |
| `expected.json` | `15417f4ba95b826d9556785248b80c96aaf3d3879f12ceacaa0e38f1210f1f16` |
| `independent-v14-mechanical-review.json` | `dcb0df160111721b4dee5596e3a842ca5ef70fb514be0e1f95862a25389f4f73` |
| `independent-v14-final-status.json` | `46d2be0c9853681da0a0a7568e0388a0fb5a52e3483dc7bcb08074d199f58bca` |
| `independent-v14-audit-origins.json` | `803f66741038e72777c58d11d0eca0cc42940b0e02d5c78e3e5597468faf2e4d` |
| `independent-v14-integration-parity.json` | `dbcb0955faa2fe8a037d16289235cfe59cd12f352a0b3338e365bddbaafab0fd` |

The mechanical result was written before final-status recovery; its explicitly pending status field is superseded by the accompanying completed final-status record and this review. Its separate mathematical-review boundary remains deliberate.
