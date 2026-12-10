# Independent V11 helper and source-binding review

## Decision and actual publication

The final helper candidate is approved for the already-authorized bounded compiler run. This is a source, transport and gate review. It grants no compiler, Audit or mathematical acceptance.

The proof pin is `a14704f62ecdfda050ceb353c2e7cb522b1807fe`, tree `3330058653b7dea52f063d4bcc876a38044eccc0`, with sole parent `8b58ed06c72d5c2501f7f0242c073159b252b9b2`. I checked the published commit identity directly. The source contains the separately reviewed ReferenceAdoption repair, whose SHA256 is `6e92dc111c7b8ffc9a736f1fc7198c18b7a638c13212aba79c773bcb453098bf` and Git blob is `c461bda7207558d1837919b9b311217a66f87f12`.

The published helper is `a3ecbd7f68e1eba60a8191106835eb4cce33920a`, tree `27ee7965cbaf1126acd69326d486015ee4240957`, with sole parent `0ba55633c6a0800fc04736e062da31072be6d426`. I independently checked its actual one-commit, four-file comparison: the changed files have exactly the reviewed blobs below, and the checker is unchanged.

I independently bound [run 48507908824](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48507908824), attempt 1, job 149018399842 (`bounded-check`) to this helper, the expected push event, branch, workflow and both repository identities. At this review the run and job are queued with no conclusion. No current-source compiler result is inferred.


## Exact reviewed helper files

I independently fetched all five immutable candidate blobs and recomputed their complete UTF-8 lengths, Git blob identities and SHA256s.

| File | Git blob | SHA256 |
| --- | --- | --- |
| Exporter | `cea48bd3c665132e7cae0785ff1fad4ab38030ba` | `862442222eb32d278f62a6fafd7540c101c5f332772a1aede90922e734f03a7c` |
| Checker | `28c3a5d0ee4562b3cd00ae04ad32ca72da9c5de9` | `001fc76f8a9d9eed8a68fc5a0b422235398d3324d0b5cbb2ad46e5ec6b140dde` |
| Workflow | `fab8d22c82cb0a97ce6c1b5c4b20ea99b10582f4` | `b0172cc844650a371db8a8c4cfff3efe45ddbdaed77515def599cfe831d032e2` |
| Control | `60b79dc573cd373b49cf875a86d5cc4ac6776220` | `e10d8a7ce12fc2b2b7e56c3b7ab8622e7bab77204f79e7c03158f9746a19a831` |
| Documentation | `5045469ffa7fd1b59c478581ba78fe50eb8ded31` | `2e57560002f922863fb9e16d5345df8ba989d2549ae90162125c17a4379e7a1a` |

Relative to the authenticated V10 helper, the checker is byte-identical. I mechanically reconstructed the exporter using only the reviewed target-source and V10-donor constants, donor artifact name and explanatory comment. It equals the final candidate byte for byte. The workflow likewise equals the prior version with only its proof ref and restore-step title changed.

I compared the entire parsed control object with an independently constructed expected result. Its only differences are the proof pin, one ReferenceAdoption source blob, one inventory blob/hash, the exporter/workflow blob identities, and exact V10 donor/provenance fields. All other control fields are identical.

## Complete immutable source binding

From the exact published tree, I independently read and recomputed all **90 guarded input blobs**. All **80 Lean source Git blobs and content SHA256s** match the reviewed maps, and all 80 direct import lists match the actual source text. This includes project, Mathlib and TauCeti imports.

All five configuration/controller SHA256s and all four verification-input blob/hash pairs match. The contribution blob is still `06ba44ff062aabec7db22563447712e26e6e7fc7`. No mutable working-directory state is used as a substitute for the published-tree binding.

The only changed guarded inputs relative to tested source 8b58ed06 are ReferenceAdoption and the inventory. The inventory is exactly the reviewed one-hash replacement, with Git blob `446a0916a42b838819c4e3cd77e398749091df42` and SHA256 `058d8f7d7f1e0f8785ecceb88f618ca8236fa4545e83e3c2358ea14e2644c486`. Its public and expanded-definition arrays are unchanged: **15 implementation origins, 81 public heads, 11 expanded definitions**.

Audit remains blob `6664dbc28423c139bb6482b66301864b699f232e`, SHA256 `9e905e85bbcff00068bafe0122995ea00dea9f99715c9ab56109d093c30a3568`. The runtime verifier remains blob `06a572208f9f40468a1ad57f1d266259138f54df`, SHA256 `e0a13982bfaa840445fb3827168d15bdeb8f6a3c305b903f2afbec82a3b04f9e`.

## Authenticated donor boundary

The sole native donor is V10 run 48499944792, attempt 1, helper `0ba55633c6a0800fc04736e062da31072be6d426`, proof `8b58ed06c72d5c2501f7f0242c073159b252b9b2`. It completed with failure. The independent V10 evidence review records all 64 dependency targets and the complete external boundary passing, twelve owned passes, one failure and two blocked roots, with no full fresh run or Audit.

| Layer | Identity |
| --- | --- |
| Native artifact | 16382561573 |
| Outer ZIP | 3,639,093,502 bytes; SHA256 `169e02de19648889a4dd7550144474e4f442a9d52ef15caad6afdc7bcedbe2f6` |
| Inner checkpoint | 3,639,093,144 bytes; SHA256 `25b3beb67216d1ccdce842074c20295f41f277b78864e6e3c988a4cc29686b73` |
| Recorded membership | 102,107 files |

I checked the live artifact metadata and independently authenticated the complete small diagnostic and status ZIPs, whose guards agree. The large native archive was not downloaded or admitted locally. The unchanged runner must still authenticate its full outer/inner bytes, exact membership, producer/source marker and compiler/platform/configuration before the unchanged common restorer can use it. Donor progress does not accept the new source.

The compiler remains official Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, binary SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`, ABI `46bc52e7df9951794fac271d46a5013a`.

## Unchanged validation gates

The stage sizes remain **5, 16, 8, six separate 1-root stages, 9, 20**, totaling 64 explicitly permitted dependency roots. Every stage requires its complete outside-import no-build guard before a common-controller build. No outside miss is promoted to an inferred cold dependency.

Each owned root requires its own direct-import guard before its explicit incremental build. Independent later checks remain possible after a failure. Only all fifteen successful owned incremental roots and the complete non-owned boundary permit the common full fresh run on exactly **15 implementations plus Audit**.

The pinned runtime verifier runs only after that complete fresh success, while original compiler/output paths exist. Its result does not replace independent full Audit reconciliation or mathematical contract review. All limits, timeout cleanup, warnings-as-errors checks, source-stability checks, common controllers and narrow diagnostic uploads remain unchanged.

The actual selected local packet, original certificate and weight, full chords, both starting profiles and all proper stages including empty remain the source contract. This helper review makes no blueprint/status edit. The identity action remains Open until its full fresh, Audit and independent contract/evidence gates succeed; the original parameter-sections input remains a separate open prerequisite.
