# Independent review: bounded fallback family cache exporter

Reviewer: /root/paper_audit. No blocking issue was found in the exporter mechanics. The initially reviewed request contains 485 nonowned project dependencies at proof commit 36c9a48547da0447aadb1792494c67d8e2c8b7b5. Parent has superseded that dependency scope after removing an unnecessary broad import; the regenerated request/proof pin must be checked before publication. This is dependency-progress recovery, not proof acceptance.

## Validation and canonical companion checks

Project hydration and candidate validation retain standard Lake --rehash --no-build. The latter requires --wfail. No project candidates produces no validation call, an empty validation command and null exit code, so no successful project validation is invented. Each package companion separately undergoes --rehash --no-build --wfail validation. A companion enters external_records/payload only after source, package, full six-artifact family and all supplied canonical hash checks pass. Failures are recorded separately; an entirely empty recovery fails.

All three requested companion source hashes match locked local package sources. All 16 canonical artifact pins were independently compared with actual first-export index179c4fd8b635761a93122e084706494f544bbdb2bd26252ad69e40bd29c8ec13, producer48252778903 attempt1; every pin matches exactly. Mathlib CountablyCompact pins the four facets present in that first index and records the two additional facets only after strict source-bound Lake validation. Both TauCeti companions pin all six facets. The compiler hash remains db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00.

## Provenance and source identity

The requested proof checkout remains distinct from the fallback checkpoint producer. The workflow pins run47847686405 attempt1, controller head f64614af0cc2a54379fab2862e04ef77aa9f0bad and its exact branch, artifact16088073929/name/size/outer digest, and inner archive SHA256 c137f450b4000b03cead9dc0b730827a0efc3e148e4f24c03e497300200132df. The checkpoint’s actual proof source bfc074d2a1d0315987f81e7494186c3c6d6841e8 is checked separately. Controller and proof heads may legitimately differ; neither overwrites the requested JAIN_PROOF_SHA/proof_sha. The common restore tool retains complete inventory, per-file hashes, compiler/platform/configuration, allowed-path and no-links/traversal checks before modifying cache state. The exact inner archive hash authenticates content even though gh run download selects by known artifact name.

Package commits must equal their lock revisions and tracked source trees must be clean. The exporter records exact source and compiler-parsed import-artifact hashes and rechecks stable inputs before packaging. The fallback producer’s run status is not treated as proof acceptance; current source-bound cache-only target validation remains mandatory.

## Paths, variables and syntax

Package companions are restricted to reviewed TauCeti/Mathlib module syntax and matching locked package names; declared source paths must equal constructed paths. Project JainFirst payload paths and package payload paths are disjoint, and duplicate payload outputs are rejected. All 485 initially reviewed project names have ordinary module syntax and their source hashes match. The replacement request needs the same check. Owned NativeLimitUniqueness outputs remain excluded.

No provenance variable is accidentally overwritten: proof_sha, compiler_sha, package_commits, project records and external_records remain distinct from path/value loop variables. Python and YAML parsing succeeded; all five shell run blocks passed bash -n. Permissions remain contents:read/actions:read and persisted credentials are disabled. The workflow writes only its workspace/cache and explicit build artifacts; no credential dump or unrelated file collection appears.

Packet limits remain 100MiB uncompressed per packet and at most16packets, exact packet/member SHA256 inventories and14-day retention. Setup may build the official mathlib cache executable; the requested project proof targets retain the no-build constraint. Local adoption must verify returned workflow/index/member identities, distinguish validated project records from external_records, preserve the null project-validation case, and construct a separately qualified canonical namespace. No action acceptance follows from successful export.

## Initially reviewed fingerprints

- `native-limit-family-cache-export-ba51.yml`: SHA256 `8244552ca58a68da747bbf8c54b4c4c368672fbccaef2bca9db74235c6261081`.
- `native_limit_family_cache_export_ba51.py`: SHA256 `81e44b527f352ca5db58f72d67d8423bbb28765fbf6fb508d26bf28b6bbfd464`.
- `native-limit-family-cache-request-ba51.json`: SHA256 `efae187c9d56e417cdaf62dcfb68bab6758b2643f6f0d6acf8da6e3c730c638d`.

## Final narrowed request and saved-cache controller review

The replacement request is now reviewed at proof commit `f7b8e89d97260a77135add4a31ba1b4b89cdf3c6`: 87 nonowned project dependencies plus the same three canonical package companions. The remote proof commit is present. Every project module name, owned-prefix exclusion and current source SHA256 matches; all three locked companion source hashes and all 16 canonical artifact pins match the first-export inventory independently. The unchanged helper has SHA256 `81e44b527f352ca5db58f72d67d8423bbb28765fbf6fb508d26bf28b6bbfd464`.

The older F409 fallback has been replaced by the exact cache saved on this verification branch by run 48249383041, attempt 1, controller `ba7775cbfae402d363e552e9a5ee70c451301311`, proof `57a9b6e0029f966c64e26fdbb4bba5df2d0d67c5`. The workflow fetches producer metadata and job 148115706494, requires completed producer and successful step 13 with its exact preservation name, restores the exact cache key with failure on miss, and requires the matched-key output equal the full requested key. Fresh GitHub job-step retrieval confirms step 13 succeeded. The saved source-provenance artifact confirms both producer commits and unchanged source inputs; the recovered cache-save confirmation records the identical key. The failed producer proof run is explicitly labeled dependency progress, with no acceptance inference. Standard source-bound no-build rehash and warning-failure validation remain mandatory in the unchanged helper.

Both final workflows parse; all six exporter shell blocks and all nine verification-controller shell blocks pass `bash -n`. The full verification controller differs from the previously reviewed one only in proof pin, workflow-path trigger filter and trailing whitespace. Its contribution scope, fresh compiler/audit gates, stable-source check and evidence collection remain intact. Path filters ensure the two controller updates trigger their own workflows and keep unrelated branch pushes from rerunning them. No blocking review issue remains for publishing these exact controller files.

Final fingerprints:

- Export workflow: `51de314322a90bfc789ad89bc9536aedf16eb23bb49f774c0f52c96704e13c41`.
- Request: `fca65baaa18c31c2e929a910770d12058e1a0967fc7dc55e4dd00fcfe737939c`.
- Full verification controller: `913161df155c5db56e647abb728b04bd542d26666333778ce03b9ff695cbdfd2`.

This review approves the concrete dependency-recovery and verification mechanism. It is not kernel acceptance of the remaining native proof adapters or the action.
