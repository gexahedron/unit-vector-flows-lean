# Independent review: optional failed-progress checkpoint fallback

Status: source/donor review PASS for a future necessary retry only. This proposal has not been applied to an active workflow or executed. It does not change the currently running corrected validation or grant proof acceptance.

## Reviewed immutable inputs

| Item | Git blob | UTF-8 bytes | SHA-256 |
|---|---|---:|---|
| Previously reviewed controller | `0b055382a61be8126778a9fcceb464c5e171977b` | 9,164 | `4ab226d0c55857bf010107334f6d35fdd463a244e18da3638bf9bfc9be4cd0f6` |
| Optional controller | `27c6495727a9ac32daf722f83989fa822e599d8e` | 9,182 | `eb11570461036795e61c626a562fe022b32f1a12017568bd802ea75c6decbddc` |
| Proposal/provenance note | `d8ea4814952080ee1826b670ee8d2f6d223e1c93` | 3,788 | `105afc88f026a52bf4bee10d33a7907768ce6bf09cfea6ccf359d32b06cc8386` |

All three complete strings were independently fetched from their immutable Git blobs and hashed. The two controllers have the same line count, with exactly eight changed lines: three occurrences of the owned cache prefix; the donor artifact ID, outer ZIP size and outer ZIP digest; and two provenance comments. Every other line is identical, including line endings.

The new prefix is `continuation-native-440d-progress-48433059255-1-`. The comments accurately identify an owned failed-build checkpoint at integration `9e637780683e2703976fe577693334f62679276a`; they do not describe it as a successful main proof build.

## Donor metadata independently verified

GitHub's run metadata reports run `48433059255`, attempt `1`, completed with conclusion `failure`, provider head `78b21a389840ad4d3e9432e2c457326308dbb451`, using `.github/workflows/lean-ci.yml`. Its artifact listing contains the expected unexpired `lean-checkpoint-1`, ID `16351122644`, exactly 3,630,425,301 bytes, digest `sha256:3ce10c5b37080decb58e209720f53ca4c8abd4bbe7502850eb8b6074b0af6170`. These values agree with the proposed constants.

The complete earlier diagnostic log was already independently verified against a direct provider fetch in review blob `3ab63c41551a175a418f6bc934dd92c4df460a5a`. It documents the original EquationAdapter signature timeout during the incremental build, before fresh checking started. The proposal note preserves that status and explicitly identifies inner-archive counts/digests as log observations, not a new archive inspection. No donor archive was downloaded for this review.

## Unchanged verification and acceptance

The automatic planner, contribution discovery, actual-root selection, build/fresh-check conditions, compiler and resource flags, common `ci.py`/gate invocation, permissions, concurrency, cache paths, packaging and upload format are byte-identical to the previously reviewed controller. No root count is hard-coded by this change.

The fallback still verifies the complete outer ZIP size and SHA-256, requires the exact two-member inventory, rejects linked/directory/encrypted members, validates the checksum authenticated by the outer archive, deletes the outer ZIP before staging, and calls the unchanged common restorer with the inner SHA-256. Existing compatibility and inventory checks are not bypassed.

A failed donor supplies reusable progress only. It does not establish any corrected theorem or fresh-root result. Any future use must bind its actual integration and plan, retain every real root/receipt, and complete the normal fresh checks and independent type/axiom review. The current corrected producer and its unresolved actual plan scope remain unaffected.
