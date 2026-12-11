# Seeded validation controller: source review and launch

This record preserves source-level controller review and launch metadata. It is
not a successful compilation, artifact reception, mathematical audit, or
blueprint acceptance.

## Reviewed change

The proposed workflow is preserved beside this record as
`lean-ci-seeded-440d.yml`. Its exact destination on the separate validation
branch is `.github/workflows/lean-ci.yml`.

- Size: 9,164 ASCII bytes.
- Git blob: `0b055382a61be8126778a9fcceb464c5e171977b`.
- SHA256: `4ab226d0c55857bf010107334f6d35fdd463a244e18da3638bf9bfc9be4cd0f6`.
- Original common workflow blob: `d752b461f36e8ae883fd45f6b03cb2c743ed498a`.
- Exact predecessor controller used for the fallback:
  `dda7ee7ec9f96cbe5845cabf24fb61ffce07351f` at PR #134 source
  `ce64be11f681e2d7f4a14d503af8c8fc723df174`.

An independent reviewer inspected the full YAML and diff. Only the dedicated
cache restore/save prefixes, cache-restore step identifier, and authenticated
full-checkpoint fallback change. The automatic expected 65-root plan, common
ci.py, shared compiler gate, compiler flags, read-only contents/actions
permissions, and standard checkpoint packaging remain unchanged. The
predecessor fallback is copied with the has-roots guard and this task's temporary
directory prefix. No broad runner cleanup was introduced.

The local workspace then went offline and its connection failed. Root
reconstructed the exact YAML through GitHub. GitHub's created blob matched the
independently reviewed Git blob above before any new ref was created.

## Authenticated main baseline

The independent reviewer checked the provider's artifact listing and successful
main producer:

- Artifact: `16223281123`, `lean-checkpoint-1`.
- Producer: run `48169698680`, attempt `1`, successful main push through the
  standard Lean CI workflow.
- Producer source: `8dff0128950400292d98f16e584be93e058ac31e`.
- Outer ZIP: exactly 3,599,096,777 bytes.
- Outer SHA256:
  `c2d351c71d4fe6482ae076447b46f9e58688d7022c5d13c359dcbd321bcb581f`.
- Provider reported the artifact unexpired at review.

The workflow authenticates the complete outer ZIP before fixed-name extraction.
Its authenticated inner checksum is passed to the unchanged common restorer.
The outer ZIP is deleted before restoration stages the unpacked cache. Cache
restoration grants no proof acceptance.

No separately gated raw evidence archive from PR #134 is fetched or republished.
The two compressed copies may temporarily require about 7.2 GB. Thereafter,
storage is the inner gzip plus the unpacked cache; the exact unpacked size was
not available from provider metadata. This is the inherited restoration order,
not a claim of an executed disk-capacity check.

## Separate validation launch

[Draft PR #197](https://github.com/gexahedron/unit-vector-flows-lean/pull/197) is
explicitly **VALIDATION ONLY: DO NOT MERGE**.

- Branch: `codex/continuation-native-seeded-440d`.
- Head: `78b21a389840ad4d3e9432e2c457326308dbb451`.
- Parent: `81813f3ac8e508a9a56ffdab97237cec4ae86643`.
- Head tree: `fb8f58662ff3a75140aba26a67a319a697de15c2`.
- Base at launch: `3743428f6731f92240cbec759b8eb67904d9543e`.
- GitHub prospective integration:
  `9e637780683e2703976fe577693334f62679276a`.
- [Workflow run 48433059255, attempt 1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48433059255).
- Initial run state: queued at 23:42:50 UTC on 9 December 2026.

The sole head delta from its parent is the reviewed workflow. All eight owned
sources remain those at `d66911d240fa17ae910f449fdb7a54b0c1396c82`; all 57
upstream source blobs remain those at `ce64be11f681e2d7f4a14d503af8c8fc723df174`.
The actual runner checkout, executed plan, new integration source cone,
workflow SHA, compiler results and received artifact still need verification.

Earlier validation PR #196 and run `48425469848` are untouched. That run's cache
step completed in zero seconds, consistent with a miss, and its build continued.
The exact cache result was not available from the live log endpoint at launch;
no particular compiled root or cache key was inferred from the step duration.

## Timing and acceptance limits

Historical successful run `48302958398/1`, job `148299818894`, took 35 minutes
40 seconds overall; its incremental build and 57-root fresh checks took
30 minutes 51 seconds. That historical run hit its dedicated cache and
**skipped the fallback**. Those observations do not establish the fallback's
download or restoration duration or the new run's duration.

The primary contribution remains PR #190. Its action remains Open with the
original three prerequisites. Both validation branches are excluded from
merging. Full compiler, actual-type/contract-body, exhaustive actual-origin
Std3, source/import/output evidence and current-main integration review remain
necessary.
