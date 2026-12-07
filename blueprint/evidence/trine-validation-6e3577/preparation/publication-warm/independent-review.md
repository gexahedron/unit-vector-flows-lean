# Independent review of the publication cache warming template

Reviewer: agent `/root/build_environment`. Author: agent `/root/gap_selection`.
This review did not edit the warming implementation, its tests, or its template.

**Result: structural control review PASS.** The template intentionally contains
unresolved external trust pins and is not approved for execution until those
pins and the final rendered workflow receive exact review. This is dependency
transport review, not Lean compilation, proof acceptance, or publication.

## Exact reviewed bytes

All paths below are under `reviews/publication_warm_6e3577/`.

| File | SHA256 |
| --- | --- |
| `warm_control.py` | `253a2570cd71e639996574be9736c84c41c3cad57241188d3f556d56fd5b5d8f` |
| `pins.template.json` | `29f23578e849de6a1a2dc4b5fc7a46daff110bd114337c55b169a5be2c539b95` |
| `render_workflow.py` | `9ffcdf9fa16508281462d88dc16f8e8864a7034ec35b4f047bcc76c254d2af79` |
| `trine-publication-warm-6e3577.template.yml` | `183bb6ed85f53e81acd8288a4f1b9a2292f27c793d65837d29a2487f121b0c78` |
| `test_warm_control.py` | `fd6d50bb1fe4af45f1c7849ddd5d7cc9d3c9900215b8a9acbb43eabaf3211968` |

The reviewer separately fetched both observed main files through the GitHub
connector at immutable commit
`17d2dbaa48f44af3feefa65c4b9b01af8035faec` and compared their full text to the
local snapshots. Both matched:

- `tools/lean/ci.py`, SHA256
  `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be`.
- `.github/workflows/lean-ci.yml`, SHA256
  `1810ad87399d2b1814c2b6eed86401532c14db881e8d9961d6db48a500982c45`.

This authenticates that snapshot only. It does not claim that the final
publication base will still be that commit.

## Findings

The template's expected 15 small provenance members exactly match the reviewed
exporter layout. Its three portable members likewise match:
`checkpoint.tar.gz`, `checkpoint.tar.gz.sha256`, and `producer-summary.json`.
Exporter/original-producer identities, summary structure, uploaded portable
artifact receipt, compiler configuration, and common checkpoint schema are
compatible. The source commit is deliberately distinct from actual executed
workflow and event identities.

Trust inputs are fixed in the reviewed pin file, supplied externally after
authenticated GitHub evidence review. Missing placeholders fail before network
or restoration work. Exact exporter run/attempt/job, workflow bytes/blob,
artifact IDs/digests/sizes, reviewed summary bytes, inner archive digest, metadata
digest, file count, and unpacked size are checked against these pins. The
original cache producer is retained in the authenticated provenance chain.

Archive reading is bounded. ZIP names must match the exact expected set; extra,
missing, duplicate, traversal, encrypted, symlink, directory, unsupported
compression, and oversized members are rejected. The portable summary and
checksum sidecar must match the independently authenticated provenance and
pins. The actual inner archive is streamed and hashed.

The tar header permits only the fixed ABI cache prefix. The unchanged, pinned
main `restore` function then checks the complete tar inventory, member types,
hashes, compiler/platform/configuration, and destinations before modifying cache
files. This prevents its general support for `runs/` entries from importing
fresh proof outputs in this use. The resulting cache inventory/count/size is
checked after restoration. Source and compiler identity are stable throughout.

The initial publication branch must be an exact owned same-repository draft PR
against the pinned main base. Its sole diff must be the new temporary workflow.
The checked-out head and actual executed workflow bytes are compared. No proof
source edits, alternative cache namespace, or changes to shared CI controls are
performed. The saved `lean-v1-<ABI>-...` key fits the observed generic main
workflow's restore prefix, and cache metadata must identify the saved entry in
the current PR's scope. Provenance upload requires successful bounds-checked
finalization.

The workflow must be removed when the actual contribution and one-action
manifest are added to that same PR. Ordinary CI and fresh owned-root/audit/Check
validation remain mandatory at the final contribution source.

## Independent verification

The reviewer reran all 14 provided tests successfully, including the actual
observed common restore implementation on a temporary cache with a synthetic
compiler identity. That integration verifies correct restoration and rejection
of rogue `runs/` entries, checksum mismatch, and symlink tar members before
changing an existing cache. It does not execute Lean or use a real checkpoint.

The reviewer also created a separate temporary real Git repository with the
observed common/workflow files and exact three configuration files. Four scope
cases passed independently: a sole added owned workflow was accepted; a changed
base, a non-draft PR, and an additional proof-file diff were rejected. These
checks made no network requests and modified no shared checkout.

## Remaining release gate

The original selection job and cache save must finish successfully; its evidence
artifact identity must be authenticated. The separate exporter must then run
successfully under its reviewed final control, producing externally authenticated
small and portable artifact identities. The exact final pin substitution,
current main snapshot, own publication branch, and rendered warming workflow
require a final independent review. No placeholder may be filled by trusting the
artifact under review alone.

## Final small-diff review

The final source revisions above preserve the previously reviewed restore and
provenance logic. Checkout adds the official `actions/checkout@v4`
`filter: blob:none` input while retaining the full commit graph. The reviewer
independently read that action's published input schema; partial clone filtering
is supported. Required checked-out objects and ancestry checks remain
Git-authenticated.

The downloader now exclusively creates its `.partial` file before entering the
cleanup block. An existing partial is refused without deleting another
attempt's bytes. The reviewer inspected this exact delta and independently
reran the new preservation regression plus the embedded-source/YAML/shell
workflow test: both passed. Earlier 14-test and real-Git scope results are
unchanged; no broad rerun or compiler execution was needed.

The final README, SHA256
`2e56482975ea873d3cde6dc85a58724ad683f9526b240be02a967f67807fbf33`,
retains all external pin and actual-execution qualifications. The structural
PASS now applies to the final hashes in the table, with the same unresolved
release gates.
