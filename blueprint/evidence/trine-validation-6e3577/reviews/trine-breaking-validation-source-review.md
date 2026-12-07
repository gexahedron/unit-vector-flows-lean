# Independent review: third trine validation controls

Date: 2026-12-07  
Reviewer: gap_selection  
Author: build_environment

## Decision and exact bytes

The new breaking wrapper passes source review. The candidate helper passes
structural draft review only. It is not approved as a runnable validation
workflow while its proof pin remains unfilled.

| Artifact | SHA256 |
|---|---|
| ci/lean/validate_trine_breaking_6e3577.py | b3c828d27c1401b67c8c53d1a9e51ed7df9dbb553d011d1005d8cac5d3555a31 |
| reviews/breaking_validation/trine-pins-breaking-6e3577.yml | b2a390b8b98808610504ef9195017453410b874fbf2ab6bfaf19c6ecd172e7fd |
| reviews/breaking_validation/test_breaking_scope.py | 651816498770fb89f0967cf5a0e3eb178c20d5f901470e4f37caf937667536bb |
| ci/lean/contributions/trine-index-two-breaking-20261207-6e3577.json | 57d24fcf0d63c3f8da7633f59de19b302252725281a025324a01a43cb002627f |

The ci paths are within the isolated repository; the reviews paths are relative
to the enclosing scratch session. The candidate helper is intended to be
published at the existing PR96 helper path,
`.github/workflows/trine-pins-6e3577.yml`.

## Wrapper comparison and scope

I compared the complete new wrapper with frozen
`ci/lean/validate_trine_6e3577.py`, SHA256
`ce8a0e93e06226999a6fcf183ac89a65636e8559dcedd5c382c19b1732d849d2`.
The only changes are the sole third-package prefix, fixed breaking manifest path,
fixed retained-selection comparison base, default/explicit base guard, and
comparison-base ancestry check.

The base is exactly
`49007d9d917813ecb02bab076f95806765472c1f`.
A moving main reference cannot replace it. The unchanged common planner computes
the actual Git merge base, which the wrapper requires to equal that same fixed
commit. Thus a branch that does not descend from the retained-selection parent
is rejected.

The selected manifest names exactly the index-two-breaking action, implementation
roots Isolation/Profiles/Breaking, and audit roots Audit/Check. The inherited
selection manifest may remain present without joining the owned scope. All owned
roots must lie in the breaking prefix, and the common planner's full changed-Lean
scope must equal the manifest roots. Inherited Lean changes and configuration
changes therefore cannot be silently ignored. Check remains last in the plan.

The original fresh-namespace exclusion, six-part output receipts, inherited
dependency handling, compiler/input stability checks, checkpoint authentication,
bounded owned-output export and source inventories are byte-for-byte unchanged.

The published proof pin must retain the old common driver with SHA256
`058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41`.
This wrapper already creates and seeds its private namespace. Substituting the
later merged common driver that also owns fresh seeding is outside this review
and is not a compatible silent update.

## Helper structure and provenance

The helper keeps the same PR path filter, main target, exact helper-head guard,
same-repository requirement, read-only permissions and checkout without persisted
credentials. The matrix contains only the breaking action. Existing validation
runs are not cancelled: the unchanged concurrency group has
`cancel-in-progress: false`.

The immutable proof checkout is compared with the matrix source value. The
workflow records its actual executed control commit separately from source and
event commits, fetches the workflow bytes at that control commit, validates their
Git blob identity, and exports those bytes and identity records. All these
provenance steps are unchanged from the reviewed helper.

The cache lookup order is:

1. compatible progress for this exact breaking proof pin;
2. compatible progress for the fixed retained-selection parent;
3. other progress under the same compiler/configuration ABI.

If no cache matches, the same pinned checkpoint is fetched and authenticated.
Caches remain dependency progress; fresh owned roots and the audit/contract
checks are still required. Evidence and cache keys remain source/run/attempt
specific, and no full dependency checkpoint is uploaded by this helper.

The matrix pin is deliberately the conspicuous string
`REPLACE_WITH_BREAKING_COMMIT_CONTAINING_REVIEWED_WRAPPER`.
It has not been substituted with an assumed or guessed commit. The final
published wrapper-containing source commit, its ancestry and exact source tree,
and the resulting helper bytes must receive a final pin review before execution
approval.

The already reviewed offline checker supports only the two earlier proof
profiles and their frozen helper hash. It must not be used to accept a third
artifact by relabelling it. Third-artifact acceptance requires its own fixed
source/control profile and the same independent authenticated external context.

## Independent validation

I independently ran all five supplied scope tests successfully. They exercise
the exact breaking manifest while the parent manifest remains present, rejection
of a moving-main base, rejection of a nonancestor comparison, rejection of an
expanded inherited selection scope, and rejection when the breaking manifest is
absent.

The unchanged namespace/receipt self-test also passed. It checks exclusion of
cached owned outputs, preservation of originals, rejection of cached owned
imports and rejection of an incomplete output set.

I additionally ran four isolated integration cases using real temporary Git
repositories and the unchanged common planner, rather than a mocked planner:

- a valid descendant yields exactly the five breaking roots with Check last;
- an actual tracked inherited Lean change expands the common plan and is rejected;
- an actual configuration change forces whole-project scope and is rejected;
- an actual branch whose merge base precedes the selection parent is rejected.

For these disposable Git fixtures only, the wrapper's base constant was rebound
in memory to the fixture's actual base commit. No repository source was edited;
the production literal base was separately checked. All four final cases passed.

The candidate helper parses as YAML, its embedded Python parses successfully,
and its single matrix entry still contains the exact placeholder.

These checks execute no Lean and validate no published proof pin or Actions
artifact. No GitHub writes were made during this review.
