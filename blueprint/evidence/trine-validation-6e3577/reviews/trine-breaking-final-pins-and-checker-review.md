# Final source-pin, helper and third-checker review

Date: 2026-12-07  
Reviewer: gap_selection

## Decisions

**Final executable helper: PASS**, SHA256
`303901c3ae7b127a081c88b9a4f406b211e761b1d4020de21c178a16a017406f`,
with sole matrix source
`46f2574f762ab1a9e8383428955e9bc66b640f3f`.

**Final additive third artifact checker: PASS**, SHA256
`fb06a13997183c6103a4d1e7c0a41b8000f08d2c5f8affd4bc15ca3cd62e745c`.
The source and control pins are both filled. The only change from the initially
reviewed checker at
`b4b39207e1d5d58fc6c86c68ba07808d17ebcf700ecbb76e05506fcb28c4644f`
is replacement of its control placeholder with the independently approved and
published helper SHA256. Reversing that sole replacement reproduces the exact
initially reviewed checker hash.

Neither decision is a Lean execution result, an artifact acceptance, or a
formalized-action status.

## Independently verified published source

I fetched the published commit, its comparison with the retained-selection base,
and the critical file contents through the read-only authenticated GitHub
connector.

The published commit
[46f2574f762ab1a9e8383428955e9bc66b640f3f](https://github.com/gexahedron/unit-vector-flows-lean/commit/46f2574f762ab1a9e8383428955e9bc66b640f3f)
has sole parent `4fe6c4d17317153836fca57d25b9fa157101e94f`.
That parent has sole parent
`49007d9d917813ecb02bab076f95806765472c1f`.

The authenticated
[comparison](https://github.com/gexahedron/unit-vector-flows-lean/compare/49007d9d917813ecb02bab076f95806765472c1f...46f2574f762ab1a9e8383428955e9bc66b640f3f)
reports the exact required merge base, two commits ahead and zero behind.
All changed paths are additions. The final commit adds only
`ci/lean/validate_trine_breaking_6e3577.py`.

Published wrapper SHA256:
`b3c828d27c1401b67c8c53d1a9e51ed7df9dbb553d011d1005d8cac5d3555a31`.
Its Git blob is `49ff507c1af22836a6eecfc2812f5c78e4bd66c7`.

I independently rehashed the published bytes of all five breaking Lean modules,
all five inherited selection Lean modules, the breaking manifest and the common
driver. Every hash matches the reviewed profile. The compatible old common
driver is preserved at SHA256
`058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41`,
Git blob `55c8876f993cbe6f9e2cff80b95c30e3c0c565dd`.

The complete path/hash/blob results and ancestry metadata are preserved in
`trine-breaking-published-source-verification.json` beside this report.
That file contains source verification, not compiler receipts.

## Final helper bytes

The final helper differs from the previously approved draft only by replacement
of the conspicuous source placeholder with the published commit above.
Replacing that one occurrence back with the original placeholder reproduces
the exact previously reviewed draft SHA256
`b2a390b8b98808610504ef9195017453410b874fbf2ab6bfaf19c6ecd172e7fd`.

The matrix contains exactly one job, index-two-breaking, at that immutable pin.
YAML and embedded Python parsing both pass. All reviewed trigger/head guards,
read-only permissions, checkout verification, actual executed-workflow capture,
fixed comparison base, cache order, fresh-owned checks and bounded export remain
unchanged.

This closes the earlier draft-only pin condition. The helper is now published as
[ffbd62bf960e37dcd9c5e17edd38fa3e487c14a8](https://github.com/gexahedron/unit-vector-flows-lean/commit/ffbd62bf960e37dcd9c5e17edd38fa3e487c14a8).
I independently fetched the workflow bytes at that commit and confirmed the
approved SHA256 and Git blob `cbb0678814c0b8307f9d1d1ca51ac664b58d0451`.
The publication commit modifies only the helper workflow.

Actual run acceptance still needs authenticated source/control/event identities
and exact-job artifact review. The published helper commit is not automatically
the future run's actual workflow or event commit; those identities must be read
from the real run. A source-control approval does not predict the run's result.

## Additive third artifact checker

Reviewed files under `reviews/evidence_review/`:

| File | SHA256 |
|---|---|
| review_trine_breaking_evidence.py | fb06a13997183c6103a4d1e7c0a41b8000f08d2c5f8affd4bc15ca3cd62e745c |
| test_breaking_evidence.py | 9ae0d220ea7206abdb270935f64bfa1667b020ae54b2ea50f7b902f036fbbf13 |
| README-breaking.md | 7f05793f0b59934a84bf4dbbd5bdf785fa972715729ceac913f4b708091ee27c |

I compared the complete new checker against frozen first-two checker
`bb2579da7b18a9607591b157ee6dbe03d0dc497a012c8899df792f3ca2b38a44`,
which remains unchanged.

The differences are the sole third action/source/manifest profile, third wrapper
hash, fixed selection base, fixed inherited selection source hashes, third
audit marker, and fail-closed publication-pin guard. The reviewed archive
integrity, external identity, compiler/configuration, six-part output, import
freshness, companion, normalized-path, complete checkpoint-pin and Check-last
logic remains unchanged.

The plan must state both `base` and `comparison_base` equal to the exact
retained-selection parent. Matching only one field is insufficient.

The stable source inventory must contain all five third source hashes and all
five inherited selection source hashes, plus the exact inherited selection
manifest. Supplementary upstream maps cannot override these fixed hashes.
Inherited selection modules do not become newly owned roots in the third action.

## Mandatory third audit schema

I compared the checker profile directly against the actual required-head list
and output schema in the reviewed third Audit.lean. An independent source
inventory matched all sixteen name/origin/kind triples:

- Isolation: one required theorem;
- Profiles: seven required heads;
- Breaking: eight required heads;
- total: thirteen theorems, one definition and two inductive structure heads.

The full typed schema is selected by the fixed third profile. AXIOMS, ORIGIN,
PUBLIC and TOTAL rows have mandatory field sets. Missing allowed_axioms or
PUBLIC rows cannot downgrade to the equation schema. Public types and their
fingerprints are required, as are actual-origin counts, exports and the allowed
recursive axiom subset. Private and generated actual-origin declarations remain
inside the census.

The exact expanded `Check.original_action_expanded` source is fixed and required
last. Its separately reviewed mathematical contract preserves the original
datum, retained weight, subsequence, centres, profiles, full endpoints, actual
indices and native isolation.

## Tests and acceptance limit

All six supplied third-checker tests pass when independently run, including a
fresh rerun after final control-hash replacement. During initial review I also
exercised the actual review entry point with synthetic stubs to confirm rejection
of a wrong base, rejection of a wrong comparison_base, and rejection of the
then-unfilled control hash before opening any archive. All three cases passed.

These are synthetic rejection tests, not Lean execution evidence. The final
control hash now comes from the independently approved and published helper
bytes. Future external context must independently authenticate the exact third
matrix job, successful job conclusion, archive digest, run and attempt, actual
executed control commit/blob, event commit and source pin. No such context may
be copied from the ZIP and then treated as independent authentication.

No repository source edits or GitHub writes were made during this review.
