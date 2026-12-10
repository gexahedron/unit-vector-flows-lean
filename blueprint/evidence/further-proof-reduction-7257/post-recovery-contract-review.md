# Fresh post-recovery independent contract and source review

## Verdict

**ACCEPT the reviewed integration snapshot.** This is a new executable source/metadata review after the environment reset, not a reconstruction of an interrupted check. The independent mathematical review of four Newton/slice deductions remains in `external-newton-review.md`; separate reviews cover the other seven deductions.

The baseline is exact upstream commit `0de5c122393fa1a0a7ad9e4b5f973a2b122d461c`. All three baseline metadata files used by this review were compared byte for byte with their Git objects at that commit. The recovered checkout HEAD when checked was `add5b744bf43e6a5116b84cd5961de65d7d625a1`; the reduction was present in the working tree. This receipt identifies the actual reviewed file hashes below and does not imply that later files are automatically covered.

| State | Active actions | Proved | Open | Conditional |
|---|---:|---:|---:|---:|
| Exact upstream baseline | 733 | 613 | 108 | 12 |
| Reviewed integration | 722 | 613 | 97 | 12 |
| Change credited to this reduction | −11 | 0 | −11 | 0 |

There are exactly eleven retired Open IDs, zero new active IDs, zero promotions and no changed status among survivors. All twelve Conditional nodes remain exactly equal to their upstream node records, including their input lists, hypotheses and witness data. The peer changes to `continuation-maps--breaking-preglue-closeness` (Conditional) and `cylindrical-continuation-energy` (Proved) are preserved exactly. They are already in the baseline and receive no credit in the eleven-action reduction.

## Exact retired set and preservation

- `collar-coverage--disc-slice-closeness`
- `continuation-homotopies--composition-coherent-corrections`
- `continuation-homotopies--composition-collar`
- `continuation-homotopies--end-breaking-coherent-corrections`
- `continuation-homotopies--end-breaking-collar`
- `continuation-homotopies--end-breaking-total-energy`
- `continuation-homotopies--identity-collar`
- `continuation-homotopies--parameter-boundary-topology`
- `continuation-maps--boundary-gluing`
- `continuation-maps--breaking-slice-closeness`
- `strip-gluing`

Every retired catalogue node equals its exact original upstream node. The archival history preserves all 34 original affected node records and all corresponding source-audit contracts: eleven retired nodes plus 23 consumers whose direct prerequisite lists changed. No Lean file is changed relative to the upstream baseline.

The graph has no dangling prerequisite, duplicate active ID or cycle. For every one of the 722 surviving actions, its new ancestor set is exactly its old ancestor set restricted to the surviving actions. Thus removal of the intermediate direct-deduction nodes has not dropped a surviving geometric or analytic premise. There are exactly 23 direct prerequisite rewrites. Every surviving assumption text and selected-witness record is unchanged.

The active catalogue agrees exactly with the active milestones, not merely by ID or status. The complete-source-audit's active node, edge and status counts agree with the actual graph.

## Three visible producer-contract corrections

The only changes to surviving mathematical node records beyond prerequisite rewrites are the `statement` and `evidence` fields of these three nodes:

- `continuation-homotopies--composition-equation-continuity`
- `continuation-homotopies--end-breaking-equation-continuity`
- `continuation-homotopies--end-breaking-source-identifications`

For each correction, the JSON `before` is exactly the upstream full node, `after` is exactly the current full node, and the before/after source-audit contracts exactly match the corresponding upstream/current records. Both recorded action digests recompute correctly. Status, prerequisites, source paths, assumptions, titles, grouping and selected witnesses are unchanged.

The composition equation now has a threshold and positive radius chosen before the retained configuration and base neck. The pulled equation is jointly continuous on a neighbourhood of the base neck times the closed ball in the original fixed source, with the original L4 target realization and norm. The common ball lies inside the retained coordinate region, the gauge is identity at the base, and the Newton radius is chosen strictly smaller. This supplies continuity at the selected zero; a separately chosen arbitrary radius at each neck did not guarantee that.

The end-breaking equation says the same for the **original product source**, explicitly `(X_(e,a) × ℝ)` with `||(y,sigma)|| ≤ rho`. The state gauge is extended by the identity on the original homotopy displacement. Every image pair stays in the original joint coordinate region and sigma interval. The contract no longer asks for continuity in the neck of the state derivative or chosen inverse operators. The actual pointwise differentiability and joint nonlinear remainder remain with their original producers.

The end source-identification contract explicitly asks for forward and inverse coefficient fields and their longitudinal/transverse first derivatives to vary in the bounded-function norm, exactly as encoded by `ContinuousWeightedSourceGaugeFamily`. The already formalized weighted raw-jet operator constructions then provide continuous norm readers and locally bounded inverse gauges. Pointwise coefficient continuity is not substituted for this stronger required topology.

These are the precise corrected inputs accepted in the independent Newton review. They do not add a new Open action or a new Conditional hypothesis. Native-map continuity and regional value uniqueness remain Open. No fixed smooth physical readout, kernel-preserving source gauge, derivative-in-neck continuity or compactification identification is silently assumed.

## Fresh source and digest checks

The complete source fingerprint dictionary is **exactly equal to the upstream dictionary**, with all 3,248 entries preserved. Every one of those 3,248 actual files exists within the repository and its freshly computed SHA256 equals the recorded fingerprint. There are no missing files or mismatches.

All 722 active action digests were independently recomputed using the existing builder's documented rule: remove only the four generated presentation fields `sources`, `mathReferences`, `mathContext` and `mathReferenceNote`, then hash the Unicode JSON record with sorted keys. Every digest matches. The source-audit contract IDs cover exactly the current active IDs. All actual cited and checked source paths are fingerprinted, and every surviving `sourceChecks` list is unchanged. Unaffected source-audit records are exactly unchanged.

The Lean toolchain, Lake configuration and dependency manifest are byte-identical to the exact upstream Git objects. The three blueprint validator/layout implementation files bound by the migration receipt are also byte-identical to upstream. The seven review-file hashes pinned by the migration, together with the reduction specification and patch hashes, match their current files.

The migration receipt now clearly labels its own hashes and unchanged-statement claim as the **pre-correction migration stage**. This fresh receipt covers the actual combined source/contract state after all three corrections. It does not interpret earlier stage hashes as hashes of the final corrected files.

## Reviewed snapshot hashes

| File | SHA256 |
|---|---|
| `blueprint/milestones.json` | `e87497f773fbd74cfbbb077019dcb8251defd2630008a24f8a605bcb95b43613` |
| `blueprint/atomic/catalogue.json` | `b0129fd119e9457cfb19581d5a3fe9e0d324bb4e2598804571f8f7b92b2240dc` |
| `blueprint/evidence/complete-source-audit.json` | `5b09b02863785ce75c6d2c61ba9077d75ce9e7d4e4a7b553916aff9838d298f1` |
| `blueprint/evidence/further-proof-reduction-7257/continuity-contract-corrections.json` | `22c461e9143bebdca5e2dcb768a79d43553aa3a38a765ec69a52627b201c0e3f` |
| `blueprint/evidence/further-proof-reduction-7257/external-newton-review.md` | `8bb151ccd74359da759e36721f34547ddb929f99359594dc37a21770263b5473` |

Canonical source-fingerprint dictionary SHA256: `98c5624b2ab7ab9f2fff06bf8d64c4c7663043bcaf69a8f4719aeeadbcb7dc31`.

The manuscript TeX present at this check had SHA256 `0951cb65ba9996798a4a51ab02629262e0db7789342b7912cc692a5b6db6ce14`. That value is recorded only to identify the surrounding snapshot; this receipt does not certify its PDF rendering or reference index.

The machine-readable companion is `post-recovery-contract-review.json`. The executable independent checker is `check_post_recovery_contract.py`; it reads production files and writes only this review directory. All checked input hashes were stable throughout the check.

## Scope

This accepts the source preservation, action accounting, prerequisite preservation and exact three mathematical contract corrections in the identified snapshot. It also confirms that the rebuilt metadata honestly retains the twelve existing Conditional actions. It is not a Lean compiler run, a fresh proof-acceptance gate, a PDF/rendering audit or a certification of later HTML/reference outputs. The substantive mathematical retirement arguments are documented in the independent reviews, and all remaining original analytic and geometric producers retain their existing statuses.
