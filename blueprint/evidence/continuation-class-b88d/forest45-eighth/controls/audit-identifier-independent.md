# Independent paired review — isolated topology and forest audit alpha-renames

**PASS for both source-only candidates. No branch change, activation, rerun or execution acceptance is authorized or claimed.**

I independently fetched both complete old/new source pairs and the author receipts, checked whole-file forward and inverse transformations, read the affected lookup/collection control flow and unchanged audit gates, and independently counted and compared every scope array. No correction is requested.

The trigger is the actual geometry parser failure in `fc14de319b8c5f346a7a7bd4105b65272a24de5c`. The read-only copied-token finding is `1a4fc19c48c60144a913b82f34e33c2a54eebadd`. Neither source review asserts a new topology or forest emitted failure.

Independent machine report: `d5f63702cc49e56015014ae8b390551d0b3d257a`.

## Topology candidate — remains unactivated

- Original: `f1ab8c928d749589a4c34e370a4e4464c7208638`.
- Candidate: `8086132c37044858ef4d5747987cf64c73de6a1b`.
- Author owner/machine: `a2d4cf3cca91fd2a732e87b093ee79d41ff93651` / `09e857768ca58694a877e0270d7ff0a71ef97cad`.
- Candidate SHA256: `9212bb4455d3833023f5d827936c20ba28b9cd789bd75a683f67c3412dbb1970`; 33,371 UTF-8 bytes.

Exactly six code tokens change from `matches` to the previously absent `resolvedNames`, at lines 187, 194, 196, 312, 319 and 321. These are the two named-private lookup bindings and their four uses. The same full-environment fold, logical source-name/actual-owner predicate, uniqueness test and selected declaration are retained.

All **15 owners, 45 required public declarations (39 theorems and six definitions), six public material definitions, one private material definition and 14 mandatory private-type obligations** are exact. The seven-body / 16-fresh-root scope is unchanged. All 31 imports, options, strings and six output statements are identical. The complete audit engine also matches the already independently reviewed geometry engine after stage-name substitution alone.

The complete actual-origin/recursive-axiom/summary tail remains exact, SHA256 `3f1b11324796cb80f11134df4603f31cfaa0ffcd37b6cd76ebad9639fb8b0eb1`.

## Forest candidate — reserve only

- Original: `084b21b43e2e46aa9eec42567d56bfadff6f9bb2`.
- Candidate: `349ef66b1c942441745506b3730151e09aaf21f1`.
- Author owner/machine: `f2c98acfbcb7de0685cdeb6f45f856752848f33e` / `c2a2e57996c6bd19c1414ab99230bf9324fa3dfb`.
- Candidate SHA256: `19d5f7fe7f456c40748a0a3a575235676d917d1d967e7037fdbbbb28f440b370`; 66,961 UTF-8 bytes.

Exactly eight code tokens change at lines 556, 563, 565, 585, 594 (twice), 596 and 598. The first group renames the private material lookup binding. The second renames the mutable anonymous-instance candidate array and all its uses. The separate `matchesClass` predicate is untouched. Its class-head test, iteration/update order, uniqueness and private-instance checks remain the same. The new identifier was absent, so the local rename introduces no capture.

All **45 owners, 138 required public declarations (118 theorems, 19 definitions and one inductive), 34 material bodies (19 public, ten named-private and five instances), 20 generated state members and 19 ordered projections** are exact. The 46-fresh-root scope is unchanged. Constructor identity/field-count and registered projection identity/index checks remain intact. All 91 imports, options, strings and six output statements are identical.

The complete actual-origin/recursive-axiom/summary tail remains exact, SHA256 `e1f8f0fa33381c1af0ca9ead12c9e28a9debfbd0fe87429619a76ccedbda0aca`. A direct file read at forest source `a3492f0be0d14dac68662aea4504881d12eef43b` confirms the original `ConservationForestB88dAudit.lean` is still blob `084b21b43e2e46aa9eec42567d56bfadff6f9bb2`; the reserve candidate is not represented as the executing source.

## Shared gate preservation and limits

Every public/actual-origin declaration still undergoes actual owner, visibility, kind and complete closed-type checks. Every required material definition retains complete closed-body rendering and coverage checks. Duplicate declarations, open terms, incomplete renderings and unexpected recursive axioms remain rejected. The allowed recursive axioms remain exactly `propext`, `Classical.choice` and `Quot.sound`; fingerprints and all emitted JSON record schemas are unchanged.

No implementation contracts, material definitions, manifests, validators, workflow/ref/branch, blueprint status or audit scope were changed by this review. No fixtures, test reruns or new compilation were performed. Topology remains unactivated and forest remains a reserve patch; actual terminal execution evidence remains authoritative.
