# Independent frozen-baseline validation source/control review

Status: **source/control PASS; runtime, fresh receipts and mathematical acceptance pending**.
This review concerns the actual prospective integration, not only a proposed
head or a capped GitHub compare result.

## Immutable identities

| Role | Commit | Tree |
| --- | --- | --- |
| Owned primary proof | `1045d46ca0e69beb9ca1e0b72592a1c32690acad` | `76bf4e937717731094d979b1230dd48de7f174ea` |
| Frozen reviewed main baseline | `d053b6bc5f4c52ee5e78bf4da752a9b1a8f34231` | `8ce8403ec581255d161734e697c204a2353dc63b` |
| Validation head | `78c5fe3cd5ff52d5a17ff26a48502c2c8cc84356` | `efaef8a99c9a47ff27894cef0909f297b9940754` |
| Actual prospective integration | `b195c5433b12b057ee4b87d827afe6875f69314c` | `efaef8a99c9a47ff27894cef0909f297b9940754` |

The validation head's parents are exactly
`87d18f3f94f9a21e5fa536735a00ac739db18929` and the frozen baseline d053b6bc.
The actual integration's parents are exactly d053b6bc and the new head78c5fe3c.
Thus the actual integration tree is byte-for-byte the head tree and the
declared baseline is an actual ancestor, not merely a stale PR metadata field.

The live frozen-base ref
`codex/continuation-native-validation-base-440d` was independently read
and points to d053b6bc. Draft PR #197 targets that branch and its current
head is78c5fe3c. Draft primary PR #190 retains head1045d46c and targets main.
Neither validation branch is a merge candidate.

## Complete uncapped tree comparison

A complete recursive comparison of changed Merkle-tree entries used 25
bounded, nonrecursive Git tree reads and 15 changed directory pairs.
All responses were checked for truncation. Equal tree identities preserve
all unchanged descendants; every differing directory was descended.

Exactly114 leaf changes occur relative to the frozen baseline:

| Source area | Added Lean files |
| --- | ---: |
| ContinuationEquationContinuity | 57 |
| ContinuationPhysicalPhase | 33 |
| ContinuationCoherentCorrections | 11 |
| ContinuationNativeContinuity | 9 |
| Total | 110 |

The only four other changes are:
the owned contribution manifest, the validation-only lean-ci.yml,
VALIDATION-ONLY.md, and frozen-validation-static-inputs-v2.json.
There are zero existing Lean-file modifications and zero Lean deletions.
There is no hidden tree truncation or reliance on GitHub's 300-file compare cap.

The static inputs are Git blob
`4ffb5b7158bb6193140fd4c9f8858c85f2b54b95`,
56200 UTF-8 bytes, SHA-256
`b29add26ca517c088e39d57117e3dac814f8542f904d3fc08d48b79c6134eb2e`.

## Exact source and import union

All110 source bodies were independently fetched and rehashed, totaling
1183501 UTF-8 bytes. Every source SHA-256 matches the static source maps.
The expected root set, source-binding key set and full-tree added Lean set
are exactly equal.

Each Git blob was also matched against its intended immutable source directory:
nine owned files at1045d46c;57 equation files at
`ce64be11f681e2d7f4a14d503af8c8fc723df174`;33 phase implementation files at
`22ae26adfe77c13985f3ca9af270aec517201d19`; and11 coherent-corrections files
at`fad1dfdc9ab55bcd47ef39905b62b969df99fc2f`.
The exact C adapter and expanded owned Audit remain the independently
reviewed81d5e0ca and966e32d2 blobs.

Imports in all110 source bodies were inspected after stripping nested Lean
comments. Every new-module import is in the declared union or resolves to
one of69 existing JainFirst modules in the frozen baseline. All69 boundary
imports were resolved through immutable Git trees; none is missing or
substituted. The complete tree comparison guarantees these existing source
files, and their existing repository surroundings, remain unchanged.
No peer Main, integration-only phase adapter, peer manifest or peer
evidence archive was introduced.

All declared additions are reachable from the owned roots except the
equation predecessor's Audit. That changed Audit is deliberately retained
in the full changed-root plan, rather than discarded because the owned
theorem does not import it.

The independently checked sorted module/blob/source-SHA vector has
SHA-256 `89eeefb28d5b718a7ec45df6a96465856c13832c255d5e793e190b8e8157b75b`.
The69 sorted external module/blob bindings have
SHA-256 `30831dcda4732c973af2ea8bca56c2cbe323ebd2d683c1720f19c50823c99163`.
These are source bindings. They do not purport to be actual compiler-import
facet receipts or a completed fresh-cache qualification.

## Unchanged common controls and locked configuration

The complete tree comparison preserves the common controls:

| File | Git blob | SHA-256 |
| --- | --- | --- |
| tools/lean/ci.py | `e54aab6a61d786c96d0ea94301f92240e4296ae5` | `8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be` |
| tools/lean/lean_gate.py | `6ca3bf0ddf9629f721a4c1c494534d33da641d4b` | `83bc9b2addcfe870bc211e0727cc0b376c7d6cdfa4e7a26ea908e1b41579bd3e` |
| lean-toolchain | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| lakefile.toml | `8ca984471b85e5b56644f7aa12d55f988beb7f58` | `112ee4e83d9cdc8449ab3b20da586d1cb88d2836e49e399a5b8eb448a65ed19d` |
| lake-manifest.json | `91cb985e775b02a98ea5f72c4c696893702c6e03` | `540f08fed61b6db85a958104186d3ca2b97060c3ce2d23cad248225e81e60c10` |

All three configuration hashes match the static expected runtime identity.
The actual runner compiler identity must still be verified from its receipts.

AGENTS.md is unchanged at blob
`e3eea0585ed8d7980872d63438d6e1a58bc98fac`.
The frozen-baseline validation retains its required isolated build, exact
contribution roots, fresh checks, exhaustive audit, and independent review.
Successful progress from a failed build may be reused after input checks;
it is not proof acceptance.

## Validation workflow and authentic progress donor

The actual workflow is blob
`e85e3fe7eceae7b5ba2bb0d2465fb1986126de0b`,
9679 ASCII bytes, SHA-256
`d1d6c5e977d16360a13c71a1814b039b220bf0d88dd3c0204ea7374465dc75b8`.

An exact comparison against reviewed explicit-contribution workflow182a95fa
finds only eight changed lines: three owned cache-prefix occurrences,
three pinned failed-progress donor constants, and two truthful provenance
comments. The explicit own contribution selection and allowlisted runtime
identity print remain intact. Permissions stay contents:read/actions:read;
the common driver, checker, flags, resource limits, ZIP/inventory checks,
inner checksum verification and common restore procedure are unchanged.

The declared donor was independently checked against the provider:
run48459027523, attempt1, completed/failure; artifact16362188600,
3633377173 bytes, unexpired at observation, digest
`sha256:2c1dfb147524c5a905bb65510fa149a342447777fb1a58861807624cded96195`.
Its provider head is87d18f3f and its documented integration is33b9368e.
No donor binary archive was downloaded in this review. The workflow checks
the pinned outer body before using its authenticated inner checksum and
the unchanged common restorer.

## Scope and acceptance boundary

The explicit contribution selects c477bcac and requires fresh=true in the
reviewed controller source. The unchanged planner unions its eight owned
implementation roots and owned Audit with every changed Lean source.
For the declared frozen baseline and exact actual integration, that union
is110 roots; the owned audit list is exactly the native-continuity Audit.
Freezing the baseline does not remove any changes relative to that baseline.

This is a source-derived expectation. Actual run48466934332 must still
print and bind its checkout, event base, workflow identity, plan and fresh
setting, then successfully compile the full plan and execute the26-head,
13-contract-body,8-origin audit. The complete original receipts and actual
compiler-import provenance must be independently reconciled.

No fresh success, executed audit, action closure or permission to merge
either validation branch follows from this source/control review.
