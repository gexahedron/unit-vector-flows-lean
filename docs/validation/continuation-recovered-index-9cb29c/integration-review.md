# Exact merge preservation review

Decision: **pass-preservation-only**. This is a preservation review, not mathematical acceptance or a new Lean build. The original action `continuation-maps--breaking-recovered-index-one` remains **open**.

## Immutable revisions

| Role | Commit | Tree |
| --- | --- | --- |
| Reviewed merge | `acebf497e0c0b448596740d74eec7d48cf442302` | `8c4bb2b42f353c2af46d4803709a4eaeb83d75c5` |
| Peer main parent | `a6f4f2b55c2d6cd003b29fa705de8f30fc14506a` | `13977e85e39fd8e2550cc99ad3a08d4d1e0a00d5` |
| Proof parent | `ed5380f11b9ed7875bf986b689e65e2f0c8fdadb` | `b8d01cac385ffcedc8e31dcc41888500a44667d4` |
| Initial baseline | `9dbd80da03fdfceed5a59da7c11d044bd89a5fa7` | `f90a7318fe8750ff204c69de00860859effffbb8` |

## Preservation checks

The review compared every Git-tree entry, including mode and object identity. All 16858 unowned entries match the exact main parent. This includes all 10716 existing peer Lean sources and all 5981 protected blueprint entries. Every one of the 791 complete blueprint action records is unchanged from main. The recovered-index action also matches its original baseline record exactly. Generated graph, layout and header resources are covered by the same byte-exact blueprint comparison.

All 25 owned entries match the proof parent. Our sole coordination paragraph matches the proof parent, and removing exactly that paragraph from the merged coordination document reproduces the main parent's complete document byte-for-byte. No peer ownership paragraph is overwritten or omitted. No peer change since the baseline intersects the owned implementation, contribution or evidence paths.

The main parent contains 41 changes since the baseline, including 14 Lean sources. Their individual baseline/main/merge object identities and preservation results are recorded in `integration-review.json`. The owned Lean source hashes are also recorded there.

## Scope

The reviewer did not execute the merge or modify Lean sources. The reviewer authored some additive native-realization modules, so this report is not presented as an independent mathematical review of those modules. Compiler provenance, fresh owned-root checks, exhaustive axiom/type auditing and the full mathematical contract are assessed by their separate reports.

The report files are added after the reviewed merge; their publication commit is not itself a new Lean execution. No blueprint action is closed by this report.
