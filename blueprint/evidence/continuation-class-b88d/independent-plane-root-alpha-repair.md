# Independent review: reserved local selector alpha correction

I independently fetched all six source blobs and compared complete file contents. Each new file is exactly its old file with the character λ replaced by nextSel, including its local proof-name suffixes. There are no other byte changes.

| Path under JainFirst/Unconditional/ContinuationLevelClass | Old blob | New blob | Replaced occurrences |
|---|---|---|---:|
| OriginalPackedPlaneJunctionProbe.lean | 1a10eb6e0a26ea8f43b4e6f1f20f94091f6f93aa | c194624d536823e6c51d0a2ad27ee2cbb153a1a5 | 12 |
| OriginalRootPlaneJunction.lean | a87f055404b434c3fe71418d7bd3f12a2fb1aa59 | 6fb62018d9d55b204ba5037c3e02836f99354bc9 | 12 |
| OriginalRootBoundaryProbeLimit.lean | 9abb0493c884631bd13f99a599d500dbad936aec | 35937ac1ade51c8fecd1c8cb21f2a9e4520dc95e | 17 |

The compiler evidence is the actual reserved-token failure in OriginalInternalDiscJunctionProbe at source 483a7aae3751bad7677478d25c27ea33727b5776, run 48634779642/job 149468075060; complete diagnostic packet 3fd72d6ae94271a5521442b4879e68a5e52baf88, raw manifest 582951d603b7e36f8ca179af273df7604427601b. The plane source was blocked downstream in that pass; the two root sources are isolated later drafts. This receipt does not describe those three sources as having independently reached their own compiler error.

Each changed occurrence is confined to local proof names. The public theorem statements, all guard blocks, original selector compositions, nearest comparisons, true-root hierarchy and exact original-value conclusions are unchanged. The substitution fixes syntax without changing the mathematical argument or adding assumptions. Prior mathematical source reviews carry over. Compilation and final source-bound fresh audit remain required.
