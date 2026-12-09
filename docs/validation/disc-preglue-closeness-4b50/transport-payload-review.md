# Independent exact-byte publication payload review

Reviewer: `/root/contract_review`, session `4b5013261beb`, 9 December 2026.

**Result: the payload contains exactly the already accepted five blueprint
files and their guarded publication report. It is accepted for exact-byte
transport.** This review changes neither the mathematical acceptance nor
the bound original-contract review. Transport executor, branch and lease
behavior are reviewed separately by `/root/ownership_audit`.

## Pinned package

The reviewed index is
`docs/validation/disc-preglue-closeness-4b50/publication-transport/index.json`,
SHA256
`5f1c8e5745653872408acbeb89108ccf95cf889fe2e06858fa45c31dcb874430`.
It names four ordered XZ parts. I independently checked every part's byte
length, SHA256 and Git blob identity, concatenated those exact bytes and
checked the resulting archive:

| Property | Verified value |
| --- | --- |
| Compressed size | 1,875,368 bytes |
| Compressed SHA256 | `fa31e47a9e2a0d2e1d5176e386c7a4a48dbfcb4dd30c143e3efce57800595634` |
| Decompressed tar size | 15,964,160 bytes |
| Members | Exactly 6 |
| Total member content | 15,957,388 bytes |

Bounded XZ decoding reached the end of one stream with no unused trailing
compressed data. The tar contains exactly six distinct USTAR regular
files, mode `0644`, with UID, GID and modification time zero. There are no
PAX extensions, symlinks, directory members, absolute/traversing names or
unlisted members. Bytes after the final padded member are the expected
zero tar terminator/padding. Verification read member streams without
extracting them into the checkout.

## Exact member correspondence

Every decoded member is byte-for-byte identical to the already reviewed
local publication file, including the rendered HTML's existing timestamp.
Its length, SHA256 and Git blob identity agree with the index. The five
blueprint hashes also agree with the accepted guarded publication report.

| Member | Bytes | SHA256 |
| --- | ---: | --- |
| `blueprint/milestones.json` | 2,001,767 | `74bcfe3048a955e72ac260fb32ce2073f42689ce25d1327fdeb9405d065d905e` |
| `blueprint/atomic/catalogue.json` | 3,131,428 | `fde5303a2124b58fc1809da2e332ca78038a61af2f99e8245c7286ddf483f1ec` |
| `blueprint/evidence/complete-source-audit.json` | 4,158,085 | `0c0817a7223e227a73ce5ae211e5fd9a29924a35f3306370cc1c46ad73564e7e` |
| `blueprint/index.html` | 4,569,076 | `9e6e7404cebf274674d39f1be73f5fdf50ed81d384ff7ceb0595ab997a09e5cd` |
| `blueprint/dependency_graph.svg` | 1,784,744 | `d7d9eccb06312d5a7ed99119980695021820a757136e4c98845c00d0f63faa94` |
| `blueprint/evidence/disc-preglue-closeness-4b50/publication.json` | 312,288 | `48f904081fca515509d288ecd592f857f3950b0ff2a92ab7a227748455978995` |

The index's `input_git_blob` entries match the actual Git objects at both
metadata base `f8779befa0c7cc301fd3b7066b2db58af613dbd9` and seed/tested
integration `06100d8911f3b65b1de1cb51e262a25080c892d8`. The publication
report is absent at those commits, exactly as its null input entry states.
No proof source, acceptance record, configuration, workflow, template,
frozen-layout file or unrelated output occurs in this payload.

## Original contract and publication scope

An independent comparison of the decoded milestones against the exact
metadata base finds one changed node:
`collar-coverage--disc-slice-preglue-closeness`. Only its `status`, `files`
and `evidence` fields change. Its original statement, assumptions and
three prerequisite records remain unchanged; each prerequisite is proved.
The decoded publication retains 791 nodes and 2,340 dependency arrows.
Counts change from 607 to 608 proved, 174 to 173 open, with 10 conditional
throughout; open nodes with all inputs proved decrease from 9 to 8.

Because all six payload files equal the exact bytes accepted in
`final-publication-review.md`, that review's preserved peer records,
source fingerprints, header policy, geometry and arrow/style comparisons
continue to apply without rebuilding or regenerating timestamps.

I rechecked the three bindings carried by the decoded publication report:
contract acceptance SHA256 `8e981f5717699371b8e70bbca326eae3a4d04a2585fc89f1b740ec5134c6a453`,
original-contract review SHA256 `800acc3075b6027402ba7517af1eaf9d04c62a4bd7afd203f87b477489fa7522`,
and verification SHA256 `c92ea8c2f7b8e0c93c1f081fe90ed6f247104ccacb99c33081aff0c77ef8fd82`.
All three files retain those exact bytes.

This finding concerns the local hash-pinned transport package. It does
not itself assert that a hosted transport ran or that a remote branch was
updated. Those later steps must preserve these exact member identities and
the independently reviewed branch/lease scope. No Lean process, renderer,
repository push or modification of bound acceptance files was performed
by this reviewer. Earlier unused gzip drafts are outside this review.
