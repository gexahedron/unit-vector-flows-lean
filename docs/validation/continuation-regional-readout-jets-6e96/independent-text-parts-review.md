# Independent review of lossless hosted receipt text parts

**PASS: exact text reconstruction and unchanged compiler evidence.**

This review concerns the publication packaging of the original readable artifact
from GitHub Actions run **48500224010**, attempt **1**, artifact **16379708050**.
It does not add a compiler run or change the successful validation scope.

The frozen part manifest has SHA-256
`a953eac44a326d4d34de042e9de54b9ea07d80f9aa0b1b75c77dc28651e98242`.
The frozen `reconstruct-hosted-receipt.py` has SHA-256
`9e21e7f301681d9f1e667e9a3cfff4a18a508d2a5d1bc4b0d556b7557134b2f6`.

I independently concatenated all **38** listed text parts and directly compared
the resulting bytes with the original packet's `run/strict-inherited.json`.
They are identical:

| Identity | Observed value |
| --- | --- |
| UTF-8 bytes | 2,270,056 |
| SHA-256 | `3a79494a09630e3cf5647664c4134281f0fe56dcc5a1229f8823643df0965fdd` |
| Git blob | `cf12a2a9719f1323ffca6e721c6af1ce1c4cdeb2` |
| Largest part | 59,988 bytes |

The independent comparison checked each part's complete SHA-256 and Git blob
identity and decoded each as UTF-8. I also inspected and ran the supplied helper
without `--output`; it performed no reconstruction write. Its checks passed
for ordered canonical part names, unique paths, ordinary nonsymlink files,
contiguous byte and line offsets, line counts, final newlines, per-part size
limits, all part hashes, and the hard-coded full original identity.

The helper's optional output mode refuses a different existing destination
and uses exclusive creation for a new file. The default mode is read-only.

Across the original and revised publication packets, **46 common original
files are byte-identical**. The only changed common file is the disclosed
`README.md`. The only original path absent directly is the large
`strict-inherited.json` reproduced exactly by the parts. The README accurately
states that 13 copied artifact members remain direct files and one is exactly
reconstructible, and preserves the historical status of the original successful
inspection reports.

The transformation changes publication transport only. It does not rewrite
an import inventory, synthesize a compiler receipt, alter an output hash,
replace a source or control identity, or independently replay any compiled
binary. Original source-bound acceptance remains the separately recorded
successful hosted gate and its independent reviews.
