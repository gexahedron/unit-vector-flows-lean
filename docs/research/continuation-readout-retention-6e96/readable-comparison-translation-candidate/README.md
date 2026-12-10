# Comparison and original-translation readable verifiers

Status: frozen source-design candidates, independently reviewable. No actual hosted artifact has been accepted by this checkpoint.

These two wrappers specialize the accepted ordinary-splice verifier SHA256 `0763420d431b583d236b0ee2ec956f1c3c7dd67df70fc7eaee3268697f3d9194`. The exact earlier source is preserved at commit `f4cbf4855f854b1d32f4b8a3045ef2c437559261`, path `docs/validation/continuation-ordinary-splice-6e96/readable-verifier-48612366830-candidate/verify-hosted-ordinary-splice-readable-0e2d5a7a-48612366830.py`.

| Scope | Proof | Run / attempt | Wrapper SHA256 |
| --- | --- | --- | --- |
| Five comparison owners plus exhaustive audit | `f4f661f27bc9bddfb38da1f7203871e2a386b1d4` | 48628572761 / 1 | `7e9233a0d20f2c72d44495e397cf0c74c020b98e9cd3888fdaac70009d888786` |
| Original translation owner plus exhaustive audit | `7c949e8890e5cbcf7f8afd355ea41af5356cbedf` | 48628588831 / 1 | `c8f1f628f5cd66a7d8ce8d2f6c5268b41de8ca9e951b54a47458bbe89f119131` |

Each directory contains its wrapper, exact unchanged reviewed record parser, scope pins, complete substitution list, unified diff, and native static-review record. Each source reverses byte-for-byte to the accepted engine after only the disclosed immutable identity and inventory substitutions, plus one additional parser-source entry in the existing immutable-input pin loop. No verification function or condition was weakened. Compiler/configuration pins, all seven controls, canonical-path checks, original-ZIP checks, source binding, strict-root checks, owned-root exclusion, fresh-output/import consistency, and every-owner fresh audit imports remain intact.

The extra pin binds the copied record parser to its exact immutable path in the proof commit. The adjacent parser is independently SHA256-checked before use. Comparison uses unchanged `c5f9bec7134176c2d12344e39503a5b20be5fb9639f61d9f597fdce51b765e2e`; translation uses unchanged `3c9fcaa5a66ce90625e7c8b7fae9ea892311deafe56b069c1c9d57e46d2b84cb`.

Both current manifests use the required singular `action` string. Their initial plural-key planning failures remain separate historical evidence. The current proof parents, workflow bytes, producer IDs, trigger branches, parser pins and source hashes are explicit in the scope records. The full immutable source files and seven control files at each proof were independently fetched and hash-matched; actual run APIs were checked against the recorded producer, path, branch, event and attempt.

Static checks compiled only Python syntax, verified exact reversal and normalized AST equality, evaluated each parser's source inventory, and confirmed that empty logs reject. The comparison inventory contains 5 owners, 51 public contracts, 12 private contracts and 6 public definition bodies. The translation inventory contains 1 owner, 2 public contracts and 1 private contract. Generated declarations are still discovered from actual audit records; no generated declaration count is assumed.

These wrappers do not launch Lean or independently rehash/replay hosted compiler binaries. Actual source Git objects and the original small readable artifact must be available before receipt verification. The same Git-source check remains mandatory. A passing readable report would still require independent review of the full actual mathematical contracts. The claimed breaking/sliced-inverse action remains Open.
