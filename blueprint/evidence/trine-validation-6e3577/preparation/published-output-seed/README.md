# Published-byte seed for unchanged generated outputs

This is a separate narrowly changed copy of the binary-safe refresh helper. It addresses the concrete addition-only refresh case: a prior normal build regenerated `index.html` with a new timestamp, while the next Git commit keeps the originally published index unchanged.

Working bundle: `/tmp/trine_published_seed_materializer_6e3577`.

Small handoff: `/workspace/scratch/6e35771f3037/reviews/selection_review/trine-published-output-seed`.

**No actual baseline refresh or builder run has used this copy.** Root review of the exact diff is pending. The successful 17d baseline, all earlier snapshots, frozen binary helper e082cc62, promotion script, and action registry remain unchanged.

## Narrow behavior change

The copy loop retains the prior expected Git map before applying the target delta. For the four generated publication outputs—index, dependency SVG, archived HTML, and bundled HTML—equal prior and target Git blob identities select the exact saved published bytes from the prior snapshot.

Before writing, `seed_unchanged_output` checks:

1. The prior successful baseline receipt has the expected immutable commit.
2. That receipt binds the complete published manifest by SHA256.
3. The published manifest has the same prior commit and an entry for the output.
4. The entry's Git blob equals both the prior Git blob and the unchanged target Git blob, obtained from the existing verified tree maps.
5. The saved file's byte count, SHA256, and actual Git blob match the entry.

The helper writes the exact verified bytes only after these checks succeed. Missing or mismatching published evidence causes refusal; unchanged outputs do not fall back to the prior regenerated file. Paths are fixed to the four publication outputs, and saved bytes are read beneath the prior provenance directory.

For a changed output, the seed function returns false without consulting its old published copy. The existing copy/payload sequence remains in force, so the authenticated incoming payload wins. All other files retain the original copy behavior.

The existing target-tree reconstruction, authenticated payload decoding, complete input/source-audit checks, immutable-old-snapshot guards, published-byte capture, frozen/archive checks, and normal blueprint build are unchanged. `refresh.diff` contains the complete change to the frozen binary refresh script: one import, one prior-map copy, and the generated-output branch in the copy loop.

## Bounded fixtures

Run `python3 -B /tmp/trine_published_seed_materializer_6e3577/test_published_outputs.py`.

Eight temporary fixture cases passed: unchanged-index published-byte selection; changed-output authenticated-payload precedence even when the old saved output is absent; bad and missing manifest hashes; bad and missing saved-output SHA256; a missing saved output; and a mismatched published Git binding. Refusal cases preserve an existing destination. The successful cases compare against independent read-only `git hash-object --stdin` results.

The fixture runner hashes actual frozen controls, immutable baseline receipts/published manifests, and the original source inventory before and after; all remain unchanged. It never invokes the normal builder or an accepted-promotion path.

| File | SHA256 |
| --- | --- |
| `refresh_baseline.py` | `3caee1095c22cac2a5d179f89964a19bfa9af2b85ed9296481442cdb6cb3538d` |
| `published_outputs.py` | `cc5fb676e1066ce0bd185215237f934b8a0b1bf3e888011b006b86a881e2f41b` |
| Unchanged `payload_bytes.py` | `07d9e3bf8e41a9cc82f20a1862882544a3c185286a6a77daf9c067de99957bd8` |
| `test_published_outputs.py` | `e6d4418acf10ca05d41e8582f86e6ba17e76705824386ab6294fc76739c007dd` |
| `fixture-verification.json` | `900eac3cc6b03c5ed0846a0e1373e9f6d0fb82d2a68e8235271a48455a781a5f` |

Once reviewed, the existing refresh command and arguments can be used with this new script path; keep all three implementation files together. No moving main was fetched or materialized during this change, and no source/status edits or GitHub writes were performed.
