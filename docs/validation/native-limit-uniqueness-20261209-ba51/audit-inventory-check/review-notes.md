# Audit inventory optimization validation

Only the inventory collection algorithm changed. The scope array, required public declaration list, count checks, actual module-origin lookup, direct-public/import-all requirements, exported/nonprivate/kind checks, full public type output, recursive axiom scan, and all summary fields are unchanged. Each declaration is still attributed by `fullEnv.getModuleIdxFor?` and the corresponding actual module header name. Names are sorted by the same `Name.quickLt` before every unchanged gate.

The new pass builds a HashSet of requested owners, traverses the actual imported constant environment once, and stores each matching declaration in a HashMap bucket for its actual origin. Missing buckets remain empty; the existing empty-origin rejection still applies. Duplicate origins are still rejected by the existing checkedOwners gate. The source inventory generator's scope-array boundaries are unchanged.

A minimal strict Lean-only harness imported actual Lean/Std modules with private declarations and executed the exact new bucket fragment. For each of four actual module origins it also executed the original full-environment scan and compared the sorted arrays for equality. It checked the absent-origin fallback and required that real private declarations were exercised. All comparisons passed on 3,983 declarations, including 663 private declarations. Runtime was 6.40 seconds, exit 0, with stable source/compiler inputs. This validates the collection code and equivalence on those actual imported constants; it is not acceptance of the project action or a replacement for the final full-origin audit.

- Audit source SHA256 at validation: `619bbc78a08d013f4d4d921d297b292fec79af518f336f59e3dd613c93c9dae4`.
- Exact fragment SHA256: `dc9509534e32e191b2fbdb9872b84a9006946d686ed6e91d803945281b26ec26`.
- Harness receipt: `receipt.json`.
- Harness source: `OriginBucketHarness.lean`.
- Compiler output: `check.log`.
- Collection-only diff: `bucketing-only.patch` (constructed by replacing only the two collector fragments; all other current Audit content is identical).
