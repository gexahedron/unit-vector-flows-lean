# Independent local cache feasibility review

The exact inherited cohort can be used without copying the retained multi-gigabyte artifact bodies. The private namespace is ready; no compiler was invoked during this review.

## Exact checks

- 2,456 current inherited project sources match the immutable requirements.
- All 2,456 original successful/stable receipts and their logs match their pinned hashes.
- All 24,524 relocated original source/config/import inputs match their original compiler receipts.
- All 21,054 required six-part project/boundary artifact parts match exactly.
- All 8,290 external modules' sources and six-part families match the original pinned external inventory; the ten package checkouts have the locked revisions and clean tracked sources.
- The compiler binary matches the pinned Lean 4.36.0 binary.
- The assessment found zero missing, mismatched, conflicting or unstable source/artifact inputs. It hashed 8,591,148,250 bytes without copying the artifacts.

## Namespace and evidence

The namespace is `/tmp/jain-0d075/build/namespace-recovered`. It contains 64,476 symlinks for exactly 2,456 inherited project and 8,290 external modules. All eleven implementation roots and the audit are excluded. No retained artifact was changed and no artifact body was copied by namespace preparation.

The full relative-path/target/hash/stat manifest is `namespace-recovered-manifest.json` (SHA-256 `47034dd203568d805c953862f8bac92e12332c181f6e14b35cf17e9f978ac9f1`). The source/config/compiler/original-input assessment is `source-abi-assessment.json` (SHA-256 `49ce7369fa0f22530f40a94e9460110ff5b4ac913924acdf2c005fd4832f7155`). Both are under `/tmp/jain-0d075/local-cohort-feasibility`.

The source and import qualification is bound to requirements SHA-256 `95ce37419dd9a6d2781008576ecc40f971b2f54c1bd7be14741df064794af03c` and external inventory SHA-256 `de2a5497c5225def49e8577e556c801da2a416b132b1e8dca693bcd79e145f3a`. Exact environment variables and the current owned-source hashes are recorded in `namespace-recovered-summary.json`.

## Runtime and resources

The surviving runtime is a trimmed installation. Independently rehashing the authenticated official-release inventory verified all 18,196 installed regular files and 13 links, including the compiler, all installed Lean shared libraries, every original core Lean source and artifact part. No present file differs. Fifty-two original auxiliary files are absent: native-link/static archives, extra checker/beam/native tool executables, `cadical`, and `lean.mk`. This review therefore supports direct Lean elaboration using the verified runtime, not a claim that the entire release or native C build toolchain is installed. The literal `lean` executable's runpath and linked Lean libraries were inspected with `readelf`, without invoking Lean.

The full runtime report is `toolchain-recheck.json` (SHA-256 `d644b20fa9cf41426a0d6b2432a084701331caf1fa7fc10a53aed2eb3142a899`). Its absent auxiliary members remain explicit.

After the main verifier exited, available memory was 3,242,228 KiB (about 3.09 GiB), with no swap, and `/tmp` had about 3.89 GB free. The namespace avoids the earlier artifact-copy load. This does not establish the exact cause of prior signal-9 terminations. No readable cgroup hard limit is available in this environment. A single bounded diagnostic with RSS monitoring is justified; a 3,000 MiB Lean cap would leave insufficient margin at that observation. Large decoded qualification dictionaries should be released before invoking Lean.

## Required execution gate

The common outer `strict_check` resolves symlinks and can copy imported artifacts across filesystems. A reviewed wrapper may instead seed a fresh, owned-output-free symlink namespace, invoke the unchanged `_strict_check_seeded` engine, and retain the same complete before/after borrowed-source and imported-path hash checks. It must not overwrite the verified dependency namespace or reuse owned outputs for fresh acceptance.

These results establish compatible dependency acceleration only. No owned-root compiler pass, exhaustive audit, completed-zero atlas or closure of `continuation-analysis--parameter-sections` follows from this review. The original action remains **Open**.
