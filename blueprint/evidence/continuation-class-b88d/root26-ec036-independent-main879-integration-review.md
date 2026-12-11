# Independent root26 integration compatibility review

Verdict: PASS for reusing the exact accepted root contribution on the inspected main overlay. This is an import/source compatibility check, not a new compiler run or a publication action.

## Exact inputs and reproducibility

- Inspected main commit: 87902d293203e075fdf8d377aa7db3c0acc51da7; tree56c048a227dd6fa2cafb84d4f59b873e8b325d72.
- Accepted executed source: ec03625104d3fb41ed2e17cd79698cdcdb95c1ea; tree17923cb1fbe0983a3a19fd291a316b3d34e0d52c.
- Independent script: 0dec1eec9a07f49add22bd6a710e12b2ce2901bd; UTF8 SHA2563b446f2866c04dc3d23d790e7b74609b73cb0e1ffb93138e8ca299602e59d316.
- Exact input: 0c417b64faa7a1b1c5072c03b9bd367ac19f0fe7; SHA2562cea6e52c111065daa12ce8b3e08ba854ec68cb34538309c3e15b8e6646a221d.
- Independent output summary: c12164370b8f9f433927e395a3e0a43b3008be4a.
- Full machine/fixture binding: 23e9f1531bc7867780e2d17635a67bca036d326b.

I read the original root_import_closure.py and both reported closure/compatibility files. I independently replayed the graph using direct Git blob reads, not sparse working-tree fallback. The exact twenty-seven implementation/audit overlays were checked against the accepted executed tree and the supplied SHA256s before traversal.

## Result

The independent scan reaches 2802 repository modules through 13281 import commands. Every reached source blob is byte-identical to its path in the accepted ec036 tree: zero mismatches. The unchanged lean-toolchain, lake-manifest.json and lakefile.toml bind the accepted external dependency/configuration boundary.

Neither modified existing Lean module is reachable:

- JainFirst.Unconditional.ContinuationIdentityFace.Selected.
- JainFirst.Unconditional.RelativeIdentityRegularity.SelectedIdentityAdoption.

A direct no-renames Git comparison from ec036 to the inspected main independently confirms these are the only two modified existing Lean files. The other additions and the twenty-seven not-yet-main contribution paths remain a separate integration preservation concern, handled by root; this check neither discards nor edits them.

The genuine external set has 1086 modules: Lean1, Mathlib514 and TauCeti571. The original script counted the import-all modifier as a fictitious external module. Root corrected that counting issue. My result matches the corrected report's complete repository module/edge/blob/hash inventory exactly.

Corrected full report: 1866337 bytes, SHA256d50f74a60676ca43b683a4619ae0d6649af9ad0fe68815fdb13b65c46b1879d5.
Canonical independent graph serialization: 1576141 bytes, SHA2560a9d3993cdb1d7f86b8bbe58e9c57e9126267ee04af66ae888d6136be9c44902. No multi-megabyte graph upload was needed; these hashes and the exact script/input reproduce the result.

## Parser assurance

The independent parser preserves line positions while masking nested comments, strings and quoted identifiers. It consumes import-all as a modifier and validates the complete module list. Every remaining import keyword must belong to a recognized header import command. Unsupported multiline/quoted/Unicode import syntax, imports after the body, unclosed comments and malformed prefixes fail closed rather than being omitted.

Every repository import resolves through the complete Git tree plus the exact overlays. An unresolved project namespace or an unknown external namespace is an error; no namespace is silently ignored. This actual scan has zero unknown/unparsed imports. Three admissible lexical fixtures pass and seven relevant unsupported/malformed cases reject, including a bare multiline continuation that the original line-only scan could have missed.

Reproduce from a repository containing both commits and checked out at the inspected main:

    python3 independent_root_import_closure.py --repo REPO --input root_import_input.json --original-report root_import_closure.json --output independent_root_import_compatibility.json

The unchanged accepted external package boundary is reused; this is not a fresh traversal/build of those packages. No Lean compilation was run. The repository worktree remained clean, and no branch, source, controller or status was modified.
