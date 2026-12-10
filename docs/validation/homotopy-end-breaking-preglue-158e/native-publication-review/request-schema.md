# Exact native-output publication request

The retry activation H2 must have exactly one parent: the actual failed activation `1b07f4f2b876f0cfc8ae1eb6a32af1f4415b96f6` (H1). H1 has exactly the published native baseline `2f85c29a094b0df8f9be089a619ea48edd1866dc` (tree `74f5a305bd340537a59aa10a74da3d89dc742c8e`) as its parent. The entire B-to-H2 difference may contain only the owned publisher, owned workflow, request, and bound files under `docs/validation/homotopy-end-breaking-preglue-158e/native-publication-review/`. Every native build input and all fourteen blueprint outputs at B remain unchanged in H2. The original failed activation is preserved through ordinary history; no reset or force push is used.

The request path is `docs/validation/homotopy-end-breaking-preglue-158e/publication-request.json`. Required fields:

```json
{
  "schema": "homotopy-end-preglue-native-output-publication-158e49/v1",
  "status": "independently-reviewed-native-output-ready-to-publish",
  "main_baseline": "844de0b8beaa113bbe1dacbf871737da4f50b42b",
  "publication_main": "57721fb0fd8483fda57451baae12a994f5db7b20",
  "publication_main_review": {
    "path": "docs/validation/homotopy-end-breaking-preglue-158e/native-publication-review/main-advance-844-to-577.json",
    "metadata": "FILE METADATA"
  },
  "native_baseline": "2f85c29a094b0df8f9be089a619ea48edd1866dc",
  "native_baseline_tree": "74f5a305bd340537a59aa10a74da3d89dc742c8e",
  "activation_parent": "1b07f4f2b876f0cfc8ae1eb6a32af1f4415b96f6",
  "native_generated": "THE EXACT ORIGINAL NATIVE INDEX META.GENERATED STRING",
  "publisher_controls": {
    "tools/lean/homotopy_end_preglue_publish_158e49.py": "FILE METADATA",
    ".github/workflows/homotopy-end-preglue-publish-158e49.yml": "FILE METADATA"
  },
  "activation_files": "EXACT COMPLETE MAP OF H2-MINUS-B FILES, EXCLUDING THE REQUEST",
  "native_output_review": {
    "path": "docs/validation/homotopy-end-breaking-preglue-158e/native-publication-review/independent-output-review.json",
    "metadata": "FILE METADATA"
  },
  "output_files": "EXACT FOURTEEN-PATH NATIVE BYTE METADATA MAP",
  "baseline_inputs": "EXACT REQUIRED_BASELINE_PINS MAP FROM THE PUBLISHER SOURCE"
}
```

Every `FILE METADATA` is an object with exactly `bytes` (integer), `sha256` (64 lowercase hexadecimal digits), and `git_blob` (40 lowercase hexadecimal digits). `activation_files` contains every changed control/review file and their exact metadata; it excludes only the request itself, preventing self-hash cycles. The static workflow pins the exact publisher SHA256 and the request pins the complete workflow bytes.

The independently authored native review JSON must have schema `homotopy-end-preglue-independent-native-output-review-158e49/v1`, `result: "pass"`, the same `main_baseline` and `native_baseline`, the same complete `output_files` map, and `index_generated` containing the genuine original native timestamp. It may additionally record substantive source, graph, header, peer-preservation, and paper checks. It must be newly committed under the above `native-publication-review/` prefix and listed in `activation_files`.

The publication lease now binds main `57721fb0fd8483fda57451baae12a994f5db7b20`, tree `51ca66801e63b09e44e87cd326f98b4bbb79eade`. The native/proof baseline remains `844de0b8...` and B. The independently reviewed delta manifest must be newly included in H and hash-bound by `publication_main_review`. The runtime checks ancestry, both immutable trees, and the complete actual Git delta against that manifest. It requires exactly 198 regular-file additions: 16 Lean sources, 181 files under the separate continuation-class-b88d evidence prefix, and one contribution manifest. No addition may collide with any file tracked at B, any protected/native-output path, or an owned contribution path. No native or Lean rebuild is needed because the accepted existing inputs are unchanged.

The runtime checks H's actual single parent and complete Git delta, compares all controller/input bytes at B and H, hydrates the same source/audit/history paths as the native build, and creates a separate detached B worktree. It executes the pinned promoter with `--baseline B --main-baseline 844de0b8... --apply`, followed by the unchanged `blueprint/build.py`. It records real command times and raw builder output. Only the JSON value at the embedded blueprint `meta.generated` path is replaced with the accepted original native timestamp. The parsed payload and untouched prefix/suffix must prove that exactly that value was affected, and then all fourteen complete files must match the independently accepted SHA256 and Git blob IDs.

The published commit has H2 as its sole parent and changes only the fourteen accepted paths plus eleven explicit files in an owned run-specific evidence directory. That directory retains the full output packet, raw replay index, real command logs, exact request, output manifest, timestamp record, and pre-commit receipt. The tracked ignore rule excludes newly created docs evidence, including when physical .gitignore is absent in a sparse checkout. The retry enumerates all untracked files, including ignored files, only under this exact new evidence prefix, requires the complete normal-plus-owned-untracked path union to match the twenty-five allowed paths, and records precise missing/extra diagnostics before asserting. It stages outputs normally and force-adds only the eleven explicit byte-verified evidence paths. Every staged and committed evidence file is checked against its sealed runtime bytes. The later workflow result records the actual commit ID and ordinary push readback. The script checks main and branch leases repeatedly; it uses no force push, does not update main, and runs no Lean commands. Root must review the actual resulting Git commit before merging.
