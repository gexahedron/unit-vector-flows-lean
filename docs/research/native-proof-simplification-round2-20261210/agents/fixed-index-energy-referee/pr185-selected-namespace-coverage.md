# PR185 selected namespace coverage — read-only future-build note

| Requested module | In actual PR185 DAG | Qualified six-part namespace |
|---|---|---|
| `TauCeti.Geometry.Manifold.Boundary.OneDimensional` | Yes | Yes, inherited external cache |
| `Mathlib.Topology.LocallyConstant.Basic` | Yes | Yes, inherited external cache |
| `Mathlib.Algebra.BigOperators.Group.Finset.Fiberwise` | No | No |
| `JainFirst.PSSClassCounts` | Yes | Yes, authenticated original project receipt |

The exact requested `Fiberwise` module is also absent from the source tree at pinned mathlib revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, checked with read-only `git cat-file -e`. No historical larger DAG, local `.olean` existence or similarly named module is substituted for it.

Baseline: source `70f879b8eedad0d8814643051272a71b029b7fcc`; actual executed workflow `89e24caa5fef9db4cdf357f210a3a7e25f0e8762`; [run48417844523 attempt1](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48417844523), job148710696277; artifact16342343621; original ZIP SHA256 `e2b472e41230f42fdf69b5c03595fe6ea67a31631c6b24ab734d5f292200f477`. Compiler Lean4.36.0 Linux x86_64 SHA256 `db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00`.

Evidence root: `/Users/n.ulyanov/.codex/worktrees/initial-relative-chain-law-20261209/unit-vector-flows-lean/blueprint/evidence/initial-relative-chain-law-20261209/acceptance-candidate/run-48417844523-attempt1`. Its `acceptance-candidate.json` SHA256 remains `e535be4614238a488e3c879a04688bd5dbdfd679d2039403899605fd723c605c`. This lookup is separate from ongoing independent PR185 acceptance and makes no new mathematical/fresh-compiler acceptance claim.

External qualification uses the actual PR185 selected source/import DAG and frozen six-part map, matched to original `ci-bootstrap/external-artifacts.json` from qualified artifact16132823973/run47977004173 (provider ZIP SHA256 `00ab0523dc11767140a391f4287aa30a80f7dd274d2a12b2ad26e08a5b9ef33d`). Those external rows contain source hashes and all6output paths/hashes, not individual compiler command receipts. The exact package configuration/options and compiler are pinned below; I do not invent per-module external source-compilation receipts. The PSS module has its actual original command/receipt/log and PR185 admission row below. None of these three modules was an owned fresh root of PR185.

The combined transitive source closure of just the first two present external imports is already covered by that PR185 external map, with no JainFirst project module in the closure:

```json
{
  "combined_present_external_roots_only": [
    "TauCeti.Geometry.Manifold.Boundary.OneDimensional",
    "Mathlib.Topology.LocallyConstant.Basic"
  ],
  "source_DAG_modules": 3971,
  "project_modules": 0,
  "all_six_parts_for_closure": 23826,
  "pinned_toolchain_builtin_imports": 209,
  "new_actual_headers_not_yet_admitted": true
}
```

This supports a source/config-compatible external-only preflight for those two imports; it does not yet qualify an unwritten new contribution. Any future two-root replay must inspect its actual imports, re-admit its exact external closure/source/config/compiler, exclude its fresh owners and run the unchanged fresh checker/audit. Importing the requested absent `Fiberwise` path is not covered. No cache copy, provisioning, compilation, job, dispatch, controller or receipt translation was performed.

## Exact membership, source, recipe and output references

Each output hash below is keyed by its suffix after the recorded absolute output stem. `.olean.private`, `.olean.server`, `.ir`, `.ir.sig` and `.ilean` are checked along with `.olean`. Absolute Linux paths are preserved provenance, not local materializations.

```json
{
  "JainFirst.PSSClassCounts": {
    "PR185_admission": {
      "certificate": null,
      "log_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
      "memory_mib": 4096,
      "origin": "authenticated-original",
      "receipt_sha256": "365b62b31c3102a440b1ec911ca3f851f6e26756d75da43b8ef256c334b67fd9",
      "source_sha256": "2c16f1939844a75ea40ab724dcad43a05fb3da2d5e0f404d871d37d54c502bdb",
      "valid": true
    },
    "actual_PR185_DAG_member": true,
    "actual_PR185_six_part_namespace_qualified": true,
    "all_six_output_sha256": {
      ".ilean": "919a5f195de00fd865d8ff5feb9eeeff5db12ca5581087b1fc9de45829aaee3e",
      ".ir": "957884f8e0f2057f77543507feab5093426a60ecd0f26c98a1511b748f8ba744",
      ".ir.sig": "4fa57eaa526f82519aa48ad6b9d71bb0d9887d2d569eea5814bbe4a87f1fed73",
      ".olean": "9e522972158056ef0914ee4697257081b846cf478fadd3fdf2dd7914aa3c285b",
      ".olean.private": "8da975487232496c965c8f68ac7edc539cffe71a600ac30aa36f173b503a1725",
      ".olean.server": "1fec98a98d0875e112d99ee4106dca74ca720546e36a9c4c9fa9809d61c4ccd6"
    },
    "imports": [
      "JainFirst.Floer.ModuliCount",
      "TauCeti.Geometry.Manifold.Boundary.OneDimensional",
      "Mathlib.LinearAlgebra.Finsupp.LinearCombination"
    ],
    "log_reference": "original-logs/JainFirst.PSSClassCounts.log",
    "log_sha256": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "original_ci": {
      "CONSERVATION_CI_WORKFLOW_SHA": "8277c35925b4eb9d0e8e7eb955c34593794d2c7e",
      "GITHUB_RUN_ATTEMPT": "1",
      "GITHUB_RUN_ID": "47597719407",
      "GITHUB_SHA": "8277c35925b4eb9d0e8e7eb955c34593794d2c7e",
      "finished_unix_time": 1796525445.3372967,
      "started_unix_time": 1796525441.882542
    },
    "original_recipe_command": [
      "/workspace/scratch/5fb2342231f8-bootstrap/toolchain/lean-4.36.0-linux/bin/lean",
      "-j1",
      "-M4096",
      "-o",
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/build/lib/lean/JainFirst/PSSClassCounts.olean",
      "-i",
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/build/lib/lean/JainFirst/PSSClassCounts.ilean",
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/JainFirst/PSSClassCounts.lean"
    ],
    "original_warningAsError": false,
    "output_path_stem": "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/build/lib/lean/JainFirst/PSSClassCounts",
    "packageConfiguration": {},
    "packageOptions": [],
    "qualification_kind": "authenticated-original-project-receipt",
    "receipt_reference": "original-receipts/JainFirst.PSSClassCounts.json in qualified artifact16132823973",
    "receipt_sha256": "365b62b31c3102a440b1ec911ca3f851f6e26756d75da43b8ef256c334b67fd9",
    "source": "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/JainFirst/PSSClassCounts.lean",
    "source_sha256": "2c16f1939844a75ea40ab724dcad43a05fb3da2d5e0f404d871d37d54c502bdb"
  },
  "Mathlib.Algebra.BigOperators.Group.Finset.Fiberwise": {
    "actual_PR185_DAG_member": false,
    "actual_PR185_six_part_namespace_qualified": false,
    "all_six_output_sha256": null,
    "pinned_mathlib_revision": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "pinned_mathlib_source_file_exists": false,
    "qualification_kind": "absent-no-admission-no-output-receipt"
  },
  "Mathlib.Topology.LocallyConstant.Basic": {
    "actual_PR185_DAG_member": true,
    "actual_PR185_six_part_namespace_qualified": true,
    "all_six_output_sha256": {
      ".ilean": "21248f2008bec84849c360deba3d350fcd3fc72b91b56d5a8b05cdf807917093",
      ".ir": "29350d80241fbe23854543edd5dc18033ebde1b8206eb3e88339089e1d5c733c",
      ".ir.sig": "af6a3acf8b1beb2ec2d608769057d4f4579c6649446a55630d830c055a4a3df0",
      ".olean": "f4dd97831231f05526a4db19f93b6abd540fae24ddefcd30b0b1fe8261eb4105",
      ".olean.private": "365edb09e0387f2d0ea1881a867d5b06dc21de60e60aad8d7b0c869deaac9d3b",
      ".olean.server": "b4d0dd52711d3deefbe1db1ba2504c24469ccd60750134474ef1855d940adafc"
    },
    "external_output_inventory_reference": "ci-bootstrap/external-artifacts.json[\"Mathlib.Topology.LocallyConstant.Basic\"] in qualified artifact16132823973",
    "external_output_inventory_sha256": "4def5f59d44d5ddd5b64d1eda753ee51c8c44d5432afd203d8a1150eeb2db90a",
    "imports": [
      "Mathlib.Order.Filter.EventuallyConst",
      "Mathlib.Topology.Connected.LocallyConnected",
      "Mathlib.Topology.Sets.Closeds"
    ],
    "output_path_stem": "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/mathlib/.lake/build/lib/lean/Mathlib/Topology/LocallyConstant/Basic",
    "packageConfiguration": {
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/mathlib/lake-manifest.json": "11887e45895bc6c521059db7957e78e9fd7aec1884e8c931db4a42be6c1af9b5",
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/mathlib/lakefile.lean": "222c2981acc174ebead9bb83ce4b4dcb5f1f7089e4e67d2837c7266ff364ecd0",
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/mathlib/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"
    },
    "packageOptions": [
      "-Dpp.unicode.fun=true",
      "-DautoImplicit=false",
      "-DmaxSynthPendingDepth=3",
      "-Dweak.linter.unreachableTactic=false",
      "-Dweak.linter.unnecessarySeqFocus=false",
      "-Dweak.linter.mathlibStandardSet=true",
      "-Dweak.linter.style.header=true",
      "-Dweak.linter.checkInitImports=true",
      "-Dweak.linter.allScriptsDocumented=true",
      "-Dweak.linter.style.longFile=1500"
    ],
    "package_pin": {
      "revision": "fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
      "url": "https://github.com/leanprover-community/mathlib4.git"
    },
    "per_module_external_compiler_receipt_present_in_this_inventory": false,
    "qualification_kind": "source-config-compiler-bound-original-external-cache-inventory",
    "recipe_context": "Exact pinned compiler + actual source/import DAG + packageOptions/packageConfiguration above; external cache inventory authenticates all6parts, not a per-module source compilation command.",
    "source": "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/mathlib/Mathlib/Topology/LocallyConstant/Basic.lean",
    "source_sha256": "38befee24523499114807b6813489f6d0a7977934e798c29868fbec9dcef584c"
  },
  "TauCeti.Geometry.Manifold.Boundary.OneDimensional": {
    "actual_PR185_DAG_member": true,
    "actual_PR185_six_part_namespace_qualified": true,
    "all_six_output_sha256": {
      ".ilean": "8698af939933cd8bbabe8eba9dc2807d1dd5df173b92ecc63ef300532370f9e8",
      ".ir": "e40443a1bb1f397a511dbe630ae46bf885c6121cf4f42266968511deffad079a",
      ".ir.sig": "6996a0d9fd386ed9c67a3009209b3c2d93eb5bce7d19e45a5ba8a79b9b8d38d2",
      ".olean": "d5826ff19623adaeeb116cd917adcfb1bdaec93442132099bb3c07f4399c42a7",
      ".olean.private": "02f0f5f6f34b6ea4836c39ae3143bd5a02f3cf8d25557cea0111a5bdaf7934fa",
      ".olean.server": "22a15dfe8d6f93297f746819581a9e2375ed9b6e9dd54e63ec6392ebb1c2cb35"
    },
    "external_output_inventory_reference": "ci-bootstrap/external-artifacts.json[\"TauCeti.Geometry.Manifold.Boundary.OneDimensional\"] in qualified artifact16132823973",
    "external_output_inventory_sha256": "4def5f59d44d5ddd5b64d1eda753ee51c8c44d5432afd203d8a1150eeb2db90a",
    "imports": [
      "TauCeti.Geometry.Manifold.Boundary.Collar.Local",
      "Mathlib.Algebra.Order.Interval.Set.Group",
      "TauCeti.Topology.ConnectedComponents",
      "TauCeti.Topology.OpenPartialHomeomorph.Constructions"
    ],
    "output_path_stem": "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/TauCeti/.lake/build/lib/lean/TauCeti/Geometry/Manifold/Boundary/OneDimensional",
    "packageConfiguration": {
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/TauCeti/lake-manifest.json": "3cacd28bb4b3ad2452fd8f4a8fa2222624373cb9df3c19e48413288f7e8816ea",
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/TauCeti/lakefile.toml": "b327004947b76fb29d83802ae54318ea4b0b2ce8b04450dc9830d29ce96a06a0",
      "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/TauCeti/lean-toolchain": "582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a"
    },
    "packageOptions": [
      "-Dweak.linter.mathlibStandardSet=true",
      "-Dweak.linter.unusedVariables.analyzeTactics=true",
      "-Dweak.linter.style.longFile=1500",
      "-Dweak.linter.style.longFileDefValue=1500",
      "-Dweak.linter.style.header=true",
      "-DwarningAsError=true"
    ],
    "package_pin": {
      "revision": "aa3cfad1274c06cff25f2b58848498b3c3f68d0f",
      "url": "https://github.com/TauCetiProject/TauCeti.git"
    },
    "per_module_external_compiler_receipt_present_in_this_inventory": false,
    "qualification_kind": "source-config-compiler-bound-original-external-cache-inventory",
    "recipe_context": "Exact pinned compiler + actual source/import DAG + packageOptions/packageConfiguration above; external cache inventory authenticates all6parts, not a per-module source compilation command.",
    "source": "/workspace/scratch/33b22a72589c/unit-vector-flows-lean/.lake/packages/TauCeti/TauCeti/Geometry/Manifold/Boundary/OneDimensional.lean",
    "source_sha256": "ea5f7685ea90c8ebd900dd13247b65e0e325bb145b63ab5ecfd3a032bae4fa35"
  }
}
```

## Exact current artifact inventory bindings

These files are under the evidence root's `extracted/` directory:

```json
{
  "qualification/admission.json": "169e66b5abb5a387f9d077ce7ffbaaa208dbd739d42ea5eb325ee077f93c62ae",
  "qualification/current-source-dag.json": "aea8aea2aa6a53bf7942cb16f47f20ad742fb27a48500c8d6442fb1945d2aacb",
  "qualification/exact-imports.json": "fe107513637aa485bbb6f9c0fa4820adc8abf364e25bb69da41235e337737e41",
  "qualification/external-cache.json": "807e50f0a6788ca0d06eb50a5459d679be6f34a35660c14607111c6e70025c17",
  "qualification/frozen-inputs.json": "5937f4e50b5fff4d6fbd6adcaec704f68ca3dcd06ebfdba3da30d050df5cf521",
  "qualification/package-identities.json": "dba2f4b403e20da3fa6e03628e3ba7a8f1631e2bfc5ec3e4c6c3fcecb53fda27"
}
```

Provenance: `/root/trine_artifact_review`, 2026-12-10, requested four-module read-only lookup only. Read existing authenticated archives and candidate metadata; no new provider download or independent acceptance. Only this note is created in the referee's own round2 folder.
