# Central geometry: second hosted diagnostic addendum

**Author's diagnostic addendum; hosted revalidation pending.** Author: `/root/paper_contract`.

The second hosted packet has SHA256 `740ea42b3e28dfdaf8934537fa6835c4463107fd897f1504c5de55201eae9673`. Its source provenance binds the checked proof beginning `a1113b5`; the complete commit is recorded in the paired JSON. The diagnostic member is `runs/1796834142367108834/logs/incremental.log`, SHA256 `eae8d01647253b59119a5d9985075eab9121f8e50fd9d2ef6377a4847ec6a846`.

## Actual diagnostics and correction

`CentralPaperGeometry` reported a quotation-precheck failure for the projection-valued local notation `hf`, followed by the consequent missing notation elaborator. It also reported ambiguity between the two available `movingLowerTrack` names.

The repair removes that local notation and supplies its identical proof expression, `(sphereProductForm_isSymplectic (Dart E)).isNondegenerate`, directly at the existing compact helper application. It qualifies the moving sequence's lower track as `JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack`, the original track used by the selected `Family` and its `lower_slice_support` field.

No nondegeneracy assumption was added. No quotation checking was disabled. The theorem's original family, state, physical map, labels, full endpoint paths, compact chart windows and derivative orders are unchanged.

| Source | Before SHA256 | After SHA256 |
| --- | --- | --- |
| `CentralPaperGeometry.lean` | `96d66420e5e6c4a7a24ee9ca3284bc8617459bf738a7d57cf4182895ce1671ad` | `6a4d8b4bcec5970da56bee12b9fa943f8d56b89042768174caaa616082149296` |

I verified that the current bytes are exactly the trigger-commit source with those three documented edits. `git diff --check` passes. I also inspected the other four assigned central files for the reported projection-notation and ambiguous-track patterns; no additional change was indicated.

## Verification boundary

The actual second log reports that `CentralMoving` compiled incrementally in 26 seconds. That file remains unchanged in this repair. The revised `CentralPaperGeometry` awaits the next hosted run, and the fresh strict phase and exhaustive audit have not yet been reached. No local compiler, commit, push or manuscript edit was performed by this worker. Independent reciprocal review has been requested for the new source hash.
