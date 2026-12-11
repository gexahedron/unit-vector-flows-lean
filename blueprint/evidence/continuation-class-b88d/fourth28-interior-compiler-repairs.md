# Owner repair receipt: original interior helper and whole-mark consumer

Failure source: `4d07381fcdd4596701b2a7b9efa01474d2f38240`.
Hosted run: `48563012550`; job: `149210138725`.
Evidence inspected: complete raw job log blob `f18f790a18d89f1d0cfb0896a2bcee38eecfaa5d`, including the owned-source block at log lines 1202–1447. The earlier partial live step-11 context blob `51f8b79de910a126126d96cfc74d13107412fe7e` gave the same primary diagnostics. The complete raw log shows no further primary owned-source error beyond the namespace and token failures and their consequent case/goal/guard cascades.

## Exact changes

1. `OriginalNativeInteriorDiscWholeMark.lean`
   - Before: `92b0201513956dbd1e55f06de5cbedcb6ed102c0`.
   - After: `e93dfc2cd16d54fabb033236c5ffebeab0ff7c31`.
   - The compiler elaborated the mathematics; the remaining failure was the unused-tactic warning at line 91 that `<;>` could be `;`.
   - Exact sole replacement: `by field_simp [hr.ne'] <;> norm_num` becomes `by field_simp [hr.ne']; norm_num`.
   - No proposition, arithmetic target, or proof step was removed.

2. `OriginalInteriorUnrepresentedWholeMark.lean`
   - Before: `998265810f7f400214302945b074f0161e50aae0`.
   - After: `d495bb507bed81e27296bf7d495f288c93ff12ed` (supersedes the intermediate repair blob `9d1d3b924ff8fcd6556dc749bef60c96bc2fb51d`).
   - Add `StableExtraction` to the existing namespace-opening list. The exact definition is `JainFirst.StableExtraction.planeRescale` in `JainFirst/StableExtraction3PlaneRescaling.lean`; its intended formula remains c + d • z.
   - Insert one space at each of the six occurrences of the invalid combined token `|*`, yielding `| *`. The sites are old lines 45, 88, 103, 284, 354 and 360. The live compiler reached three of those parse blockers; the remaining three are the exact same token in downstream bodies.
   - Also replace the identical downstream `h.congr' hVolEq.symm` by `h.congr' (Filter.Eventually.mono hVolEq (fun _ hn ↦ hn.symm))`. The complete same-run boundary log reports the corresponding `hVol.symm` field-notation failure at line 187; the interior source has the same explicitly eventually-quantified equation. This is a copied-error repair grounded in that exact diagnostic, not a new analytic step.
   - No source map, signed scale, density, limit, hypothesis, or conclusion changed. Absolute values remain absolute values of the original signed scale.

## Verification and limits

Both before versions were fetched at the exact failed commit and matched the stored source bytes. The repair consists only of the replacements listed above. Namespace resolution and lexical separation restore the intended terms; no new assumption or tactic bypass was added. The next hosted compiler pass is still required, and further body errors hidden by the initial parser failures remain possible.

The isolated same-readout mark-retention draft was saved separately as blob `6de96117ca4a073e26f05c7c2954c990c4087c74` and paused for this compiler-priority repair. It has not been added to the current source inventory.
