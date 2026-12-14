# Original physical-clock escape: fresh strict check

The immutable V328 source passed its first Cloud check unchanged, together with one narrow all-origin auditor, on public main `7e953407c419682ccd46f636613af23a5ccae7d7`. The unchanged project `tools/lean/local_ci.py` entry point completed both fresh strict roots with `-DwarningAsError=true -j1 -M10000`. No source repair or build rerun was needed; no candidate commit or synthetic merge was created.

## Exact statement and limits

For an arbitrary topological target X, a continuous readout `time : X → ℝ`, the same original `v : HalfRay → X`, and the exact law `time (v r) = a + r.val`, the theorem proves `EscapesCompacts v`. It needs neither continuity of v nor a Hausdorff target. For a compact set whose physical-time image is bounded by b, the proof uses the cutoff `b + 1 - a`, which also excludes the set at equality in the stock weak cutoff relation.

No native map, chart, ray, mark, clock law or capture neighbourhood is constructed. The application to a same-q positive measured-clock ray still needs its own original map and continuous physical-time readout. V333a/b/c/d/e and the based-homotopy action are not validated by this check.

## Verification

- Original implementation SHA256 `25fd4cab15311ba79f98fdee8b40166d62e65f662819ef85a38540ff2bbd15af`, Git blob `ab3f9f4f0cd281edd9ca7b40cce370f090812f4f`, unchanged.
- One public theorem, one literal Std3 guard, one complete implementation origin; zero private/generated declarations or authored instances.
- The fresh auditor checks closed types and bodies, public/full-environment consistency, exact direct imports, the original stock predicate origin, and recursive axioms `propext, Classical.choice, Quot.sound`.
- Both fresh roots exited 0 with stable recorded input hashes. All borrowed project artifact companions stayed stable. The auditor was freshly compiled and executed.
- Only `ProperRayLastHits` was a project dependency. Its targeted official Mathlib closure reused 1,230 archived modules and downloaded 387 more from the master cache. No cold whole-project dependency build was used.

## Evidence

`checked.json` records exact source Git/SHA256, runtime/compiler and checker/configuration pins, per-root results, guard and all-origin counters. `audit.txt` is the full fresh auditor output, including the unabridged theorem signature. `strict-results.json` and `strict-inherited.json` retain the recorded artifact hashes and stability results. `validation.log` and `mathlib-cache.log` retain the actual entry-point and official-cache output with execution-only absolute paths replaced by portable labels. This packet is prepared for independent review, not itself published or mathematical/action acceptance.
