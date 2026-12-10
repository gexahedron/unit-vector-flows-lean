# Interior candidate integral representation correction

The candidate `JainFirst/Unconditional/ContinuationLevelClass/OriginalInteriorUnrepresentedWholeMark.lean` is updated from blob `f28f6de692c83826e265b3d4d914f15a08a65717` to `c143abe8631677a775d09c711a3558e2ad0f4af6`. The latter has 384 lines.

The current hosted compiler log `582d5b586a274e869b84249c8bcbb66147e1b3c1` exposed a rewrite failure in the analogous occupied proof: the density equality used an explicit function composition, while the target integral displayed the applied lambda. The same representation pattern was present in the isolated interior candidate.

Exactly one proof-body line is replaced. The old reverse rewrite using `setIntegral_congr_fun (hTnc n).measurableSet hEq` is now an explicitly typed equality from the displayed local-density integral to the selected shifted-density integral. That equality is the symmetric direction of the same `setIntegral_congr_fun` theorem, with `Function.comp_def` explicitly simplified. Transitivity then leaves exactly the previous affine transport proof.

The public theorem statement, all original producer hypotheses, signed scale, original selection, compact confinement, native density, no-descendant condition and whole-neighborhood conclusion are unchanged. The native disc helper remains `cb86c242551abcca2aac1032d8ee09a890d2d8bb`. The mathematical review of `f28f6d` continues to apply to the unchanged argument; the new exact representation still requires compilation.

No branch source or current19 inventory was mutated. This is a candidate correction for the planned expanded verification, based on a concrete compiler failure of the copied expression pattern.
