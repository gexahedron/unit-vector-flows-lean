# Fixed-continuation unbroken convergence: independent original-contract review

Decision: PASS as an exact application of accepted complete-chord matching ingredients, retaining the original class/index producers. Baseline 57721fb0fd8483fda57451baae12a994f5db7b20. This review is reconstructed after executor loss and requires the ordinary final source/metadata fingerprint rerun.

The original action continuation-maps--unbroken-limit-convergence asks for uniform convergence of the original extraction subsequence on the compactified strip, with the original endpoint paths and same index. It does not require a common exponential rate.

## Exact donors and suppliers

ContinuationChordMatching/Neck.lean provides eventually_slice_near_chord. Its Generic counterpart supplies finite full-chord separation and eq_of_continuous_path_near. The accepted matching construction supplies the completed central level and matching endpoint identities.

For compact cases the same hEsc and hRay are compact_selected_escaping_limits and compact_selected_exact_endpoint_ray, used in Compact.compact_exists_matchedLevelChain. The finite negative and positive complete-chord assumptions are the original hFinN/hFinP inputs retained by the Paper construction.

For the cylindrical selected-moving case the same suppliers are retained_cylindrical_escaping_limits, selected_cylindrical_exact_endpoint_ray and retained_cylindrical_tail_finite_chords, with the original cylindricalCompactPerturbationRegion. The Paper constructor already combines the eight compact configurations and the selected-moving configuration. This proof uses those actual accepted suppliers and does not rely on an unaccepted NativeNeckCloseness wrapper.

## Whole-tail argument

Take the one-level extraction, N = 0, sole centre zero, no concentration set. The matched completed central level agrees with the extracted central map throughout the closed strip, and its exterior full chord paths are the prescribed original paths.

Given a target tolerance theta, choose epsilon smaller than theta and less than half the distance between distinct elements of each finite full-chord carrier. The accepted escaping-window/near-chord lemma gives one R and one eventual n threshold such that every negative slice s <= -R is epsilon-close to some complete negative chord, and similarly for s >= R on the positive side.

Fix n and s <= -R. The individual native endpoint limit of this n-th strip gives a <= s whose slice is epsilon-close to the prescribed negative chord. Every slice of [a,s] stays within epsilon of the finite full-chord set. The slice path is continuous. The accepted separated-path lemma forces the chord label near its endpoint s to equal the prescribed endpoint. Here a may depend on n and s; no uniform rate or uniform endpoint convergence premise is needed. The same proof applies to the positive tail using a farther b >= s.

Thus the entire tails converge uniformly to the fixed prescribed endpoint chords, uniformly in n after the near-chord threshold.

## Compactified-square convergence and index

Enlarge R so the limiting central strip's own two tails are close to its endpoint chords. Local uniform convergence on the compact central rectangle [-R,R] × [0,1] gives uniform closeness there. On the tails the triangle inequality through the fixed chord gives uniform closeness, and the compactified infinite columns are literally those same full chord paths. This proves uniform convergence on the compactified square along the original extraction subsequence.

For the unchanged index assertion, keep the full original collared class conservation and chain-index identity Open. Apply them in the one-level/no-bubble case. If the class theorem uses a further subsequence to identify the class, it establishes an equality of the already fixed limiting index with k; it does not replace the convergence statement by one for only that further subsequence.

No coefficient-label equality is substituted for the collared relative class. No original endpoints, weight, frame, selected datum or quotient convention is changed. All nine original K types remain covered by the accepted Paper suppliers.

The retirement eliminates a redundant deduction, not the class or index construction. It should be counted only with the full original dependency ancestry preserved.
