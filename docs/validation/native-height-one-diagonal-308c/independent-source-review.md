# Independent mathematical and audit-source review

Reviewer: the compact-comparison simplification agent, separate from the implementation and compiler lane. This review concerns the exact source available on 9 December 2026 in the isolated native-diagonal worktree based on main `14389c1bebb71335e2ad8bbecb51409c475c9fc8`. Fresh compiler evidence remains separate.

## Decision

Accept the source statements as a genuine reduction of the original finite native-matrix hypothesis: one scalar diagonal entry of the square replaces the entire square-zero matrix identity. No additional unproved carrier, support, coefficient-specialization or native-symmetry adapter is hidden in the public statements. This does not prove the scalar geometric identity itself and does not change current main blueprint statuses.

## Original-contract comparison

The two concluding public theorems use the original `D`, its first-height Hamiltonian, the original antipodal/factor-swap compatibility, the original entire isolated-strip fibres, the original parity statement, the original field and the original incident units with their original compatible automorphism. Comparing with `nativeHeightFiniteMatrix_eq_zero` in `NativeHeightFiniteVertex.lean`, the only altered mathematical input is the full square identity becoming its `(false,false)` diagonal entry.

In particular `hParity` remains explicit; the contribution does not infer a Fredholm-index statement from the mere fact that a point is isolated. The finite type is on every complete original isolated fibre, not a chosen finite subset. All coefficients are evaluated by `nativeModuliWeight` over the supplied field. The carrier is unchanged when the conclusion is transferred to arbitrary native chords by `nativeHeightFourChordEquiv`.

The selected label `(false,false)` is not silently identified with a named manuscript extremum. The existing native Hamiltonian sign and Boolean-label convention need an explicit comparison if a later consumer uses a different distinguished extremum.

## Cross-fibre derivation

The signed class formula is used in the correct direction. `StripAntiSymmetry.isolatedStripHomeomorph_polygonClass` contributes the source-reversal minus sign, and `nativeHeightReversal_labelledClassMap` identifies the same labelled antipodal map. `exists_nativePolygonWeight_antipode_scalar` applies to every class with the same literal boundary chain. `nativeModuli_boundary_eq` provides exactly that equality for the entire same-ended fibre. Thus the scalar is an actual unit depending on the fibre; no equality of independently normalized evaluations is assumed.

The empty fibre is handled directly. For a nonempty fibre, a reference orbit determines the one unit, and the same homeomorphism transports the finite sum to the reversed full-endpoint fibre. The proof does not need any additional degree-preservation or index-preservation hypothesis: it uses the existing homeomorphism of the original isolated quotient.

## Algebraic check

For `x=(o,i)` write `Px=(!o,i)` and `ρx=(o,!i)`. The existing native support theorem leaves only `M(Px,x)` in column `x`. The chosen diagonal yields the product of the two remaining coefficients in endpoint bit `false`. The existing semilinear swap makes one a unit times the field automorphism of the other, so the no-zero-divisors argument makes both zero. The newly derived reversal transports their vanishing to the two coefficients with endpoint bit `true`. These are all four remaining entries. The private finite matrix lemma does not introduce any public shape hypothesis; its public consumer supplies shape and both symmetries from original native theorems.

## Audit-source inventory

The implementation has five required public theorem heads and one private algebraic helper, with generated declarations additionally covered by origin scanning. The audit imports the owner directly with both `public import` and `import all`, checks public visibility, nonprivate names, actual owner and theorem kind for every required head, rejects duplicate required names, and enumerates every declaration whose origin is the owned module. It recursively rejects axioms other than `propext`, `Classical.choice` and `Quot.sound`.

The audit's exhaustive scan does not rely on the five-name list to decide which originating declarations receive axiom checking. The private helper and any generated private bodies are included by the origin test. Fresh audit output should still be independently checked for the reported origin count, all five actual exported types, and successful completion.

## Limits

This source discharges the two adapters newly proposed by the earlier simplification, `vertex-zero--cross-fibre-reversal` and `vertex-zero--one-diagonal-native`. They were not two Open records on unchanged main. The actual compactification, weighted boundary identity and potential cancellation for the chosen diagonal remain with their original geometric producers. Successful compilation of this source alone must not be reported as completion of those producers or of the whole conditional `vertex-zero` result.

## Reviewed source bindings

- `JainFirst/Pairwise/NativeHeightOneDiagonal.lean`: SHA256 `e79b02becc12f702554807b542bcce84c47a2f9e67414926918acb6be6965b1f`.
- `JainFirst/Pairwise/NativeHeightOneDiagonalAudit.lean`: SHA256 `ae8393545464eaaa4e49fb2ad04c7e337455a35057d34f3ca99cc042b30f90d4`.
