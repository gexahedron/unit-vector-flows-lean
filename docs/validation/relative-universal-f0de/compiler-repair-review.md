# First compiler diagnostics and independently reviewed source repairs

10 December 2026. These are source-level repair reviews. No successful fresh compilation or final audit acceptance of the repaired files is claimed here.

## Original diagnostic identity

The diagnostic came from [run 48454168620](https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/48454168620), job `148843537077`, on exact candidate `030846d7f02238dc4ae4c8aefb6031860aead1af`. The two affected implementation files were unchanged in later candidate `351b00928f33b9230870aa2f1772bfbe287ef601`.

The preserved complete job log, `default-030-job-148843537077.log`, has SHA-256 `b849ee586cb1d615ee71cc375fec1a2ab3335ce0c46067103cfe91470e52a073`. It records failed compilation of `TranslatedDirections` and `ParameterDerivative`; the downstream implementations and audit are not accepted by this run. The old run remains failed. Successful dependency progress does not change that result.

## TranslatedDirections

Repair author: `/root/coordination`. Independent source reviewer: `/root/proof_audit`.

Repaired SHA-256: `fb985e311da00cafc3ef42112689ce09c52064561cfd98127c0c83510e458552`.

The compiler reported five errors and an unused section-variable warning. Four errors arose from treating membership in the imported opaque `openComplexStrip` as definitionally equal to the imaginary-coordinate interval condition. The remaining error retained the `Homeomorph.addRight` coercion in the compact-preimage expression. The warning identified a finite-dimensionality instance unused by a private scalar support helper.

The four repairs are confined to the owned module:

- Add `import all JainFirst.StripComplexRealization`, matching the already accepted original complex-window implementation's use of the same definition.
- Explicitly simplify `Homeomorph.coe_addRight` before identifying the subtract-translation preimage.
- Make the strip-membership target explicit after exposing that original definition.
- Omit the unused `[FiniteDimensional ℝ E]` from the private fibre-zero helper.

The independent reviewer checked that these repairs expose and normalize the same existing definitions. They do not change any public hypothesis or conclusion, the union of translated supports, the fixed-neck weighted density argument, the actual operator range or the treatment of overlapping windows. Source review passes; compiler rerun is required.

## ParameterDerivative

Repair author: `/root/proof_audit`. Independent source reviewer: `/root/coordination`.

Repaired SHA-256: `98fb9551818c10e5e70d39a3a14770bf52583601465694a04d9248df8ee6798e`.

The independent review compared the entire repair against the exact published `351b009` file and the original compiler diagnostics. The two affine-line derivative proofs now explicitly simplify `id_eq`, exactly matching the reported residual `id r` expressions. The relative-column proof normalizes the remaining zero neck increment with `smul_zero` and `add_zero` after the same affine residual identity. The public spatial-coefficient readout theorem omits the two compiler-reported unused `ProperSpace` dictionaries for the fibre and feature spaces.

The omission only removes redundant class premises from that theorem; it adds no hypothesis. The same full moving-gauge residual is differentiated, the relative direction is still `(0, dc)`, and its exact effective Hamiltonian, coefficient readbacks, completed tube, weight and AE conclusion are unchanged. Source review passes; compiler rerun is required.

## Surjectivity transparency dependencies

Repair author: `/root`. Independent source reviewer: `/root/coordination`.

Repaired SHA-256: `2c8e1e232502cac735abcfe79051fa8129a12a2bb5795825aa4abba190efdfc8`.

The independent comparison with the exact published `351b009` file confirms that the only source changes are the two direct `import all` lines for `JainFirst.Native.StripAnalysis.WeightedComplexTests` and `JainFirst.StripComplexRealization`. These are precisely the explicit transparency dependencies of the accepted `NativeSelectedContinuationUniversal` template. All three theorem statements and proof bodies remain byte-for-byte unchanged.

The change addresses the concrete module-transparency issue exposed by the density diagnostics before the downstream module's first successful compilation: the section's complex-coordinate realization and the original open strip must be available to the proof's definitional reductions. It introduces no theorem premise, altered operator or changed chart. This is a source review of a preventive repair, not a claim that the old run reached or accepted `Surjectivity`. Compiler validation remains pending.

## Remaining acceptance boundary

The contribution retains six implementation origins and twenty required public heads. The repaired sources, their dependency descendants and the exhaustive audit require fresh exact-source checks. Any further source repair must receive its own source identity and review; no earlier transcript certifies later bytes. The exact final full types and recursive axiom inventory remain part of the independent acceptance gate described in [final-source-checklist.md](final-source-checklist.md).
