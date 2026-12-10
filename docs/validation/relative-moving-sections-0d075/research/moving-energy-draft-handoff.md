# J-only finite-energy adapter: research handoff

Status: source draft only, outside the active eleven-root contribution manifest. No fresh Lean compiler or exhaustive axiom audit has been run on this draft.

Draft: `NativeRelativeContinuationSectionMovingEnergy.lean`

SHA-256: `1d62efdc781a8417050cba43a6dfce7146c4934a55f9f71a70003a38295a9300`.

## Exact mathematical change

The existing fixed-tail theorem requires complete continuation-data equality with strip data on `Iic 0` and `Ici 1`. Those hypotheses are stronger than what its density estimate uses. Its only use of them is the equality

```lean
A.complexStructure.tangentEndomorphism
  ((continuationBoundedLength 1 z.1, z.2), x) =
A.complexStructure.tangentEndomorphism (z, x)
```

The draft exposes precisely this equality as the generic hypothesis. It then reuses the original compact-image estimate: bound the ambient two-form on the actual compact image of the compactified map, bound the ambient J operator on the bounded coefficient clock and that same image, and use the literal equation to identify the original density with the tame quadratic expression in the original longitudinal derivative. The physical map and its derivative are never precomposed with the bounded clock.

The resulting pointwise bound is the original one:

```lean
|continuationDensity A q z| ≤
  B * ‖fderiv ℝ (i ∘ stripMap q) z (1, 0)‖ ^ 2
```

Square integrability of that same derivative then gives integrability of the same density. No global target compactness, finite-energy premise, new Hamiltonian-tail hypothesis, or replacement continuation datum is introduced.

## Original translated moving family

The added `translatedData_structure_at_boundedLength` lemma unfolds the existing translated family and uses `data_structure`. Both sides are the original strip-data endomorphism evaluated at `(z.2,x)`. This holds for every real neck, both unrestricted relative Hilbert directions, and every real cutoff.

The final wrapper applies the generic energy result to the literal `translatedData Kplus Kminus bplus bminus T c`, the same compactified map q, its actual equation, and its own ambient longitudinal derivative. It does not require a sign condition on T or fixed Hamiltonian collars.

This does not construct a completed-zero native atlas. In particular, smoothness and the L² derivative estimate remain inputs. The gauged-centre longitudinal estimate in handoff §3.2 and the subsequent recovery/topology adapters remain separate work.

## Source and dependency checks

The density-bound proof is identical modulo whitespace to the original proof after replacing only its fixed-tail `hSame` case split by `hJcap z x`. The integrability proof is identical modulo whitespace after changing the supplier name and replacing `hNeg hPos` by `hJcap`. Exact comparison results are recorded in `moving-energy-draft-proof-reuse-review.json`.

The static import closure contains 635 project modules. Of these, 630 match the qualified inherited cohort byte-for-byte. Five are outside that cohort:

- `JainFirst.Pairwise.NativeSelectedContinuationZeroChartsEnergy`
- `JainFirst.Unconditional.CrossBlock.Compactness.DensityBound`
- `JainFirst.EmbeddedStripAreaBound`
- `JainFirst.NativeStripDensityBound`
- `JainFirst.Unconditional.CrossBlock.Compactness.Basic`

There are no missing project source files and no new direct external dependency boundaries in the static source closure. This is recorded in `moving-energy-draft-import-review.json`; it is not binary qualification. The five additional project modules must be qualified or freshly built before proposing a strict check of this draft.

No active manifest, blueprint status, paper text, branch, or ref was changed by this research.
