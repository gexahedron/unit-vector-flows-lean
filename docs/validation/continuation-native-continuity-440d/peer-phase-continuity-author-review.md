# PhaseContinuity: authored minimal repair scope

Status: exact source candidate only; independent review and fresh compilation remain pending. This note is authored by the candidate preparer and is not its independent acceptance.

## Immutable bindings

Path: JainFirst/Unconditional/ContinuationCoherentCorrections/PhaseContinuity.lean.

- Baseline source at isolated coherent commit 289851a9c6cb014343b0222270956080baf2e03f: Git blob 2a0d583f1e3b0334eb0f7ecb2faafc736c8a12d4; 15011 UTF-8 bytes; SHA-256 c9a46bef04d1a7dac5488f968a3efc67bcaf01fa6582a12b2518e19c099cf68e.
- Candidate: Git blob 2829cc2baac66180437a098d335ecf924cc51072; 15004 UTF-8 bytes; SHA-256 473a48448fa86e0c13f2ea2a4fc710bfa30a7930e3d882012b02351943d9a5ca.
- Complete seventh-run compiler log: Git blob 058ec1cd9866319d41ac6fdef23faf12d65bf413; 209418 UTF-8 bytes; SHA-256 995aa0b7cad7d81e11f1f8ec005ff3793ad3cbe1d688ccc3266164d998f297df.

Both original source and complete log were fetched and rehashed. The candidate was created by exactly three unique string replacements and fetched back byte-for-byte. No branch or ref was changed.

## Actual diagnostics addressed

The original completed log reports PhaseContinuity as the sole failing module. Framed, FramedFinite and FramedFiniteContinuity built during the incremental stage. Fresh checks had not started.

At original lines 97–98, physicalPhaseExtension_on_ray leaves precisely:

    (if h : F.neck ≤ R.val then F.functional ⟨R.val, h⟩ else 0) = F.functional R

The old simp-list entry dif_pos R.property is both deprecated and reported unused. The candidate retains the existing, actually exercised unfolding step and applies the positive-branch equality directly to its residual goal:

    simp only [physicalPhaseExtension, neckRayInclusion]
    exact dite_eq_left R.property

The locked Lean source is commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, src/Init/Core.lean. Its dite_eq_left theorem states, with implicit decidability and branch functions, that dite c t e = t hc for hc : c. The adjacent dif_pos declaration is a deprecated alias of that exact theorem. The source was read at the immutable URL:
https://github.com/leanprover/lean4/blob/611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9/src/Init/Core.lean

Here R.property is the original positive-branch proof. The resulting F.functional ⟨R.val, R.property⟩ is the same supplied F.functional R by subtype eta and proof irrelevance. No equality between independently selected phase functionals is introduced.

At original line 204 the compiler explicitly recommends the generic zero_apply in place of ContinuousLinearMap.zero_apply. The candidate changes only that name in the existing simp proof from hzero and the surjective preimage of 1. It proves the same contradiction 0 = 1.

At original line 281, only the inner index name in shift : ∀ i, ℝ → ℝ is unused. It is renamed to _i, exactly as the diagnostic recommends. This is an alpha-renaming of a bound variable, not removal of the shift-family parameter or a change to its inferred domain.

## Exact source delta

    - simp only [physicalPhaseExtension, neckRayInclusion, dif_pos R.property]
    + simp only [physicalPhaseExtension, neckRayInclusion]
    + exact dite_eq_left R.property

    - simpa only [hzero, ContinuousLinearMap.zero_apply] using hx
    + simpa only [hzero, zero_apply] using hx

    - {shift : ∀ i, ℝ → ℝ}
    + {shift : ∀ _i, ℝ → ℝ}

All other bytes are unchanged. Public names, mathematical types and conclusions remain the same; the last declaration's written bound-variable name changes as disclosed above. The original phase extension, its zero branch before the physical neck, same-gauge pullback, open phase neighborhood, original inclusion, final Newton ray, selected corrections, threshold and equation certificate are untouched.

No linter suppression, proof option, resource limit, new axiom, premise, radius restriction, state selection or frame identification was added. The candidate has not been compiled locally; the recorded successful build of earlier modules is not a successful build of this repaired module or of the full producer.
