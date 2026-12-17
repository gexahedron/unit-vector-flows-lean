module

public import JainFirst.Unconditional.Extraction.SmallEnergy.BoundaryDensity

/-!
# Small energy: derivatives within a set under affine reparametrizations

For the affine reparametrization `A q = c + ε q` of the source `ℝ × ℝ`, the derivatives within
`A⁻¹' s` of `u ∘ A` are `ε` times the derivatives within `s` of `u` at `A q`
(`fderivWithin_comp_affine`, `mfderivWithin_comp_affine`). For the rescaled perturbation
`ε K(c + ε ·)`, the perturbed derivative within `A⁻¹' s` is `ε` times that of `u`, and the energy
density within `A⁻¹' s` is `ε²` times that of `u` (`perturbedMFDerivWithin_comp_affine`,
`floerEnergyDensityWithin_comp_affine`). These are the within-a-set versions of TauCeti's
`SmoothTwoForm.perturbedMFDeriv_rescale` and `SmoothTwoForm.floerEnergyDensity_rescale`
(McDuff–Salamon, *J-holomorphic curves*, 2nd ed., §4.2 and §8.1), needed at the edge points of a
strip, where only derivatives within the strip are meaningful. The derivatives within a set only
depend on the set near the point (`fderivWithin_congr_set_nhds`,
`floerEnergyDensityWithin_congr_set_nhds`).
-/

@[expose] public noncomputable section

open Function Set Topology TauCeti
open scoped Manifold

namespace JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false

section Affine

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem hasFDerivAt_affine (c : ℝ × ℝ) (ε : ℝ) (q : ℝ × ℝ) :
    HasFDerivAt (fun q : ℝ × ℝ ↦ c + ε • q) (ε • ContinuousLinearMap.id ℝ (ℝ × ℝ)) q :=
  ((hasFDerivAt_id q).const_smul ε).const_add c

/-- The derivative within `A⁻¹' s` of `g ∘ A`, `A q = c + ε q`. -/
theorem fderivWithin_comp_affine {g : ℝ × ℝ → Y} {s : Set (ℝ × ℝ)} {c q : ℝ × ℝ} {ε : ℝ}
    (hg : DifferentiableWithinAt ℝ g s (c + ε • q))
    (hs : UniqueDiffWithinAt ℝ ((fun q ↦ c + ε • q) ⁻¹' s) q) :
    fderivWithin ℝ (fun q ↦ g (c + ε • q)) ((fun q ↦ c + ε • q) ⁻¹' s) q =
      ε • fderivWithin ℝ g s (c + ε • q) := by
  have h := fderivWithin_comp (g := g) (f := fun q : ℝ × ℝ ↦ c + ε • q) (x := q) hg
    (hasFDerivAt_affine c ε q).differentiableAt.differentiableWithinAt (mapsTo_preimage _ _) hs
  rw [show (fun q ↦ g (c + ε • q)) = g ∘ (fun q ↦ c + ε • q) from rfl, h,
    (hasFDerivAt_affine c ε q).hasFDerivWithinAt.fderivWithin hs]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp

/-- Derivatives within a set depend only on the set near the point. -/
theorem fderivWithin_congr_set_nhds {g : ℝ × ℝ → Y} {s t T : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hT : T ∈ 𝓝 z) (hst : s ∩ T = t ∩ T) :
    fderivWithin ℝ g s z = fderivWithin ℝ g t z := by
  rw [← fderivWithin_inter hT, hst, fderivWithin_inter hT]

end Affine

section Manifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M]

omit [IsManifold I (⊤ : ℕ∞) M] in
/-- The manifold derivative within `A⁻¹' s` of `u ∘ A`, `A q = c + ε q`. -/
theorem mfderivWithin_comp_affine {u : ℝ × ℝ → M} {s : Set (ℝ × ℝ)} {c q : ℝ × ℝ} {ε : ℝ}
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I u s (c + ε • q))
    (hs : UniqueDiffWithinAt ℝ ((fun q ↦ c + ε • q) ⁻¹' s) q) :
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q ↦ u (c + ε • q)) ((fun q ↦ c + ε • q) ⁻¹' s) q =
      ε • mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u s (c + ε • q) := by
  have hA : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q : ℝ × ℝ ↦ c + ε • q)
      ((fun q ↦ c + ε • q) ⁻¹' s) q :=
    (hasFDerivAt_affine c ε q).differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
  have h := mfderivWithin_comp q hu hA subset_rfl hs.uniqueMDiffWithinAt
  rw [show (fun q ↦ u (c + ε • q)) = u ∘ (fun q ↦ c + ε • q) from rfl, h,
    mfderivWithin_eq_fderivWithin, (hasFDerivAt_affine c ε q).hasFDerivWithinAt.fderivWithin hs]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_id', id_eq, map_smul]
  rfl

/-- The perturbed derivative within `A⁻¹' s` of `u ∘ A` for the rescaled perturbation
`ε K(c + ε ·)` is `ε` times that of `u` at `A q`. -/
theorem perturbedMFDerivWithin_comp_affine (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {s : Set (ℝ × ℝ)} {c q : ℝ × ℝ} {ε : ℝ}
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I u s (c + ε • q))
    (hs : UniqueDiffWithinAt ℝ ((fun q ↦ c + ε • q) ⁻¹' s) q) :
    perturbedMFDerivWithin ω (fun w x ↦ ε * Ks (c + ε • w) x) (fun w x ↦ ε * Kt (c + ε • w) x)
        (fun w ↦ u (c + ε • w)) ((fun q ↦ c + ε • q) ⁻¹' s) q =
      ε • perturbedMFDerivWithin ω Ks Kt u s (c + ε • q) := by
  have hX (K : ℝ × ℝ → M → ℝ) : ω.hamiltonianVectorField (fun x ↦ ε * K (c + ε • q) x) =
      ε • ω.hamiltonianVectorField (K (c + ε • q)) := by
    funext x
    exact ω.hamiltonianVectorField_const_smul (f := K (c + ε • q)) ε x
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [perturbedMFDerivWithin_apply, hX, hX, mfderivWithin_comp_affine hu hs]
  simp only [FunLike.coe_smul, Pi.smul_apply, perturbedMFDerivWithin_apply,
    smul_sub, smul_comm ε]
  rfl

/-- The energy density within `A⁻¹' s` of `u ∘ A` for the rescaled perturbation is `ε²` times
that of `u` at `A q`. -/
theorem floerEnergyDensityWithin_comp_affine (ω : SmoothTwoForm I M) {Ks Kt : ℝ × ℝ → M → ℝ}
    {u : ℝ × ℝ → M} {s : Set (ℝ × ℝ)} {c q : ℝ × ℝ} {ε : ℝ}
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I u s (c + ε • q))
    (hs : UniqueDiffWithinAt ℝ ((fun q ↦ c + ε • q) ⁻¹' s) q) :
    floerEnergyDensityWithin ω (fun w x ↦ ε * Ks (c + ε • w) x)
        (fun w x ↦ ε * Kt (c + ε • w) x) (fun w ↦ u (c + ε • w))
        ((fun q ↦ c + ε • q) ⁻¹' s) q =
      ε ^ 2 * floerEnergyDensityWithin ω Ks Kt u s (c + ε • q) := by
  rw [floerEnergyDensityWithin, floerEnergyDensityWithin,
    perturbedMFDerivWithin_comp_affine ω hu hs]
  simp only [FunLike.coe_smul, Pi.smul_apply, SmoothBundleForm.eval₂_smul_left,
    SmoothBundleForm.eval₂_smul_right, smul_eq_mul]
  ring

/-- The energy density within a set depends only on the set near the point. -/
theorem floerEnergyDensityWithin_congr_set_nhds (ω : SmoothTwoForm I M)
    (Ks Kt : ℝ × ℝ → M → ℝ) (u : ℝ × ℝ → M) {s t T : Set (ℝ × ℝ)} {z : ℝ × ℝ}
    (hT : T ∈ 𝓝 z) (hst : s ∩ T = t ∩ T) :
    floerEnergyDensityWithin ω Ks Kt u s z = floerEnergyDensityWithin ω Ks Kt u t z := by
  have h : mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u s z = mfderivWithin 𝓘(ℝ, ℝ × ℝ) I u t z := by
    rw [← mfderivWithin_inter hT, hst, mfderivWithin_inter hT]
  unfold floerEnergyDensityWithin perturbedMFDerivWithin
  rw [h]

end Manifold

end JainFirst.Unconditional.Extraction.SmallEnergy
