module

public import JainFirst.CompactnessG3cGlobalRemoval
public import JainFirst.CompactnessG3cBoundarySmooth

/-!
# Conditional smooth boundary filling

The finite-area boundary removal theorem gives a weak solution with a Sobolev exponent
above two. Local Sobolev regularity of every order in that adapted chart suffices to
obtain a smooth filling with the within-derivative equation at the boundary.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {j : N → M} {form : SmoothTwoForm I M} {hω : form.IsNondegenerate}
  {J : SmoothAlmostComplexStructure I M} {u : ℂ → M} {z₀ : ℂ} {R : ℝ} {q : M}

/-- A continuous finite-area boundary filling is smooth if its weak solution in the adapted
chart satisfies the local Sobolev bootstrap. -/
theorem exists_smooth_boundary_filling_of_tendsto_of_memWkpLoc
    (hL : hω.IsLagrangianEmbedding I' j) (hJ : form.Tames J)
    (hz₀ : z₀.im = 0) (hR : 0 < R) (hq : q ∈ range j)
    (hlim : Tendsto u (𝓝[boundaryHalfPlane \ {z₀}] z₀) (𝓝 q))
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball z₀ R \ {z₀})))
    (hcr : ∀ z ∈ boundaryHalfPlane ∩ (ball z₀ R \ {z₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (hub : ∀ z ∈ ball z₀ R \ {z₀}, z.im = 0 → u z ∈ range j)
    (hE : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball z₀ R))
    (hboot : ∀ (ψ : PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) ∞) (r : ℝ) (p : ENNReal),
      r ∈ Ioo 0 R → 2 < p → p < ⊤ →
      (∀ ⦃x : M⦄, x ∈ ψ.source → (ψ x ∈ boundaryPlane (finrank ℝ F) ↔ x ∈ range j)) →
      (∀ x ∈ ψ.target ∩ boundaryPlane (finrank ℝ F),
        J.chartPushforward ψ.toOpenPartialHomeomorph x = boundaryStandardComplex (finrank ℝ F)) →
      ∀ (v : ℂ → M), MapsTo v (boundaryHalfPlane ∩ ball z₀ r) ψ.source →
        IsWeakCauchyRiemannOn p (boundaryHalfPlane ∩ ball z₀ r)
          (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0 (ψ ∘ v) →
        ∀ k : ℕ, MemWkpLoc p (boundaryHalfPlane ∩ ball z₀ r) k (ψ ∘ v)) :
    ∃ q' ∈ range j, ∃ r ∈ Ioo 0 R, let v := Function.update u z₀ q'
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v (boundaryHalfPlane ∩ ball z₀ r) ∧
      ∀ z ∈ boundaryHalfPlane ∩ ball z₀ r,
        mfderivWithin 𝓘(ℝ, ℂ) I v boundaryHalfPlane z Complex.I =
          J (v z) (mfderivWithin 𝓘(ℝ, ℂ) I v boundaryHalfPlane z (1 : ℂ)) := by
  classical
  obtain ⟨q', hq', -, -, ψ, r, p, hr, hp, hp', hψL, hstd, hmaps, hweak⟩ :=
    exists_weak_lagrangian_boundary_filling_above_two_of_tendsto hω hJ hL hz₀ hR hq hlim
      hu hcr hub hE
  let v := Function.update u z₀ q'
  let Ω : TopologicalSpace.Opens ℂ := ⟨ball z₀ r, isOpen_ball⟩
  let S := (Ω : Set ℂ) ∩ boundaryHalfPlane
  have hS : S = boundaryHalfPlane ∩ ball z₀ r := inter_comm _ _
  have hW (k : ℕ) : MemWkpLoc p S k (ψ ∘ v) := by
    rw [hS]
    exact hboot ψ r p hr hp hp' hψL hstd v hmaps hweak k
  have hw : IsWeakCauchyRiemannOn p S
      (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0 (ψ ∘ v) := by
    simpa only [hS] using hweak
  have hmap : MapsTo v S ψ.source := by simpa only [hS] using hmaps
  have hchart : ContDiffOn ℝ ∞ (ψ ∘ v) S := by
    rw [contDiffOn_infty]
    intro k
    obtain ⟨V, hSV, -, f, hf, hae⟩ :=
      MemWkpLoc.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg (Ω := Ω) (k := k) hp (hW (k + 1))
    have hclose : S ⊆ closure (interior S) :=
      subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen
    exact (hf.mono hSV).congr (Measure.eqOn_of_ae_eq hae hw.continuousOn
      (hf.continuousOn.mono hSV) hclose)
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v S :=
    (ψ.symm.contMDiffOn.comp (contMDiffOn_iff_contDiffOn.2 hchart)
      (fun _ hz ↦ ψ.map_source (hmap hz))).congr (fun _ hz ↦ (ψ.left_inv (hmap hz)).symm)
  have hc := (contMDiffOn_boundary_of_chart_memWkpLoc_four (Ω := Ω) ψ hp hmap hw (hW 4)).2
  refine ⟨q', hq', r, hr, ?_, ?_⟩
  · simpa only [hS] using hv
  · intro z hz
    exact hc z (show z ∈ S by rwa [hS])

end JainFirst.Floer
