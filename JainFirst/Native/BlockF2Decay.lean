module

public import JainFirst.Native.BlockF2Branes
public import JainFirst.Native.BlockC2Geometry
public import JainFirst.StripEndsc
public import JainFirst.StripLevelsMatching
import all JainFirst.Native.SliceCornerChords
import all JainFirst.Native.BlockFEnds
import all JainFirst.Native.BlockFTangents
import all JainFirst.Floer.Strip
import all JainFirst.Floer.SphereProduct
import all JainFirst.TiltedTorusTransverse
import all Mathlib.Basic.Real.Basic
import all Mathlib.Analysis.Calculus.FDeriv.Defs
import all Mathlib.Analysis.Normed.Field.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Chart
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.UniformSpace.CompactConvergence

/-!
# Actual C¹ exponential decay of block strips

Native compactified strips converge uniformly at both ends. The actual embedded
brane presentations, transverse corners, closed-strip equation and finite energy
therefore discharge every premise of the integrated C¹ decay theorem. The closed
equation and energy comparison are supplied by the compactness lane.

The conclusions retain the Darboux chart, boundary images and its spectral gap.
They are not the all-orders, every-chart V2 decay acceptance. In particular no
common gap for all strips or higher-derivative estimate is inferred here.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Module Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.TiltedTorus
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private theorem closedStrip_eq_prod :
    closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
  ext z
  simp only [closedStrip, mem_ofPred_eq, mem_prod, mem_univ, true_and]

/-- The native positive-end convergence is joint and uniform along the closed width. -/
theorem strip_tendsto_atInput {t : ℝ} {input output : Chord t}
    (u : Floer.Strip stripData input output) :
    Tendsto (stripMap u.map) (atTop ×ˢ 𝓟 (Icc (0 : ℝ) 1))
      (𝓝 (input.val chordStart)) := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    u.tendsto_slice_atInput) univ isCompact_univ
  have h' := (tendstoUniformlyOn_univ.mp h).comp chordParameter
  have hc : (fun r : ℝ ↦ input.val (chordParameter r)) =
      fun _ ↦ input.val chordStart := by
    funext r
    exact chord_constant input _
  change TendstoUniformly (fun n r ↦ u.slice n (chordParameter r))
    (fun r ↦ input.val (chordParameter r)) atTop at h'
  rw [hc] at h'
  exact tendsto_prod_principal_iff.mpr h'.tendstoUniformlyOn

/-- The native negative-end convergence is joint and uniform along the closed width. -/
theorem strip_tendsto_atOutput {t : ℝ} {input output : Chord t}
    (u : Floer.Strip stripData input output) :
    Tendsto (stripMap u.map) (atBot ×ˢ 𝓟 (Icc (0 : ℝ) 1))
      (𝓝 (output.val chordStart)) := by
  have h := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp
    u.tendsto_slice_atOutput) univ isCompact_univ
  have h' := (tendstoUniformlyOn_univ.mp h).comp chordParameter
  have hc : (fun r : ℝ ↦ output.val (chordParameter r)) =
      fun _ ↦ output.val chordStart := by
    funext r
    exact chord_constant output _
  change TendstoUniformly (fun n r ↦ u.slice n (chordParameter r))
    (fun r ↦ output.val (chordParameter r)) atBot at h'
  rw [hc] at h'
  exact tendsto_prod_principal_iff.mpr h'.tendstoUniformlyOn

private theorem strip_lower_range {t : ℝ} {input output : Chord t}
    (u : Floer.Strip stripData input output) (s : ℝ) :
    stripMap u.map (s, 0) ∈ range (lowerParam t) := by
  rw [range_lowerParam]
  simpa [stripMap, chordParameter] using u.atLower (stripParameter s)

private theorem strip_upper_range {t : ℝ} {input output : Chord t}
    (u : Floer.Strip stripData input output) (s : ℝ) :
    stripMap u.map (s, 1) ∈ range upperParam := by
  rw [range_upperParam]
  simpa [stripMap, chordParameter] using u.atUpper (stripParameter s)

private theorem embedded_corner_transverse {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (p : Corner t) {a : Fin 3 → Circle} {b : TrineLevel}
    (ha : lowerParam t a = p.val) (hb : upperParam b = p.val) :
    IsCompl (mfderiv LowerModel vertexModel (lowerParam t) a).range
      (mfderiv UpperModel vertexModel upperParam b).range := by
  rw [lowerParam_range_eq_tangent ht0 ht a (ha.symm ▸ p.property.2),
    upperParam_range_eq_tangent ht0 ht b (hb.symm ▸ p.property.1), ha, hb]
  exact vertex_mvfderiv_isCompl ht0 ht p.val p.property

/-- Every actual block strip has quantitative C¹ decay at its positive end, including
both Lagrangian sides, in simultaneous symplectic coordinates of the actual corner. -/
theorem strip_C1_decay_atInput {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    {input output : Corner t}
    (u : Floer.Strip stripData (cornerChord input) (cornerChord output)) :
    ∃ (ψ : PartialDiffeomorph vertexModel 𝓘(ℝ, BoundaryCoordinates 3)
        (Fin 3 → UnitSphere) (BoundaryCoordinates 3) ∞)
      (P₁ : Submodule ℝ (BoundaryCoordinates 3)),
      input.val ∈ ψ.source ∧ ψ input.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (vertexTorus t) (boundaryPlane 3) ∧
      ψ.toOpenPartialHomeomorph.IsImage trine P₁ ∧ Disjoint (boundaryPlane 3) P₁ ∧
      (∀ y ∈ ψ.source, ∀ v w : TangentSpace vertexModel y,
        (sphereProductForm (Fin 3)).eval₂ y v w = stripEndSymplecticForm 3
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y v)
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y w)) ∧
      (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
        boundaryStandardComplex 3 ∧
      ∃ γ > 0, IsStripSpectralGap (boundaryStandardComplex 3) (boundaryPlane 3) P₁ γ ∧
        ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0, ∀ᶠ s : ℝ in atTop,
          ∀ r ∈ Icc (0 : ℝ) 1, stripMap u.map (s, r) ∈ ψ.source ∧
            ‖ψ (stripMap u.map (s, r))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s, r)‖ ≤
                C * Real.exp (-rate * s) := by
  obtain ⟨a, ha⟩ := (range_lowerParam t).symm ▸ input.property.1
  obtain ⟨b, hb⟩ := range_upperParam.symm ▸ input.property.2
  have hn : finrank ℝ (Fin 3 → EuclideanSpace ℝ (Fin 1)) = 3 := by
    simp [Module.finrank_pi_fintype]
  have hs := u.smooth.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
  rw [closedStrip_eq_prod] at hs
  have hph := strip_isPseudoholomorphicOn u
  rw [closedStrip_eq_prod] at hph
  have hlim := strip_tendsto_atInput u
  change Tendsto (stripMap u.map) _ (𝓝 input.val) at hlim
  rw [← ha] at hlim
  have h := exists_stripEndC1_le_exp_atTop (I := vertexModel)
    (sphereProductForm_isSymplectic (Fin 3))
    (productStructure_compatible (Fin 3)) (lowerParam_lagrangian t) upperParam_lagrangian
    (ha.trans hb.symm) (embedded_corner_transverse ht0 ht input ha hb) hs hph
    (strip_lower_range u) (strip_upper_range u) hlim (strip_metricEnergy_ne_top u)
  dsimp only at h
  rw [hn] at h
  rw [closedStrip_eq_prod]
  simp only [ha, range_lowerParam, range_upperParam, vertexModel] at h
  convert h using 1

/-- Every actual block strip has quantitative C¹ decay at its negative end, including
both sides. The upper trine is the normalized real plane after reversal. -/
theorem strip_C1_decay_atOutput {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    {input output : Corner t}
    (u : Floer.Strip stripData (cornerChord input) (cornerChord output)) :
    ∃ (ψ : PartialDiffeomorph vertexModel 𝓘(ℝ, BoundaryCoordinates 3)
        (Fin 3 → UnitSphere) (BoundaryCoordinates 3) ∞)
      (P₀ : Submodule ℝ (BoundaryCoordinates 3)),
      output.val ∈ ψ.source ∧ ψ output.val = 0 ∧
      ψ.toOpenPartialHomeomorph.IsImage (vertexTorus t) P₀ ∧
      ψ.toOpenPartialHomeomorph.IsImage trine (boundaryPlane 3) ∧
      Disjoint P₀ (boundaryPlane 3) ∧
      (∀ y ∈ ψ.source, ∀ v w : TangentSpace vertexModel y,
        (sphereProductForm (Fin 3)).eval₂ y v w = stripEndSymplecticForm 3
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y v)
          (mfderiv vertexModel 𝓘(ℝ, BoundaryCoordinates 3) ψ y w)) ∧
      (potentialProductStructure (Fin 3)).chartPushforward ψ.toOpenPartialHomeomorph 0 =
        boundaryStandardComplex 3 ∧
      ∃ γ > 0, IsStripSpectralGap (boundaryStandardComplex 3) (boundaryPlane 3) P₀ γ ∧
        ∀ rate : ℝ, 0 < rate → rate < γ → ∃ C > 0, ∀ᶠ s : ℝ in atBot,
          ∀ r ∈ Icc (0 : ℝ) 1, stripMap u.map (s, r) ∈ ψ.source ∧
            ‖ψ (stripMap u.map (s, r))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap u.map) closedStrip (s, r)‖ ≤
                C * Real.exp (rate * s) := by
  obtain ⟨a, ha⟩ := (range_lowerParam t).symm ▸ output.property.1
  obtain ⟨b, hb⟩ := range_upperParam.symm ▸ output.property.2
  have hn : finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  have hs := u.smooth.of_le (by simp : (3 : ℕ∞ω) ≤ ∞)
  rw [closedStrip_eq_prod] at hs
  have hph := strip_isPseudoholomorphicOn u
  rw [closedStrip_eq_prod] at hph
  have hlim := strip_tendsto_atOutput u
  change Tendsto (stripMap u.map) _ (𝓝 output.val) at hlim
  rw [← hb] at hlim
  have h := exists_stripEndC1_le_exp_atBot (I := vertexModel)
    (sphereProductForm_isSymplectic (Fin 3))
    (productStructure_compatible (Fin 3)) (lowerParam_lagrangian t) upperParam_lagrangian
    (ha.trans hb.symm) (embedded_corner_transverse ht0 ht output ha hb) hs hph
    (strip_lower_range u) (strip_upper_range u) hlim (strip_metricEnergy_ne_top u)
  dsimp only at h
  rw [hn] at h
  rw [closedStrip_eq_prod]
  simp only [hb, range_lowerParam, range_upperParam, vertexModel] at h
  convert h using 1

end JainFirst.Native.Slice.Block
