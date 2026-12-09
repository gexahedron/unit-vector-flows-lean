module

public import JainFirst.StripCompatibleVariation
public import TauCeti.Geometry.Symplectic.AlmostComplex.StructureVariation

/-!
# Genuine compatible deformations realizing localized strip variations

The compatible cutoff direction is the velocity of an actual family of compatible
structures, obtained from the pinned exponential-conjugation tangent path. The family is
jointly smooth in time and the cutoff variable. This supplies genuine compatible paths;
a Banach atlas of all time-dependent structures is a separate construction.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti Topology

namespace JainFirst.UREG

variable {S X V : Type*} [TopologicalSpace S] [T2Space S] [LocallyCompactSpace S]
  [MeasurableSpace S] [OpensMeasurableSpace S] {μ : Measure S} [μ.IsOpenPosMeasure]
  [IsFiniteMeasureOnCompacts μ]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A localized positive compatible variation is realized by a jointly smooth family of
compatible structures, with exactly that velocity at zero. -/
theorem exists_compatibleDeformation_integral_pos {σ : SymplecticForm V}
    {J : X → AlmostComplexStructure V} {n : ℕ∞}
    (hJ : ContDiff ℝ n fun x ↦ LinearMap.toContinuousLinearMap (J x).toLinearMap)
    (hJσ : ∀ x, σ.Compatible (J x)) {u : S → X} {w : S → V}
    {η : S → V →L[ℝ] ℝ} {z₀ : S}
    (hu : ∀ᶠ z in 𝓝 z₀, ContinuousAt u z) (hw : ∀ᶠ z in 𝓝 z₀, ContinuousAt w z)
    (hη : ∀ᶠ z in 𝓝 z₀, ContinuousAt η z) (hinj : (𝓝 (u z₀)).comap u ≤ 𝓝 z₀)
    (hw₀ : w z₀ ≠ 0) (hη₀ : η z₀ ≠ 0) {W : Set X} (hW : W ∈ 𝓝 (u z₀)) :
    ∃ Y : X → V →L[ℝ] V, ContDiff ℝ n Y ∧ HasCompactSupport Y ∧ tsupport Y ⊆ W ∧
      (∀ x, (Y x : Module.End ℝ V) ∈ σ.compatibleTangentSpace (J x)) ∧
      0 < ∫ z, η z (Y (u z) (w z)) ∂μ ∧
      (∀ t x, σ.Compatible ((J x).tangentPath (Y x) t)) ∧
      (∀ x, HasDerivAt (fun t ↦
        LinearMap.toContinuousLinearMap ((J x).tangentPath (Y x) t).toLinearMap) (Y x) 0) ∧
      ContDiff ℝ n (fun p : ℝ × X ↦
        LinearMap.toContinuousLinearMap ((J p.2).tangentPath (Y p.2) p.1).toLinearMap) := by
  obtain ⟨Y, hY, hYc, hYW, hYJ, hpos⟩ :=
    exists_contDiff_mem_compatibleTangentSpace_integral_pos (μ := μ) hJ
      (fun x ↦ (hJσ x).invariant) (hJσ _).tames hu hw hη hinj hw₀ hη₀ hW
  refine ⟨Y, hY, hYc, hYW, hYJ, hpos, fun t x ↦ (hJσ x).tangentPath (hYJ x) t,
    fun x ↦ AlmostComplexStructure.hasDerivAt_tangentPath
      (SymplecticForm.compatibleTangentSpace_le_tangentSpace (hYJ x)), ?_⟩
  apply contMDiff_iff_contDiff.1
  intro p
  exact AlmostComplexStructure.contMDiffAt_tangentPath
    ((hJ.comp contDiff_snd).contMDiff p) ((hY.comp contDiff_snd).contMDiff p)
    (contDiff_fst.contMDiff p)

end JainFirst.UREG
