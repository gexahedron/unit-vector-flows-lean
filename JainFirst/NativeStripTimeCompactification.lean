module

public import JainFirst.Floer.Strip
public import TauCeti.Geometry.Manifold.Instances.OnePoint.FubiniStudy
public import TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Prod
import Mathlib.Geometry.Manifold.BumpFunction
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# A compact graph target for a strip with varying time structure

Only the time function on the source is extended. The original native family
is retained as the vertical block of a smooth tame structure on the Riemann
sphere times the target. This construction is local in the source near the
finite puncture to be filled.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "S²" => OnePoint ℂ
local notation "Jₛ" => SmoothAlmostComplexStructure.ofComplexManifold ℂ S²

/-- Strip time near a finite point extends smoothly to the compact source
sphere. A manifold bump imposes no condition on the actual family at infinity. -/
theorem exists_nativeStripTime_compactification (z₀ : ℂ) :
    ∃ τ : C^∞⟮Iℂ, S²; 𝓘(ℝ), ℝ⟯,
      ∀ᶠ z : ℂ in 𝓝 z₀, τ (z : S²) = z.im := by
  let p : S² := z₀
  let b : SmoothBumpFunction Iℂ p := Classical.choice inferInstance
  have hchart : ContMDiffOn Iℂ Iℂ ∞ (OnePoint.affineChart : S² → ℂ)
      (chartAt ℂ p).source := by
    simpa only [p, OnePoint.chartAt_coe] using
      (contMDiffOn_chart (I := Iℂ) (n := ∞) (x := p))
  let f : S² → ℝ := fun q ↦ (OnePoint.affineChart q).im
  have hf : ContMDiffOn Iℂ 𝓘(ℝ) ∞ f (chartAt ℂ p).source :=
    Complex.imCLM.contDiff.contMDiff.comp_contMDiffOn hchart
  refine ⟨⟨fun q ↦ b q • f q, b.contMDiff_smul hf⟩, ?_⟩
  have hcoe : Tendsto ((↑) : ℂ → S²) (𝓝 z₀) (𝓝 p) := OnePoint.continuous_coe.tendsto z₀
  filter_upwards [hcoe.eventually b.eventuallyEq_one] with z hz
  change b (z : S²) • (OnePoint.affineChart (z : S²)).im = z.im
  rw [show b (z : S²) = 1 from hz, one_smul, OnePoint.affineChart_coe]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (D : StripData form)
  (τ : C^∞⟮Iℂ, S²; 𝓘(ℝ), ℝ⟯)

/-- The vertical block is the native structure at the extended source time. -/
@[expose]
def nativeStripTimeGraphVertical (q : S² × M) : AlmostComplexStructure (TangentSpace I q.2) :=
  (D.complexStructure.freeze (τ q.1)).almostComplexStructureAt q.2

/-- The vertical block is jointly smooth in source and target. -/
theorem nativeStripTimeGraphVertical_contMDiff :
    ContMDiff ((Iℂ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : S² × M ↦ TotalSpace.mk' (E →L[ℝ] E)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
        q.2 (nativeStripTimeGraphVertical D τ q).toLinearMap.toContinuousLinearMap) := by
  have hτ : ContMDiff ((Iℂ).prod I) (𝓘(ℝ).prod I) ∞
      (fun q : S² × M ↦ (τ q.1, q.2)) := (τ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  apply (D.complexStructure.contMDiff_tangentEndomorphism.comp hτ).congr
  intro q
  change TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      q.2 (nativeStripTimeGraphVertical D τ q).toLinearMap.toContinuousLinearMap =
    TotalSpace.mk' (E →L[ℝ] E)
      (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y)
      q.2 (D.complexStructure.tangentEndomorphism (τ q.1, q.2))
  congr 1
  ext a
  change (nativeStripTimeGraphVertical D τ q).toLinearMap a =
    D.complexStructure.tangentEndomorphism (τ q.1, q.2) a
  rw [nativeStripTimeGraphVertical, ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  exact D.complexStructure.freeze_apply (τ q.1) q.2 a

/-- The compact graph structure combines the Riemann sphere and the actual
time-dependent native target structure. -/
@[expose]
def nativeStripTimeGraphStructure : SmoothAlmostComplexStructure ((Iℂ).prod I) (S² × M) :=
  SmoothAlmostComplexStructure.prodFamily Jₛ (nativeStripTimeGraphVertical D τ)
    (nativeStripTimeGraphVertical_contMDiff D τ)

/-- The product form tames the compact graph structure without requiring
any globally fixed vertical structure. -/
theorem nativeStripTimeGraphStructure_tames :
    (OnePoint.fubiniStudyForm.prod form).Tames (nativeStripTimeGraphStructure D τ) := by
  apply SmoothAlmostComplexStructure.tames_prodFamily _ _ _ OnePoint.compatible_fubiniStudyForm.tames
  intro q v hv
  rw [nativeStripTimeGraphVertical,
    ContMDiffAlmostComplexStructure.almostComplexStructureAt_toLinearMap]
  change 0 < form.eval₂ q.2 v (D.complexStructure.freeze (τ q.1) q.2 v)
  rw [D.complexStructure.freeze_apply]
  exact D.tame (τ q.1) q.2 v hv

end JainFirst.Floer
