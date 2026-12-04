module

public import JainFirst.Floer.GraphDiscSection
public import JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Floer.GraphDiscSection
import all JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Floer.RoundDiscProductSection
import all Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Transport of the actual graph section through literal regroupings

The source transport acts on all three original raw slots. The target
transport is the actual Lp action of the same inverse linear isometry.
The physical map is transported by the genuine manifold diffeomorphism,
and the chain rule identifies the constructed section with its actual
Cauchy--Riemann expression.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {E F H K M N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Pull back the physical frame through the actual inverse regrouping,
then read its value in the original tangent model. -/
def graphDiscRegroupFrame (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (y : N) (b : TangentSpace I' y ≃L[ℝ] F) :
    TangentSpace I (φ.symm y) ≃L[ℝ] E :=
  ((φ.symm.mfderivToContinuousLinearEquiv (by simp) y).symm.trans b).trans
    R.symm.toContinuousLinearEquiv

/-- The actual manifold chain rule transports the physical residual,
with no surrogate product operator or assumed section identity. -/
theorem graphDiscRegroup_physicalResidual (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
    (hφ : ∀ (y : N) (v : TangentSpace I' y),
      mfderiv I' I φ.symm y (B y v) =
        A (φ.symm y) (mfderiv I' I φ.symm y v))
    (m : ℂ → N) (hm : ContMDiffOn 𝓘(ℝ, ℂ) I' ∞ m closedDisc)
    (z : ℂ) (hz : z ∈ openDisc) (b : TangentSpace I' (m z) ≃L[ℝ] F) :
    roundDiscPhysicalResidual (φ.symm ∘ m) z (graphDiscRegroupFrame R φ (m z) b) A =
      R.symm (roundDiscPhysicalResidual m z b B) := by
  have hn : closedDisc ∈ 𝓝 z :=
    mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
  have hd := (hm.contMDiffAt hn).mdifferentiableAt (by simp)
  let e := φ.symm.mfderivToContinuousLinearEquiv (by simp) (m z)
  have hD (v : TangentSpace 𝓘(ℝ, ℂ) z) :
      mfderivWithin 𝓘(ℝ, ℂ) I (φ.symm ∘ m) closedDisc z v =
        e (mfderivWithin 𝓘(ℝ, ℂ) I' m closedDisc z v) := by
    simp only [mfderivWithin_of_mem_nhds hn]
    rw [mfderiv_comp z (φ.symm.contMDiff.mdifferentiableAt (by simp)) hd]
    rfl
  let Dx := mfderivWithin 𝓘(ℝ, ℂ) I' m closedDisc z
    ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm 1)
  let Dy := mfderivWithin 𝓘(ℝ, ℂ) I' m closedDisc z
    ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm Complex.I)
  have hJ : A (φ.symm (m z)) (e Dx) = e (B (m z) Dx) := (hφ (m z) Dx).symm
  unfold roundDiscPhysicalResidual
  rw [hD, hD]
  change R.symm (b (e.symm (e Dy - A (φ.symm (m z)) (e Dx)))) =
    R.symm (b (Dy - B (m z) Dx))
  rw [hJ, ← e.map_sub, e.symm_apply_apply]

/-- Transport a constructed section with its unchanged represented core,
same boundary support and the exact native raw-jet completion. -/
theorem exists_graphDiscRegroupSection (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (P : ℂ → Submodule ℝ F)
    (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
    (hφ : ∀ (y : N) (v : TangentSpace I' y),
      mfderiv I' I φ.symm y (B y v) =
        A (φ.symm y) (mfderiv I' I φ.symm y v))
    (centre : ℂ → N) (support : Set N)
    (d : GraphDiscSection (p := p) P B centre support) :
    Nonempty (GraphDiscSection (p := p) (graphDiscRegroupPlanes R P) A
      (φ.symm ∘ centre) (φ ⁻¹' support)) := by
  let G := graphDiscRegroupDomain (p := p) R P
  let T := R.symm.toContinuousLinearEquiv.toContinuousLinearMap.compLpL p μ
  obtain ⟨hU, h0, hC, hD⟩ := graphDiscRegroup_neighbourhood R P
    d.open_U d.zero_core d.core_subset d.core_dense
  refine ⟨{
    U := G ⁻¹' d.U, core := G ⁻¹' d.core,
    map := fun x z ↦ φ.symm (d.map (G x) z),
    frame := fun x z ↦ graphDiscRegroupFrame R φ (d.map (G x) z) (d.frame (G x) z),
    residual := fun x ↦ T (d.residual (G x)),
    open_U := hU, zero_core := h0, core_subset := hC, core_dense := hD,
    map_zero := ?_, tube := graphDiscRegroup_tube R φ P d.tube,
    boundary := ?_, core_smooth := ?_, residual_smooth := ?_,
    residual_zero := ?_, residual_physical := ?_
  }⟩
  · funext z
    rw [G.map_zero, d.map_zero]
    rfl
  · intro x hx w
    change φ (φ.symm (d.map (G x) w)) ∈ support
    rw [φ.apply_symm_apply]
    exact d.boundary (G x) hx w
  · intro x hx
    exact φ.symm.contMDiff.comp_contMDiffOn (d.core_smooth (G x) hx)
  · exact T.contDiff.comp_contDiffOn
      (d.residual_smooth.comp G.toContinuousLinearMap.contDiff.contDiffOn (fun _ hx ↦ hx))
  · rw [G.map_zero, d.residual_zero, T.map_zero]
  · intro x hx
    have ho : ∀ᵐ z ∂μ, z ∈ openDisc := by
      unfold surfaceMeasure
      exact ae_restrict_mem isOpen_ball.measurableSet
    filter_upwards [R.symm.toContinuousLinearEquiv.toContinuousLinearMap.coeFn_compLpL
      (d.residual (G x)), d.residual_physical (G x) hx, ho] with z hT hf hz
    rw [hT, hf]
    exact (graphDiscRegroup_physicalResidual R φ A B hφ (d.map (G x))
      (d.core_smooth (G x) hx) z hz (d.frame (G x) z)).symm

end JainFirst.NativeInterface.V2
