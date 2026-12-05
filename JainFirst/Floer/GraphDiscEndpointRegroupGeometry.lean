module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphDiscRegroupSection
import all JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
import all JainFirst.Floer.RoundDiscRawLinearCoordinates

/-!
# Physical endpoint geometry through the literal graph regrouping

The actual regrouping diffeomorphism and its proved isometric derivative
transport the same physical frame and represented state line.  Boundary
tangents are read in the original brane presentation by an explicit
tangent equivalence.  No analytic endpoint is assumed after regrouping.
-/

public noncomputable section

open Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {E F H K M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M]
  [MetricSpace N] [ChartedSpace K N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- The retained regrouped frame is the literal conjugate by the proved
derivative of the actual regrouping diffeomorphism. -/
theorem graphDiscEndpointRegroupFrame_apply
    (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (hφ : ∀ y, mfderiv I' I φ.symm y = R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (y : N) (b : TangentSpace I' y ≃L[ℝ] F) (v : TangentSpace I (φ.symm y)) :
    graphDiscRegroupFrame R φ y b v = R.symm (b (R v)) := by
  let e := φ.symm.mfderivToContinuousLinearEquiv (by simp) y
  have he (w : TangentSpace I' y) : e w = R.symm w :=
    DFunLike.congr_fun (hφ y) w
  have hi : e.symm v = R v := by
    apply e.injective
    rw [e.apply_symm_apply, he, R.symm_apply_apply]
  change R.symm (b (e.symm v)) = _
  rw [hi]

theorem graphDiscEndpointRegroupFrame_symm_apply
    (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (hφ : ∀ y, mfderiv I' I φ.symm y = R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (y : N) (b : TangentSpace I' y ≃L[ℝ] F) (v : E) :
    (graphDiscRegroupFrame R φ y b).symm v = R.symm (b.symm (R v)) := by
  change (φ.symm.mfderivToContinuousLinearEquiv (by simp) y) (b.symm (R v)) = _
  exact DFunLike.congr_fun (hφ y) _

variable [IsManifold I' ∞ N]

private theorem graphDiscEndpointRegroupClauses
    (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (hφ : ∀ y, mfderiv I' I φ.symm y = R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (B₀ : BraneData I M) (B₁ : BraneData I' N)
    (hB : ∀ (y : N) (v : TangentSpace I (φ.symm y)),
      B₀.TangentAt (φ.symm y) v ↔ B₁.TangentAt y (R v))
    {P : ℂ → Submodule ℝ F} {J : SmoothAlmostComplexStructure I' N}
    {centre : ℂ → N} {support : Set N}
    (d : GraphDiscSection (p := p) P J centre support)
    (hd : GraphDiscEndpointGeometry B₁ d)
    (U core : Set W(graphDiscRegroupPlanes R P))
    (hU : U ⊆ (graphDiscRegroupDomain R P) ⁻¹' d.U)
    (hC : core ⊆ (graphDiscRegroupDomain R P) ⁻¹' d.core)
    (m : W(graphDiscRegroupPlanes R P) → ℂ → M)
    (frame : ∀ x z, TangentSpace I (m x z) ≃L[ℝ] E)
    (hm : m = fun x z ↦ φ.symm (d.map (graphDiscRegroupDomain R P x) z))
    (hf : HEq frame (fun x z ↦ graphDiscRegroupFrame R φ
      (d.map (graphDiscRegroupDomain R P x) z) (d.frame (graphDiscRegroupDomain R P x) z))) :
    (∀ x ∈ core, ∀ w ∈ discBoundary, ∀ v,
      frame x w v ∈ graphDiscRegroupPlanes R P w ↔ B₀.TangentAt (m x w) v) ∧
    (∀ x ∈ core, ∀ (ξ : ℂ → E) (v : W(graphDiscRegroupPlanes R P)),
      ContDiffOn ℝ ∞ ξ closedDisc →
      (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ →
      ∀ z ∈ closedDisc,
        HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ m (x + t • v) z) 0
          ((1 : ℝ →L[ℝ] ℝ).smulRight ((frame x z).symm (ξ z)))) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ x ∈ U, ∀ z ∈ closedDisc, ∀ v,
      ‖frame x z v‖ ≤ C * ‖tangentSpaceCastModel I (m x z) v‖ ∧
        ‖tangentSpaceCastModel I (m x z) v‖ ≤ C * ‖frame x z v‖) := by
  subst m
  have hframe := eq_of_heq hf
  subst frame
  let G := graphDiscRegroupDomain (p := p) R P
  refine ⟨?_, ?_, ?_⟩
  · intro x hx w hw v
    rw [graphDiscEndpointRegroupFrame_apply R φ hφ]
    change R (R.symm (d.frame (G x) w (R v))) ∈ P w ↔ _
    rw [R.apply_symm_apply]
    exact (hd.boundary_tangent (G x) (hC hx) w hw (R v)).trans (hB _ v).symm
  · intro x hx ξ v hξ hraw z hz
    have hr := compactDiscRawSlotMapLp_represented
      R.toContinuousLinearEquiv.toContinuousLinearMap v.val hξ hraw
    have hv : (G v).val = compactDiscRawSlotMapLp
        R.toContinuousLinearEquiv.toContinuousLinearMap v.val := rfl
    rw [← hv] at hr
    have hdv := hd.state_variation (G x) (hC hx) (R ∘ ξ) (G v)
      (R.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp_contDiffOn hξ) hr z hz
    have h := (φ.symm.mdifferentiable (by simp)
      (d.map (G x + (0 : ℝ) • G v) z)).hasMFDerivAt.comp 0 hdv
    have heq : (mfderiv I' I φ.symm (d.map (G x + (0 : ℝ) • G v) z)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame (G x) z).symm ((R ∘ ξ) z))) =
      (1 : ℝ →L[ℝ] ℝ).smulRight
        ((graphDiscRegroupFrame R φ (d.map (G x) z) (d.frame (G x) z)).symm (ξ z)) := by
      rw [hφ, graphDiscEndpointRegroupFrame_symm_apply R φ hφ]
      ext
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, map_smul, Function.comp_apply]
      rfl
    rw [heq] at h
    convert h using 1
    funext t
    simp only [Function.comp_def, G, map_add, map_smul]
  · obtain ⟨C, hCpos, hbound⟩ := hd.frame_bounds
    refine ⟨C, hCpos, ?_⟩
    intro x hx z hz v
    have h := hbound (G x) (hU hx) z hz (R v)
    change ‖d.frame (G x) z (R v)‖ ≤ C * ‖R v‖ ∧
      ‖R v‖ ≤ C * ‖d.frame (G x) z (R v)‖ at h
    rw [R.norm_map] at h
    rw [graphDiscEndpointRegroupFrame_apply R φ hφ, R.symm.norm_map]
    exact h

variable [IsManifold I ∞ M]

/-- All three physical clauses survive a literal graph regrouping on
the supplied retained output section and its original brane. -/
theorem graphDiscEndpointRegroupGeometry
    (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (hφ : ∀ y, mfderiv I' I φ.symm y = R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (B₀ : BraneData I M) (B₁ : BraneData I' N)
    (hB : ∀ (y : N) (v : TangentSpace I (φ.symm y)),
      B₀.TangentAt (φ.symm y) v ↔ B₁.TangentAt y (R v))
    {P : ℂ → Submodule ℝ F} {J : SmoothAlmostComplexStructure I' N}
    {centre : ℂ → N} {support : Set N}
    (d : GraphDiscSection (p := p) P J centre support)
    (hd : GraphDiscEndpointGeometry B₁ d)
    {J₀ : SmoothAlmostComplexStructure I M} {centre₀ : ℂ → M} {support₀ : Set M}
    (D : GraphDiscSection (p := p) (graphDiscRegroupPlanes R P) J₀ centre₀ support₀)
    (hm : D.map = fun x z ↦ φ.symm (d.map (graphDiscRegroupDomain R P x) z))
    (hf : HEq D.frame (fun x z ↦ graphDiscRegroupFrame R φ
      (d.map (graphDiscRegroupDomain R P x) z) (d.frame (graphDiscRegroupDomain R P x) z)))
    (hU : D.U ⊆ (graphDiscRegroupDomain R P) ⁻¹' d.U)
    (hC : D.core ⊆ (graphDiscRegroupDomain R P) ⁻¹' d.core) :
    GraphDiscEndpointGeometry B₀ D := by
  obtain ⟨ht, hv, hb⟩ := graphDiscEndpointRegroupClauses R φ hφ B₀ B₁ hB d hd
    D.U D.core hU hC D.map D.frame hm hf
  exact ⟨ht, hv, hb⟩

end JainFirst.NativeInterface.V2
