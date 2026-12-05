module

public import JainFirst.Floer.GraphRegroupingPhysicalProduct
public import JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
import all JainFirst.Floer.GraphDiscPhysicalOrbitRegroupSection
import all JainFirst.Floer.GraphDiscRegroupSection
import all JainFirst.Floer.GraphDiscRegroupTube
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.NativeInterface.V2.Data
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph

/-! Physical geometry follows the literal raw-jet regrouping and the
actual inverse diffeomorphism. The old section, frame, operators and
slice remain exactly those of graphDiscRegroupPhysicalSlicedSection. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E F H K M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F K}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MetricSpace N] [ChartedSpace K N] [IsManifold I' ∞ N]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := p) P

/-- Genuine original brane parametrization through inverse regrouping. -/
def graphRegroupingPullbackBrane (φ : M ≃ₘ⟮I, I'⟯ N) (b : BraneData I' N) : BraneData I M where
  modelSpace := b.modelSpace
  chartSpace := b.chartSpace
  model := b.model
  carrier := b.carrier
  embedding := φ.symm ∘ b.embedding

omit [IsManifold I' ∞ N] in
/-- The actual inverse regrouping preserves a genuine smooth embedding.
The boundaryless and finite-dimensional hypotheses are precisely those
of target-diffeomorphism composition for differing ambient models. -/
theorem graphRegroupingPullbackBrane_isSmoothEmbedding [FiniteDimensional ℝ E]
    [I.Boundaryless] (φ : M ≃ₘ⟮I, I'⟯ N) (b : BraneData I' N)
    [IsManifold b.model ∞ b.carrier] [b.model.Boundaryless]
    (hb : IsSmoothEmbedding b.model I' ∞ b.embedding) :
    IsSmoothEmbedding (graphRegroupingPullbackBrane φ b).model I ∞
      (graphRegroupingPullbackBrane φ b).embedding := by
  change IsSmoothEmbedding b.model I ∞ (φ.symm ∘ b.embedding)
  exact φ.symm.isSmoothEmbedding_comp (by simp) hb

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
@[simp] theorem graphRegroupingPullbackBrane_support (φ : M ≃ₘ⟮I, I'⟯ N) (b : BraneData I' N) :
    (graphRegroupingPullbackBrane φ b).support = φ ⁻¹' b.support := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y,(φ.apply_symm_apply _).symm⟩
  · rintro ⟨y,hy⟩
    exact ⟨y,φ.symm_apply_eq.mpr hy⟩

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- Tangent naturality for the actual pullback embedding. -/
theorem graphRegroupingPullbackBrane_tangentAt
    (φ : M ≃ₘ⟮I, I'⟯ N) (b : BraneData I' N)
    (hb : ContMDiff b.model I' ∞ b.embedding)
    (y : N) (v : TangentSpace I' y) :
    (graphRegroupingPullbackBrane φ b).TangentAt (φ.symm y)
      (mfderiv I' I φ.symm y v) ↔ b.TangentAt y v := by
  rw [graphRegrouping_tangentAt_iff,graphRegrouping_tangentAt_iff]
  have hd (a : b.carrier) : mfderiv b.model I (φ.symm ∘ b.embedding) a =
      (mfderiv I' I φ.symm (b.embedding a)).comp (mfderiv b.model I' b.embedding a) :=
    mfderiv_comp a (φ.symm.mdifferentiable (by simp) (b.embedding a))
      (hb.mdifferentiable (by simp) a)
  constructor
  · rintro ⟨a,ha,w,hw⟩
    change φ.symm (b.embedding a) = φ.symm y at ha
    have hay : b.embedding a = y := φ.symm.injective ha
    subst y
    refine ⟨a,rfl,w,?_⟩
    apply (φ.symm.isInvertible_mfderiv (x := b.embedding a) (by simp)).injective
    change mfderiv b.model I (φ.symm ∘ b.embedding) a w = _ at hw
    rw [hd] at hw
    exact hw
  · rintro ⟨a,ha,w,hw⟩
    subst y
    refine ⟨a,rfl,w,?_⟩
    change mfderiv b.model I (φ.symm ∘ b.embedding) a w = _
    rw [hd]
    change mfderiv I' I φ.symm (b.embedding a) (mfderiv b.model I' b.embedding a w) = _
    rw [hw]

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
/-- The actual inverse differential is the fixed inverse linear regrouping. -/
theorem graphRegroupingFrame_eq (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
    (hR : ∀ y : N, mfderiv I' I φ.symm y = R.symm.toContinuousLinearEquiv.toContinuousLinearMap)
    (y : N) (b : TangentSpace I' y ≃L[ℝ] F)
    (v : TangentSpace I (φ.symm y)) :
    graphDiscRegroupFrame R φ y b v = R.symm (b (R v)) := by
  let e := φ.symm.mfderivToContinuousLinearEquiv (by simp) y
  have he (w : TangentSpace I' y) : e w = R.symm w := by
    change φ.symm.mfderivToContinuousLinearEquiv (by simp) y w =
      R.symm.toContinuousLinearEquiv.toContinuousLinearMap w
    rw [← hR y]
    exact DFunLike.congr_fun (φ.symm.mfderivToContinuousLinearEquiv_coe (x := y) (by simp)) w
  have hi : e.symm v = R v := by
    apply R.symm.injective
    rw [← he,e.apply_symm_apply,R.symm_apply_apply]
  change R.symm (b (e.symm v)) = R.symm (b (R v))
  rw [hi]

omit [IsManifold I ∞ M] [IsManifold I' ∞ N] in
private theorem regroup_inverseFrame_derivative (R : E ≃ₗᵢ[ℝ] F)
    (φ : M ≃ₘ⟮I, I'⟯ N) (y : N) (fr : TangentSpace I' y ≃L[ℝ] F) (ξ : E) :
    ((1 : ℝ →L[ℝ] ℝ).smulRight ((graphDiscRegroupFrame R φ y fr).symm ξ : E)) =
      (mfderiv I' I φ.symm y).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (fr.symm (R ξ) : F)) := by
  apply ContinuousLinearMap.ext
  intro t
  change t • (φ.symm.mfderivToContinuousLinearEquiv (by simp) y (fr.symm (R ξ))) =
    mfderiv I' I φ.symm y (t • fr.symm (R ξ))
  rw [map_smul]
  exact congrArg (fun q : E ↦ t • q)
    (DFunLike.congr_fun (φ.symm.mfderivToContinuousLinearEquiv_coe
      (x := y) (by simp)) (fr.symm (R ξ)))

section Physical

variable (R : E ≃ₗᵢ[ℝ] F) (φ : M ≃ₘ⟮I, I'⟯ N)
  (P : ℂ → Submodule ℝ F)
  (A : SmoothAlmostComplexStructure I M) (B : SmoothAlmostComplexStructure I' N)
  (hφ : ∀ (y : N) (v : TangentSpace I' y),
    mfderiv I' I φ.symm y (B y v) = A (φ.symm y) (mfderiv I' I φ.symm y v))
  (centre : ℂ → N) (support : Set N) (k : ℤ)
  (d : GraphDiscPhysicalSlicedSection (p := p) P B centre support k)
  (b : BraneData I' N)
  (hgeom : GraphRegroupingPhysicalClauses b
    d.toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection)

local notation "G" => graphDiscRegroupDomain (p := p) R P
local notation "D" => graphDiscRegroupPhysicalSlicedSection R φ P A B hφ centre support k d

/-- The same represented raw jet is carried through all original slots. -/
theorem graphRegroupingRegroup_represented (v : W(graphDiscRegroupPlanes R P))
    {ξ : ℂ → E} (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ) :
    ((G v).val : ℂ → F × F × F) =ᵐ[μ] jet (R ∘ ξ) := by
  have h := compactDiscRawSlotMapLp_represented R.toContinuousLinearEquiv.toContinuousLinearMap
    v.val hξ hraw
  exact h

include A hφ hgeom

/-- The literal regrouped frame recognizes the genuine pullback brane tangent. -/
theorem graphRegroupingRegroup_boundary_tangent
    (hb : ContMDiff b.model I' ∞ b.embedding)
    (x : W(graphDiscRegroupPlanes R P)) (hx : x ∈ (D).core)
    (w : ℂ) (hw : w ∈ discBoundary) (v : TangentSpace I ((D).map x w)) :
    (D).frame x w v ∈ graphDiscRegroupPlanes R P w ↔
      (graphRegroupingPullbackBrane φ b).TangentAt ((D).map x w) v := by
  let y := d.map (G x) w
  let e := φ.symm.mfderivToContinuousLinearEquiv (by simp) y
  have ht := hgeom.boundary_tangent (G x) hx w hw (e.symm v)
  have hbrane := graphRegroupingPullbackBrane_tangentAt φ b hb y (e.symm v)
  have he : mfderiv I' I φ.symm y (e.symm v) = v := by
    rw [← φ.symm.mfderivToContinuousLinearEquiv_coe (by simp)]
    exact e.apply_symm_apply v
  rw [he] at hbrane
  change R (R.symm (d.frame (G x) w (e.symm v))) ∈ P w ↔ _
  rw [R.apply_symm_apply]
  exact ht.trans hbrane.symm

/-- The physical state derivative is transported by the actual inverse
regrouping differential, on the same original full raw-jet source. -/
theorem graphRegroupingRegroup_state_variation
    (x : W(graphDiscRegroupPlanes R P)) (hx : x ∈ (D).core)
    (ξ : ℂ → E) (v : W(graphDiscRegroupPlanes R P))
    (hξ : ContDiffOn ℝ ∞ ξ closedDisc)
    (hraw : (v.val : ℂ → E × E × E) =ᵐ[μ] jet ξ)
    (z : ℂ) (hz : z ∈ closedDisc) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ (D).map (x + t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (((D).frame x z).symm (ξ z) : E)) := by
  let L : ℝ →L[ℝ] E :=
    (mfderiv I' I φ.symm (d.map (G x) z)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame (G x) z).symm (R (ξ z)) : F))
  have he : ((1 : ℝ →L[ℝ] ℝ).smulRight (((D).frame x z).symm (ξ z) : E)) = L := by
    change ((1 : ℝ →L[ℝ] ℝ).smulRight
      ((graphDiscRegroupFrame R φ (d.map (G x) z) (d.frame (G x) z)).symm (ξ z) : E)) = L
    exact regroup_inverseFrame_derivative R φ (d.map (G x) z) (d.frame (G x) z) (ξ z)
  rw [he]
  change HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ φ.symm (d.map (G (x + t • v)) z)) 0 L
  have hrep := graphRegroupingRegroup_represented R P v hξ hraw
  have h := hgeom.state_variation (G x) hx (R ∘ ξ) (G v)
    (R.toContinuousLinearEquiv.contDiff.comp_contDiffOn hξ) hrep z hz
  have h0 : d.map (G x + (0 : ℝ) • G v) z = d.map (G x) z := by
    rw [zero_smul,add_zero]
  have hφ0 : HasMFDerivAt I' I φ.symm (d.map (G x + (0 : ℝ) • G v) z)
      (mfderiv I' I φ.symm (d.map (G x) z)) := by
    rw [h0]
    exact (φ.symm.mdifferentiable (by simp) (d.map (G x) z)).hasMFDerivAt
  have H := hφ0.comp 0 h
  have hfun : (fun t : ℝ ↦ φ.symm (d.map (G (x + t • v)) z)) =ᶠ[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ φ.symm (d.map (G x + t • G v) z)) := by
    apply Filter.Eventually.of_forall
    intro t
    exact congrArg (fun y ↦ φ.symm (d.map y z))
      (((G).map_add x (t • v)).trans (congrArg (fun y ↦ G x + y) ((G).map_smul t v)))
  exact H.congr_of_eventuallyEq hfun

/-- Literal graph regroupings are tangent isometries, so the SAME
positive frame constant works before and after the regrouping. -/
theorem graphRegroupingRegroup_frame_bounds
    (hR : ∀ y : N, mfderiv I' I φ.symm y = R.symm.toContinuousLinearEquiv.toContinuousLinearMap) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ (D).U, ∀ z ∈ closedDisc, ∀ v,
      ‖(D).frame x z v‖ ≤ C * ‖tangentSpaceCastModel I ((D).map x z) v‖ ∧
      ‖tangentSpaceCastModel I ((D).map x z) v‖ ≤ C * ‖(D).frame x z v‖ := by
  obtain ⟨C,hC,hbound⟩ := hgeom.frame_bounds
  refine ⟨C,hC,fun x hx z hz v ↦ ?_⟩
  let v₀ : E := v
  have h := hbound (G x) hx z hz (R v₀)
  change (‖(d.frame (G x) z) (R v₀)‖ ≤ C * ‖R v₀‖ ∧
    ‖R v₀‖ ≤ C * ‖(d.frame (G x) z) (R v₀)‖) at h
  change ‖(graphDiscRegroupFrame R φ (d.map (G x) z) (d.frame (G x) z) v₀ : E)‖ ≤ C * ‖v₀‖ ∧
    ‖v₀‖ ≤ C * ‖(graphDiscRegroupFrame R φ (d.map (G x) z) (d.frame (G x) z) v₀ : E)‖
  rw [graphRegroupingFrame_eq R φ hR]
  simpa only [R.symm.norm_map,R.norm_map] using h

/-- The exact old section supplies every physical clause of the exact
new section, with the original diffeomorphic brane presentation. -/
theorem graphRegroupingRegroup_physicalClauses
    (hb : ContMDiff b.model I' ∞ b.embedding)
    (hR : ∀ y : N, mfderiv I' I φ.symm y = R.symm.toContinuousLinearEquiv.toContinuousLinearMap) :
    GraphRegroupingPhysicalClauses (graphRegroupingPullbackBrane φ b)
      (D).toGraphDiscSlicedRegularSection.toGraphDiscRegularSection.toGraphDiscSection := by
  refine ⟨?_,?_,?_⟩
  · exact graphRegroupingRegroup_boundary_tangent R φ P A B hφ centre support k d b hgeom hb
  · exact graphRegroupingRegroup_state_variation R φ P A B hφ centre support k d b hgeom
  · exact graphRegroupingRegroup_frame_bounds R φ P A B hφ centre support k d b hgeom hR

end Physical

end JainFirst.NativeInterface.V2
