module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReferenceTube
public import JainFirst.NativeInterface.PolygonFeatureFirstJet
public import JainFirst.NativeInterface.PolygonEndSquareIntegrable
public import JainFirst.Analysis.CompactFiberDirectionalDifference
import Mathlib.MeasureTheory.Function.L2Space

/-! The difference between the actual sphere-product tube map and its
reference has square-integrable longitudinal derivative on each real end. -/

public noncomputable section

open Filter Function Manifold Matrix MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.PolygonEndLocalization

set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 4
set_option maxHeartbeats 2700000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype E] {n : ℕ} {d : Domain n}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option Floer.V2.Label)
  {u : ℂ → Dart E → UnitSphere} (A : GraphPolygonReferenceField d u)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Target" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Raw" => (D → Vec3)
local notation "Feature" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Jet" => (Fibre × Fibre × Fibre)
local notation "Point" => (ℝ × ℝ)

theorem memLp_two_graphPolygon_end_longitudinalDifference
    {form : SmoothTwoForm Iₛ Target} (Q : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hδ : 0 < δ) (hC : CylindricalOnEnds Q S δ)
    (background : d.surface →ᵇ (Feature × (Feature × Feature)))
    (hBackground : ∀ w : d.surface, background w = polygonFeatureFirstJet d S A.features w.val)
    {F : Fin (n+1) → ℂ → Submodule ℝ Fibre} (b : PolygonW1p S d F 4)
    {ξ : ℂ → Fibre} (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hRaw : (b.val : ℂ → Jet) =ᵐ[S.measure] weightedJet S d ξ)
    {r : ℝ} (hr : 0 ≤ r) (hBound : ∀ z ∈ d.surface, ‖ξ z‖ ≤ r) (i : Fin (n+1)) :
    let a := (Q.endChart i).toFun
    let f (z : Point) : Raw := sphereProductInclusion D (A.tube G φ labels (a z,ξ (a z))) -
      sphereProductInclusion D (u (a z))
    MemLp (fun z : Point ↦ fderiv ℝ f z (1,0)) 2 ((volume : Measure Point).restrict (endInterior i)) := by
  let a := (Q.endChart i).toFun
  let S₁ := endInterior i
  let χ := A.features ∘ a
  let e := ξ ∘ a
  let Y := graphPolygonTransportAmbient G φ labels (u 0)
  let f (z : Point) : Raw := Y (χ z,e z) - Y (χ z,0)
  let μ := (volume : Measure Point).restrict S₁
  have hOpen : IsOpen S₁ := isOpen_interior
  have hAs : MapsTo a S₁ d.surface := fun _ hz ↦ (Q.endChart i).mapsTo_surface (interior_subset hz)
  have hA₁ : ContDiffOn ℝ ∞ a S₁ := (Q.endChart i).smooth.mono interior_subset
  have hχ : ContDiffOn ℝ ∞ χ S₁ := A.contDiffOn_features.comp hA₁ hAs
  have he : ContDiffOn ℝ ∞ e S₁ := hξ.comp hA₁ hAs
  have hχs (z : Point) (hz : z ∈ S₁) : ‖fderiv ℝ χ z (1,0)‖ ≤ ‖background‖ := by
    let w : d.surface := ⟨a z,hAs hz⟩
    have h := (hBackground w).trans (polygonFeatureFirstJet_end Q hC i
      (A.contDiffOn_features.differentiableOn (by simp)) hz)
    rw [← show (background w).2.1 = fderiv ℝ χ z (1,0) from
      congrArg (fun q : Feature × (Feature × Feature) ↦ q.2.1) h]
    exact (norm_fst_le (background w).2).trans ((norm_snd_le (background w)).trans (background.norm_coe_le_norm w))
  let params := graphPolygonRotationParameters (ι := Fin (n + 1)) (E := E)
  let K : Set Feature := range params
  have hK : IsCompact K := isCompact_range params.continuous
  have hχK : MapsTo χ S₁ K := fun _ _ ↦ A.features_range_subset (mem_range_self _)
  have hY := contDiff_graphPolygonTransportAmbient G φ labels (u 0)
  obtain ⟨C,hC₀,hDiff⟩ := JainFirst.Analysis.exists_fiberDifference_comp_direction_bound Y univ isOpen_univ
    (ρ := r+1) (by linarith) hY.contDiffOn K hK (subset_univ K) hr (by linarith) (norm_nonneg background)
    S₁ hOpen χ e (1,0) (hχ.of_le (by simp)) (he.of_le (by simp)) hχK (fun z hz ↦ hBound _ (hAs hz)) hχs
  have hf : ContDiffOn ℝ ∞ f S₁ :=
    (hY.comp_contDiffOn (hχ.prodMk he)).sub (hY.comp_contDiffOn (hχ.prodMk contDiffOn_const))
  have hMeas : AEStronglyMeasurable (fun z : Point ↦ fderiv ℝ f z (1,0)) μ :=
    ((hf.continuousOn_fderiv_of_isOpen hOpen (by simp)).clm_apply continuousOn_const).aestronglyMeasurable
      hOpen.measurableSet
  have hL2 := memLp_two_polygonEnd_of_weightedJet Q hS hδ hC b hξ hRaw i
  have hf2 : MemLp (fun z : Point ↦ fderiv ℝ f z (1,0)) 2 μ := by
    apply (hL2.norm.const_mul (C * 2)).of_le hMeas
    filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
    refine (hDiff z hz).trans ?_
    let t := (e z,fderiv ℝ e z (1,0),fderiv ℝ e z (0,1))
    have h1 : ‖e z‖ ≤ ‖t‖ := norm_fst_le t
    have h2 : ‖fderiv ℝ e z (1,0)‖ ≤ ‖t‖ := (norm_fst_le t.2).trans (norm_snd_le t)
    change C * (‖e z‖ + ‖fderiv ℝ e z (1,0)‖) ≤ ‖(C * 2) * ‖t‖‖
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity),mul_assoc,two_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC₀.le
  refine MemLp.ae_eq ?_ hf2
  let f₀ (z : Point) : Raw := sphereProductInclusion D (A.tube G φ labels (a z,e z)) -
    sphereProductInclusion D (u (a z))
  have hEq : EqOn f f₀ S₁ := by
    intro z hz
    change Y (χ z,e z) - Y (χ z,0) = _
    have h1 : Y (χ z,e z) = sphereProductInclusion D (A.tube G φ labels (a z,e z)) :=
      congrFun (A.transportAmbient_eq_tube G φ labels (a z)) (e z)
    have h0 : Y (χ z,0) = sphereProductInclusion D (A.tube G φ labels (a z,0)) :=
      congrFun (A.transportAmbient_eq_tube G φ labels (a z)) 0
    rw [h1,h0,A.tube_zero G φ labels (hAs hz)]
  filter_upwards [ae_restrict_mem hOpen.measurableSet] with z hz
  exact DFunLike.congr_fun (hEq.eventuallyEq_of_mem (hOpen.mem_nhds hz)).fderiv_eq (1,0)

end JainFirst.Floer.V4
