module

public import JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle.Param

/-!
# Middle comparison (package C2), part 3: uniform bounds by compactness

For a chart `ψ` whose source contains a point `c` and a jet bound `Λ` there are a radius `η₀ > 0`
and one constant `B` such that

* the chart read on raw positions is smooth with derivative `≤ B` on the closed ball of radius
  `η₀` around the raw coordinates of `c`;
* at every frame-class point (`frameClass Λ`, `Nonlinear/Lipschitz/Center.lean`) whose raw positions
  lie in that ball, the chart family is smooth at the zero displacement, its vertical derivative
  `K` and the derivative of the vertical derivative are bounded by `B`, and `K` is invertible with
  `‖K⁻¹‖ ≤ B`.

The class is compact (`isCompact_frameClass`, closed condition on the positions), every quantity is
continuous on an open set containing it, and the lower bound of `K` comes from
`norm_le_mul_fiberDerivative_chartFamily`. This is the uniform-in-`R` input of the middle
comparison (pattern `Nonlinear/Lipschitz/CompactClass.lean`).
-/

@[expose] public noncomputable section

open Function Manifold Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.StageGluing.Nonlinear.Lipschitz

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype E] (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Raw" => (Dart E → Fin 3 → ℝ)
local notation "Features" => RoundGraphSpatialFeature E
local notation "Dir" => ((Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → Fin 3 → ℝ))
local notation "Chart" => PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
  (Dart E → EuclideanSpace ℝ (Fin 2)) ∞

/-- Raw coordinates of a sphere-product point. -/
def rawPoint (c : Dart E → UnitSphere) : Raw := fun d ↦ ofLp (c d : Vec3)

theorem rawPoint_eq (c : Dart E → UnitSphere) : rawPoint c = fun d ↦ ofLp (c d : Vec3) := rfl

theorem rawPoint_mem_rawChartDomain (ψ : Chart) {c : Dart E → UnitSphere} (hc : c ∈ ψ.source) :
    rawPoint c ∈ rawChartDomain ψ := by
  change rawAmbient (rawPoint c) ∈ _ ∧ sphereProductNormalize (Dart E) (rawAmbient (rawPoint c)) ∈ _
  rw [rawPoint_eq, rawAmbient_raw, sphereProductNormalize_inclusion]
  exact ⟨sphereProductInclusion_mem_ambientOpen (Dart E) c, hc⟩

theorem rawChart_rawPoint (ψ : Chart) (c : Dart E → UnitSphere) :
    rawChart ψ (rawPoint c) = ψ c := by
  rw [rawChart, rawPoint_eq, rawAmbient_raw, sphereProductNormalize_inclusion]

/-- **Uniform constants of the middle comparison.** -/
theorem exists_middleBounds (ψ : Chart) {c : Dart E → UnitSphere} (hc : c ∈ ψ.source) (Λ : ℝ) :
    ∃ η₀ > (0 : ℝ), ∃ B ≥ (0 : ℝ),
      (∀ p : Raw, ‖p - rawPoint c‖ ≤ η₀ →
        p ∈ rawChartDomain ψ ∧ ‖fderiv ℝ (rawChart ψ) p‖ ≤ B) ∧
      ∀ q ∈ frameClass (E := E) Λ, ‖q.1.1.2.1 - rawPoint c‖ ≤ η₀ →
        ((q.1.1, q.2), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ ∧
        ‖fiberDerivative (chartFamily G φ ψ) ((q.1.1, q.2), 0)‖ ≤ B ∧
        ‖fderiv ℝ (fiberDerivative (chartFamily G φ ψ)) ((q.1.1, q.2), 0)‖ ≤ B ∧
        (fiberDerivative (chartFamily G φ ψ) ((q.1.1, q.2), 0)).IsInvertible ∧
        ‖(fiberDerivative (chartFamily G φ ψ) ((q.1.1, q.2), 0)).inverse‖ ≤ B := by
  have hRawOpen := isOpen_rawChartDomain (E := E) ψ
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hRawOpen _ (rawPoint_mem_rawChartDomain ψ hc)
  let η₀ := r / 2
  have hη₀ : 0 < η₀ := half_pos hr
  have hClosed : closedBall (rawPoint c) η₀ ⊆ rawChartDomain ψ :=
    (closedBall_subset_ball (half_lt_self hr)).trans hball
  -- the raw chart
  obtain ⟨Bg, hBg⟩ := (isCompact_closedBall (rawPoint c) η₀).exists_bound_of_continuousOn
    (((contDiffOn_rawChart ψ).continuousOn_fderiv_of_isOpen hRawOpen (by simp)).mono hClosed)
  -- the compact class
  let C : Set (Features × Dir) := (fun q : RoundGraphSpatialJetFeatures E × Dir ↦ (q.1.1, q.2)) ''
    (frameClass (E := E) Λ ∩ {q | ‖q.1.1.2.1 - rawPoint c‖ ≤ η₀})
  have hpos : Continuous (fun q : RoundGraphSpatialJetFeatures E × Dir ↦ q.1.1.2.1) :=
    continuous_fst.comp (continuous_snd.comp (continuous_fst.comp continuous_fst))
  have hCcpt : IsCompact C := by
    refine ((isCompact_frameClass Λ).inter_right ?_).image (by fun_prop)
    exact isClosed_le ((hpos.sub continuous_const).norm) continuous_const
  have hO := isOpen_chartFamilyDomain G φ ψ
  have hCdom : ∀ x ∈ C, (x, (0 : Fibre)) ∈ chartFamilyDomain G φ ψ := by
    rintro x ⟨q, ⟨-, hq⟩, rfl⟩
    change ((q.1.1, q.2), (0 : Fibre)) ∈ chartFamilyDomain G φ ψ
    rw [chartFamilyDomain_zero_iff]
    exact hClosed (mem_closedBall_iff_norm.2 hq)
  have hmaps : MapsTo (fun x : Features × Dir ↦ (x, (0 : Fibre))) C (chartFamilyDomain G φ ψ) :=
    fun x hx ↦ hCdom x hx
  have hlift : ContinuousOn (fun x : Features × Dir ↦ (x, (0 : Fibre))) C :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hV := contDiffOn_fiberDerivative_chartFamily G φ ψ
  obtain ⟨B₁, hB₁⟩ := hCcpt.exists_bound_of_continuousOn (hV.continuousOn.comp hlift hmaps)
  obtain ⟨B₂, hB₂⟩ := hCcpt.exists_bound_of_continuousOn
    ((hV.continuousOn_fderiv_of_isOpen hO (by simp)).comp hlift hmaps)
  have hTarget : MapsTo (fun x : Features × Dir ↦ chartFamily G φ ψ (x, 0)) C ψ.target := by
    intro x hx
    have h1 : sphereProductNormalize (Dart E) (paramAmbient G φ 0 (x, 0)) ∈ ψ.source :=
      (hCdom x hx).2
    have h2 : ψ (sphereProductNormalize (Dart E) (paramAmbient G φ 0 (x, 0))) ∈ ψ.target :=
      ψ.map_source h1
    exact h2
  have hIncl := (contDiffOn_chartInclusion (E := E) ψ).continuousOn_fderiv_of_isOpen
    ψ.open_target (by simp)
  obtain ⟨B₃, hB₃⟩ := hCcpt.exists_bound_of_continuousOn
    (hIncl.comp ((contDiffOn_chartFamily G φ ψ).continuousOn.comp hlift hmaps) hTarget)
  let B := max (max Bg B₁) (max B₂ B₃)
  have hB0 : 0 ≤ B :=
    (norm_nonneg _).trans ((hBg (rawPoint c) (mem_closedBall_self hη₀.le)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  refine ⟨η₀, hη₀, B, hB0, fun p hp ↦ ?_, fun q hq hqc ↦ ?_⟩
  · have hpb : p ∈ closedBall (rawPoint c) η₀ := mem_closedBall_iff_norm.2 hp
    exact ⟨hClosed hpb, (hBg p hpb).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  · have hx : (q.1.1, q.2) ∈ C := ⟨q, ⟨hq, hqc⟩, rfl⟩
    have hdom := hCdom _ hx
    obtain ⟨-, hp, hM, hL⟩ := hq
    have hlow := norm_le_mul_fiberDerivative_chartFamily G φ ψ q.1.1 q.2 hp hM hL hdom
    have hlow' : ∀ w : Fibre, ‖w‖ ≤ B *
        ‖fiberDerivative (chartFamily G φ ψ) ((q.1.1, q.2), 0) w‖ := by
      intro w
      refine (hlow w).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact (hB₃ _ hx).trans ((le_max_right _ _).trans (le_max_right _ _))
    obtain ⟨hinv, hnorm⟩ := isInvertible_of_norm_le_mul _ hB0 hlow'
    exact ⟨hdom, (hB₁ _ hx).trans ((le_max_right _ _).trans (le_max_left _ _)),
      (hB₂ _ hx).trans ((le_max_left _ _).trans (le_max_right _ _)), hinv, hnorm⟩

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Middle
