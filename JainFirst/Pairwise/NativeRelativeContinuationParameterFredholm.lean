module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCore
public import TauCeti.Analysis.Fredholm.Stabilization
public import TauCeti.Analysis.Fredholm.Parametric

/-!
# The geometric parameter derivative of the literal relative section

These results apply the Fredholm stabilization theorem to the derivative proved
for the original nonlinear section. The finite-dimensional variable is the
geometric homotopy parameter; an infinite-dimensional perturbation parameter
must be held fixed before this theorem is used. No state Fredholm hypothesis,
physical chart construction, regularity or cylindrical index identification is
silently discharged.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)

variable (D : Λ → ContinuationData form) (param₀ : Λ)
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip (D param₀) lower upper input output)
  (hMap : S.map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (V : Set Λ) (hV : V ∈ 𝓝 param₀)
  (hGnative : ∀ a ∈ V, ∀ z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    G (a, background z, x) = S.continuationPrincipalInFrame (D a) z x)
  (hFnative : ∀ a ∈ V, ∀ z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) = S.continuationZerothResidualInFrame (D a) z x)

variable (R : ℝ)
  (hfreeze : ∀ a ∈ V, ∀ z ∈ openStrip, R ≤ |z.1| → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) = F (param₀, background z, x))

variable [FiniteDimensional ℝ Λ]

include u hMap hBg hGnative hFnative hV hfreeze in
/-- The state and finite geometric parameter derivative is Fredholm in the
original completed spaces and at the original reference parameter. -/
theorem nativeRelativeContinuation_geometricDerivative_isFredholm
    (hL : (S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
      (fun x ↦ F (param₀, x))
      (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)).IsFredholm) :
    (fderiv ℝ (S.spatialRelativeSection background U hU param₀ G F hG hF R)
      (0, param₀)).IsFredholm := by
  obtain ⟨_, B, hB, _⟩ :=
    S.nativeRelativeContinuation_section_jointAtCenter D param₀ u hMap background U hU
      G F hG hF hBg V hV hGnative hFnative R hfreeze
  rw [hB.fderiv]
  exact hL.coprod_of_finiteDimensional B

include u hMap hBg hGnative hFnative hV hfreeze in
/-- The same literal derivative has index equal to the original state index
plus the dimension of the geometric parameter. The formula does not require
the new column to be independent or nonzero. -/
theorem nativeRelativeContinuation_geometricDerivative_index
    (hL : (S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
      (fun x ↦ F (param₀, x))
      (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)).IsFredholm) :
    (fderiv ℝ (S.spatialRelativeSection background U hU param₀ G F hG hF R)
      (0, param₀)).index =
      (S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
        (fun x ↦ F (param₀, x))
        (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)).index +
      (Module.finrank ℝ Λ : ℤ) := by
  obtain ⟨_, B, hB, _⟩ :=
    S.nativeRelativeContinuation_section_jointAtCenter D param₀ u hMap background U hU
      G F hG hF hBg V hV hGnative hFnative R hfreeze
  rw [hB.fderiv]
  have := hL.finite_ker
  have := hL.finite_coker
  exact (S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
    (fun x ↦ F (param₀, x))
    (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)).index_coprod B

end JainFirst.NativeInterface.V2.SpatialStripTube
