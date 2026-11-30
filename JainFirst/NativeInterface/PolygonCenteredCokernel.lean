module

public import JainFirst.NativeInterface.PolygonInteriorTestAction

/-! The continuous weighted cokernel for the actual centred polygon section.
Its distributional tests come from the original completed map directions. -/

public noncomputable section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {n : ℕ} (S : SobolevData) (d : Domain n)
  {V Z P : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P]
  (p : ℝ≥0∞) [Fact (1 ≤ p)] {q : ℝ≥0∞} [Fact (1 ≤ q)] [q.HolderConjugate p]
  (F : Fin (n + 1) → ℂ → Submodule ℝ V)
  (background : BoundedContinuousFunction ↥d.surface Z)
  (read : (↥(PolygonW1p S d F p)) →L[ℝ] (BoundedContinuousFunction ↥d.surface Z))
  (window : Lp ℝ p (polygonSurfaceMeasure S d))

local notation "W" => (Subtype (fun w : Lp (V × V × V) p S.measure ↦ w ∈ PolygonW1p S d F p))
local notation "X" => (W × P)
local notation "αₛ" => (Subtype (fun w : ℂ ↦ w ∈ d.surface))
local notation "Jet" => (V × V × V)

/-- Cokernel functionals of the true centred derivative are continuous in the
physical interior and determined by their values on any nonempty open window. -/
theorem exists_polygonSpatialSection_center_cokernel
    (hS : S.Valid d) {τ σ : ℂ → ℂ} (hτ : EqOn τ id d.surface) (hσ : EqOn σ id d.surface)
    {A : P × Z → Jet →L[ℝ] V} {C : P × Z → ℝ →L[ℝ] V}
    {U : Set (P × Z)} (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hC : ContDiffOn ℝ ∞ C U) (a : P)
    (hcenter : (0, a) ∈ polygonSpatialRegion S d p F background read U)
    (hWindow : ∀ (v : W) (w : αₛ), fderiv ℝ C (a, background w) (0, read v w) = 0)
    (J B : ℂ → V →L[ℝ] V) (hJ : ContDiffOn ℝ ∞ J Floer.openDisc)
    (hB : ContDiffOn ℝ ∞ B Floer.openDisc) (hJ2 : ∀ w ∈ Floer.openDisc, J w * J w = -1)
    (hCoefficients : ∀ (w : ℂ) (hw : w ∈ Floer.openDisc),
      A (a, background ⟨w, DiscBoundaryExpansion.openDisc_subset_surface d hw⟩) =
        polygonTubePrincipal (polygonPartnerCoordinates S d d τ σ w) (J w) +
          (B w).comp (ContinuousLinearMap.fst ℝ V (V × V)))
    (hp : 1 < p) (hpt : p ≠ ⊤) (hq : 1 < q) (hqt : q ≠ ⊤)
    (ℓ : PolygonLp (V := V) S p →L[ℝ] ℝ)
    (hℓ : ∀ v : X, ℓ (fderiv ℝ (polygonSpatialSection S d p F background read window A C U
      hA.continuousOn hC.continuousOn) (0,a) v) = 0) :
    ∃ η : ℂ → V →L[ℝ] ℝ, ContinuousOn η Floer.openDisc ∧ MemLp η q S.measure ∧
      (∀ y : PolygonLp (V := V) S p, ℓ y = ∫ w, η w (y w) ∂S.measure) ∧
      ∀ W₀ : Set ℂ, IsOpen W₀ → W₀.Nonempty → W₀ ⊆ Floer.openDisc → EqOn η 0 W₀ → ℓ = 0 := by
  let D := fderiv ℝ (polygonSpatialSection S d p F background read window A C U
    hA.continuousOn hC.continuousOn) (0,a)
  let L := polygonInteriorPrincipalFactor S J
  let R := polygonInteriorZeroth S J B
  have hL := contDiffOn_polygonInteriorPrincipalFactor hS hJ
  have hR := contDiffOn_polygonInteriorZeroth hS hJ hB hJ2
  have hLi (w : ℂ) (hw : w ∈ Floer.openDisc) : (L w).IsInvertible :=
    polygonInteriorPrincipalFactor_isInvertible hS (DiscBoundaryExpansion.openDisc_subset_surface d hw)
      (hJ2 w hw)
  exact exists_polygonContinuousCokernel hS D (L := L) (T := R) (hJ.of_le (by simp))
    (hR.of_le (by simp)) hJ2 (hL.of_le (by simp)) hLi hp hpt hq hqt
    (exists_polygonSpatialSection_center_test S d p F background read window hS hτ hσ hU hA hC a
      hcenter hWindow J B hJ2 hCoefficients) ℓ hℓ

end JainFirst.NativeInterface
