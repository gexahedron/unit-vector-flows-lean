module

public import JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame
import all JainFirst.Native.StripAnalysis.StripCanonicalCompatibleFrame

/-!
# Compatible normalization from the actual trine frame to the round frame

Reading the round structure in any symplectic frame produces a compatible
family on the fixed Euclidean fibre. The compatible Cayley path from `i`
and the canonical metric transport produce a continuous symplectic gauge
homotopy. The construction is pointwise in the compatible structure, so
common values on a full end face give common gauges there at all times.
-/

@[expose] public noncomputable section

open Complex Function Set TauCeti
open scoped RealInnerProductSpace unitInterval

namespace JainFirst.Pairwise.TrineAmbient

open Native.StripAnalysis JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Jstd" n:max => AlmostComplexStructure.ofComplexModule (H n)
local instance trineMaslovGaugeRealInner (n : ℕ) : InnerProductSpace ℝ (H n) :=
  InnerProductSpace.rclikeToReal ℂ (H n)

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
  (form : SymplecticForm (H n)) (hform : ∀ v w, (inner ℂ v w).im = form v w)
  (J : C(X, AlmostComplexStructure (H n))) (hJ : ∀ q, form.Compatible (J q))

local notation "K" => compactCompatiblePrincipalPath (trineMaslovStandard_compatible form hform) J hJ

/-- The actual compatible complex coordinate change along the full homotopy. -/
def trineMaslovCompatibleGauge (z : I × X) : H n ≃L[ℝ] H n :=
  stripCanonicalCompatibleCoordinates form (K z.1 z.2)
    (compactCompatiblePrincipalPath_compatible (trineMaslovStandard_compatible form hform) J hJ z.1 z.2)

theorem continuous_trineMaslovCompatibleGauge :
    Continuous fun z ↦ (trineMaslovCompatibleGauge form hform J hJ z : H n →L[ℝ] H n) :=
  continuous_stripCanonicalCompatibleCoordinates form (fun z : I × X ↦ K z.1 z.2)
    (continuous_compactCompatiblePrincipalPath (trineMaslovStandard_compatible form hform) J hJ)
    (fun z ↦ compactCompatiblePrincipalPath_compatible (trineMaslovStandard_compatible form hform) J hJ z.1 z.2)

/-- Every intermediate change preserves the same actual symplectic form. -/
theorem trineMaslovCompatibleGauge_area (z : I × X) (v w : H n) :
    form (trineMaslovCompatibleGauge form hform J hJ z v)
      (trineMaslovCompatibleGauge form hform J hJ z w) = form v w := by
  exact (hform _ _).symm.trans (stripCanonicalCompatibleCoordinates_area form hform _ _ v w)

/-- The homotopy starts at the literal identity. -/
theorem trineMaslovCompatibleGauge_zero (x : X) :
    trineMaslovCompatibleGauge form hform J hJ (0, x) = ContinuousLinearEquiv.refl ℝ (H n) := by
  unfold trineMaslovCompatibleGauge
  simp only [compactCompatiblePrincipalPath_zero]
  let h := trineMaslovStandard_compatible form hform
  change h.unitaryFrameEquiv.symm = _
  apply DFunLike.ext
  intro v
  change h.unitaryFrameEquiv.symm v = v
  apply h.unitaryFrameEquiv.injective
  rw [ContinuousLinearEquiv.apply_symm_apply, h.unitaryFrameEquiv_apply,
    SymplecticForm.unitaryFrame_self (euclidean_compatible_metric form hform)]
  rfl

/-- At time one the gauge reads the literal final structure in standard `i`. -/
theorem trineMaslovCompatibleGauge_one_intertwines (x : X) (v : H n) :
    trineMaslovCompatibleGauge form hform J hJ (1, x) (J x v) =
      Complex.I • trineMaslovCompatibleGauge form hform J hJ (1, x) v := by
  unfold trineMaslovCompatibleGauge
  simp only [compactCompatiblePrincipalPath_one]
  exact stripCanonicalCompatibleCoordinates_intertwines form hform _ _ v

/-- Common pulled-back structures produce the same actual gauge, pointwise
for any homotopy parameter, including on an entire common chord face. -/
theorem trineMaslovCompatibleGauge_eq_of_structure_eq {Y : Type*} [TopologicalSpace Y]
    (J' : C(Y, AlmostComplexStructure (H n))) (hJ' : ∀ q, form.Compatible (J' q))
    (z : I) (x : X) (y : Y) (hxy : J x = J' y) :
    trineMaslovCompatibleGauge form hform J hJ (z, x) =
      trineMaslovCompatibleGauge form hform J' hJ' (z, y) := by
  have hK : K z x = compactCompatiblePrincipalPath (trineMaslovStandard_compatible form hform) J' hJ' z y := by
    apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
    simp only [compactCompatiblePrincipalPath_formula, hxy]
  have he (K₀ K₁ : AlmostComplexStructure (H n)) (h₀ : form.Compatible K₀) (h₁ : form.Compatible K₁)
      (h : K₀ = K₁) : stripCanonicalCompatibleCoordinates form K₀ h₀ =
        stripCanonicalCompatibleCoordinates form K₁ h₁ := by
    subst K₁
    rfl
  exact he _ _ _ _ hK

end JainFirst.Pairwise.TrineAmbient
