module

public import JainFirst.NativeInterface.PolygonCylindricalResidual
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! The pulled-back complex partner of the first cylindrical vector has
explicit coordinates in the two original jet directions. On each matching
end these coordinates are the second cylindrical direction exactly. -/

@[expose] public noncomputable section

open Function Set
open scoped ContDiff

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {d e : Domain n}

/-- The two declared native derivative directions as an actual real frame. -/
def SobolevData.sourceFrame (S : SobolevData) (z : ℂ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (S.first z) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (S.second z)

@[simp]
theorem SobolevData.sourceFrame_apply (S : SobolevData) (z : ℂ) (v : ℝ × ℝ) :
    S.sourceFrame z v = v.1 • S.first z + v.2 • S.second z := rfl

theorem SobolevData.sourceFrame_isInvertible {S : SobolevData} (hS : S.Valid d)
    {z : ℂ} (hz : z ∈ d.surface) : (S.sourceFrame z).IsInvertible := by
  have h := (hS.2.2.2.2.2 z hz).2.2.2
  let A := LinearEquiv.ofBijective (S.sourceFrame z).toLinearMap h
  exact ⟨A.toContinuousLinearEquiv, rfl⟩

theorem SobolevData.contDiffOn_sourceFrame {S : SobolevData} (hS : S.Valid d) :
    ContDiffOn ℝ ∞ S.sourceFrame d.surface :=
  ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.fst ℝ ℝ ℝ)).contDiff.comp_contDiffOn
    hS.1).add
    ((ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) ℂ (ContinuousLinearMap.snd ℝ ℝ ℝ)).contDiff.comp_contDiffOn
      hS.2.1)

/-- The real basis coordinates of the transported complex partner of the first axis. -/
def polygonPartnerCoordinates (S : SobolevData) (d e : Domain n) (τ σ : ℂ → ℂ) (z : ℂ) :
    ℝ × ℝ :=
  (S.sourceFrame z).inverse
    (fderivWithin ℝ σ e.surface (τ z) (Complex.I * polygonSourceDirection S d τ z))

theorem sourceFrame_polygonPartnerCoordinates {S : SobolevData} (hS : S.Valid d)
    (τ σ : ℂ → ℂ) {z : ℂ} (hz : z ∈ d.surface) :
    S.sourceFrame z (polygonPartnerCoordinates S d e τ σ z) =
      fderivWithin ℝ σ e.surface (τ z) (Complex.I * polygonSourceDirection S d τ z) :=
  (S.sourceFrame_isInvertible hS hz).self_apply_inverse _

/-- In a conformal source collar the pulled-back partner is exactly the original
transverse jet slot. This equality takes place in the actual basis. -/
theorem polygonPartnerCoordinates_eq_second {S : SobolevData} (hS : S.Valid d)
    {τ σ : ℂ → ℂ} (hτ : ContDiffOn ℝ ∞ τ d.surface) (hσ : ContDiffOn ℝ ∞ σ e.surface)
    (hMaps : MapsTo τ d.surface e.surface) (hInv : LeftInvOn σ τ d.surface)
    {z : ℂ} (hz : z ∈ d.surface)
    (hSecond : fderivWithin ℝ τ d.surface z (S.second z) =
      Complex.I * polygonSourceDirection S d τ z) :
    polygonPartnerCoordinates S d e τ σ z = (0, 1) := by
  have hComp := DFunLike.congr_fun (fderivWithin_polygonTransport_leftInverse hτ hσ hMaps hInv hz)
    (S.second z)
  change fderivWithin ℝ σ e.surface (τ z) (fderivWithin ℝ τ d.surface z (S.second z)) =
    S.second z at hComp
  rw [polygonPartnerCoordinates, ← hSecond, hComp,
    show S.second z = S.sourceFrame z (0, 1) from by simp]
  exact (S.sourceFrame_isInvertible hS hz).inverse_apply_self _

/-- Applying a real-linear derivative to the actual partner uses exactly the two
weighted raw derivative slots, before the common weight is introduced. -/
theorem linear_apply_polygonPartnerCoordinates
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {S : SobolevData} (hS : S.Valid d)
    (τ σ : ℂ → ℂ) {z : ℂ} (hz : z ∈ d.surface) (A : ℂ →L[ℝ] V) :
    A (fderivWithin ℝ σ e.surface (τ z) (Complex.I * polygonSourceDirection S d τ z)) =
      (polygonPartnerCoordinates S d e τ σ z).1 • A (S.first z) +
      (polygonPartnerCoordinates S d e τ σ z).2 • A (S.second z) := by
  rw [← sourceFrame_polygonPartnerCoordinates hS τ σ hz, SobolevData.sourceFrame_apply, map_add,
    map_smul, map_smul]

end JainFirst.NativeInterface
