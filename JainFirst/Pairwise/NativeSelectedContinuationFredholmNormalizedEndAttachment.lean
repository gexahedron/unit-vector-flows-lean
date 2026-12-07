module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedPhysicalInverse
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactNormalizedPlanes

/-! Data of one exact normalized physical chord, used by either the
compact Hamiltonian flow or the selected zero-Hamiltonian moving side.
The certificate carries both endpoint planes and the retained spectral
gap; it does not presume invertibility of a weighted state derivative. -/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2 Native.StripAnalysis
open StripGluing (TransverseChordPlanes)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => ℝ × ℝ
local notation "Endo" => E →L[ℝ] E
local notation "Jet" => E × E × E
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

structure NormalizedEndAttachment (δ : ℝ) (P₀ P₁ : Submodule ℝ E)
    (Jp Zp : ℝ → Endo) where
  form : SymplecticForm E
  J : ℝ → AlmostComplexStructure E
  Q₀ : Submodule ℝ E
  Q₁ : Submodule ℝ E
  Q₀_lag : form.IsLagrangian Q₀
  Q₁_lag : form.IsLagrangian Q₁
  J_compatible : ∀ t ∈ Width, form.Compatible (J t)
  J_continuous : Continuous (fun t ↦ (J t).toLinearMap.toContinuousLinearMap)
  gap : ℝ
  retained_lt_gap : δ < gap
  transverse : ∀ a : ℝ, |a| < gap → TransverseChordPlanes (shiftGenerator J a) Q₀ Q₁
  gauge : ℝ → E ≃L[ℝ] E
  gauge_smooth : ContDiffOn ℝ ∞ (fun t ↦ (gauge t).toContinuousLinearMap) Width
  inverse_smooth : ContDiffOn ℝ ∞ (fun t ↦ (gauge t).symm.toContinuousLinearMap) Width
  gauge_lower : MapsTo (gauge 0) Q₀ P₀
  gauge_upper : MapsTo (gauge 1) Q₁ P₁
  inverse_lower : MapsTo (gauge 0).symm P₀ Q₀
  inverse_upper : MapsTo (gauge 1).symm P₁ Q₁
  principal_intertwines : ∀ t ∈ Width, ∀ v, gauge t (J t v) = Jp t (gauge t v)
  potential_cancels : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v,
    Jp t ((deriv (fun u ↦ (gauge u).toContinuousLinearMap) t) v) + Zp t (gauge t v) = 0

namespace NormalizedEndAttachment

variable {δ : ℝ} {P₀ P₁ : Submodule ℝ E}

/-- The selected original weight is used unchanged, on either signed
side. The proof uses the actual full potential on one's weighted chart. -/
theorem signedInvertible {Jp Zp : ℝ → Endo} (F : NormalizedEndAttachment δ P₀ P₁ Jp Zp) (hδ : 0 ≤ δ)
    (positive : Bool) (hJp : ContDiffOn ℝ ∞ Jp Width) (M : Lp (Jet →L[ℝ] E) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + Jp z.2 q.2.2 + Zp z.2 q.1) :
    (stripJetOperator 0 (fun b (_ : ℝ) ↦ if b = true then P₁ else P₀) 4
      (stripDirectionalSymbol M (if positive then δ else -δ))).IsInvertible := by
  let a := if positive then δ else -δ
  have ha : |a| < F.gap := by
    have h : |a| = δ := by cases positive <;> simp [a, abs_of_nonneg hδ]
    rw [h]
    exact F.retained_lt_gap
  have hJs := contDiffOn_normalizedACS_of_actualGauge F.J Jp F.gauge hJp
    F.gauge_smooth F.inverse_smooth F.principal_intertwines
  exact signedPhysicalEnd_isInvertible_of_exactNormalizedChord F.form F.J F.J_compatible F.J_continuous hJs
    F.Q₀_lag F.Q₁_lag (F.transverse a ha) F.gauge F.gauge_smooth F.inverse_smooth
    F.gauge_lower F.gauge_upper F.inverse_lower F.inverse_upper Jp Zp F.principal_intertwines
    F.potential_cancels M hM

end NormalizedEndAttachment
end JainFirst.Pairwise.NativeSelectedContinuationFredholm
