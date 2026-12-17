module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmEndCovarianceWidth
public import JainFirst.Native.StripAnalysis.CRCoefficientCore

/-! The two signed inverses on the literal physical time symbol use the
same originally chosen scalar weight. The compact or chosen moving end
phase cancels its actual connection; no end potential is dropped before
that exact conjugacy. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open Floer NativeInterface.V2 Native.StripAnalysis StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

theorem signedPhysicalEnd_isInvertible_of_exactNormalizedChord
    (σ : SymplecticForm V) (J : ℝ → AlmostComplexStructure V)
    (hJ : ∀ t ∈ Width, σ.Compatible (J t))
    (hJC : Continuous (fun t ↦ (J t).toLinearMap.toContinuousLinearMap))
    (hJ' : ContDiffOn ℝ ∞ (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width)
    {Q₀ Q₁ P₀ P₁ : Submodule ℝ V} (h₀ : σ.IsLagrangian Q₀) (h₁ : σ.IsLagrangian Q₁)
    {a : ℝ} (hTrans : TransverseChordPlanes (shiftGenerator J a) Q₀ Q₁)
    (G : ℝ → V ≃L[ℝ] V)
    (hG : ContDiffOn ℝ ∞ (fun t ↦ (G t).toContinuousLinearMap) Width)
    (hG' : ContDiffOn ℝ ∞ (fun t ↦ (G t).symm.toContinuousLinearMap) Width)
    (hP₀ : MapsTo (G 0) Q₀ P₀) (hP₁ : MapsTo (G 1) Q₁ P₁)
    (hQ₀ : MapsTo (G 0).symm P₀ Q₀) (hQ₁ : MapsTo (G 1).symm P₁ Q₁)
    (Jp Zp : ℝ → V →L[ℝ] V)
    (hJp : ∀ t ∈ Width, ∀ v, G t (J t v) = Jp t (G t v))
    (hZp : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v,
      Jp t ((deriv (fun u ↦ (G u).toContinuousLinearMap) t) v) + Zp t (G t v) = 0)
    (M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + Jp z.2 q.2.2 + Zp z.2 q.1) :
    (stripJetOperator 0 (fun b (_ : ℝ) ↦ if b = true then P₁ else P₀) 4 (stripDirectionalSymbol M a)).IsInvertible := by
  let J₀ (z : Point) := (J z.2).toLinearMap.toContinuousLinearMap
  have hc : ContinuousOn J₀ openStrip := (hJC.comp continuous_snd).continuousOn
  have hJC' : ContinuousOn (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Width := hJC.continuousOn
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hJC'
  obtain ⟨N,hN⟩ := exists_stripCRJetCoefficient_lp J₀ (0 : Point → V →L[ℝ] V)
    hc continuousOn_const (C := 0) (fun z hz ↦ hB z.2 (Ioo_subset_Icc_self hz)) (fun _ _ ↦ by simp)
  have he : ∀ᵐ z ∂ν, ∀ q : Jet, N z q = q.2.1 + J z.2 q.2.2 := by
    filter_upwards [hN] with z h q
    simpa only [Pi.zero_apply,zero_apply,add_zero,J₀,LinearMap.coe_toContinuousLinearMap'] using h q
  have hInv := signedEnd_isInvertible_of_shiftTransverse_on_closedWidth σ J hJ hJC hJ' h₀ h₁ hTrans N he
  exact signedPhysicalEnd_isInvertible_of_covariantFrame_on_closedWidth G hG hG'
    (fun b (_ : ℝ) ↦ if b = true then Q₁ else Q₀) (fun b (_ : ℝ) ↦ if b = true then P₁ else P₀) (fun _ ↦ ⟨hP₀,hP₁⟩) (fun _ ↦ ⟨hQ₀,hQ₁⟩)
    Jp (fun t ↦ (J t).toLinearMap.toContinuousLinearMap) Zp hJp hZp N M he hM a hInv

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
