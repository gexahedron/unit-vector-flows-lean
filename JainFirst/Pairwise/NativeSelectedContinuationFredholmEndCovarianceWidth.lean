module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmClosedWidth
import all JainFirst.Pairwise.NativeSelectedContinuationFredholmClosedWidth

/-! Transfer the exact signed end inverse back to the full physical time
profile, whose zeroth term need not vanish. Always act on the literal raw
strip values and both derivatives and keep both exact edge conditions. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripFibreJetField stripFibreJetField_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Width" => Icc (0 : ℝ) 1
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance continuationEndCovarianceWidth_one_le_four : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem fderiv_timeFibre_at (T : ℝ → V →L[ℝ] V) (z : Point) (hT : DifferentiableAt ℝ T z.2) :
    fderiv ℝ (fun z : Point ↦ T z.2) z =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv T z.2) := by
  have hd : HasFDerivAt (fun z : Point ↦ z.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have hh := (hT.hasFDerivAt.comp z hd).fderiv
  simp only [Function.comp_def] at hh
  rw [hh]
  apply ContinuousLinearMap.ext
  intro w
  change fderiv ℝ T z.2 w.2 = w.2 • deriv T z.2
  calc
    _ = fderiv ℝ T z.2 (w.2 • (1 : ℝ)) := by simp
    _ = _ := by rw [map_smul]; rfl

/-- Applying the physical Hamiltonian-route fibre gauge preserves the
signed shift at the *same* δ, since that scalar commutes with the gauge.
The gauge time derivative cancels the real physical zeroth coefficient. -/
theorem signedPhysicalEnd_isInvertible_of_covariantFrame_on_closedWidth [FiniteDimensional ℝ V]
    (e : ℝ → V ≃L[ℝ] V)
    (hT : ContDiffOn ℝ ∞ (fun t ↦ (e t).toContinuousLinearMap) Width)
    (hU : ContDiffOn ℝ ∞ (fun t ↦ (e t).symm.toContinuousLinearMap) Width)
    (P Q : Planes)
    (hP : ∀ s, MapsTo (e 0) (P false s) (Q false s) ∧ MapsTo (e 1) (P true s) (Q true s))
    (hQ : ∀ s, MapsTo (e 0).symm (Q false s) (P false s) ∧ MapsTo (e 1).symm (Q true s) (P true s))
    (J A Z : ℝ → V →L[ℝ] V)
    (hJ : ∀ t ∈ Width, ∀ v, e t (A t v) = J t (e t v))
    (hZ : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ v, J t ((deriv (fun u ↦ (e u).toContinuousLinearMap) t) v) + Z t (e t v) = 0)
    (N M : Lp (Jet →L[ℝ] V) ∞ ν)
    (hN : ∀ᵐ z ∂ν, ∀ q : Jet, N z q = q.2.1 + A z.2 q.2.2)
    (hM : ∀ᵐ z ∂ν, ∀ q : Jet, M z q = q.2.1 + J z.2 q.2.2 + Z z.2 q.1)
    (a : ℝ) (hInv : (stripJetOperator 0 P 4 (stripDirectionalSymbol N a)).IsInvertible) :
    (stripJetOperator 0 Q 4 (stripDirectionalSymbol M a)).IsInvertible := by
  let T (t : ℝ) := (e t).toContinuousLinearMap
  let U (t : ℝ) := (e t).symm.toContinuousLinearMap
  let F := timeFibreMap_width T hT P Q hP
  let G := timeFibreMap_width U hU Q P hQ
  have hGF : ∀ᵐ z ∂ν, ∀ v, G.toFun z (F.toFun z v) = v :=
    Eventually.of_forall fun z v ↦ (e z.2).symm_apply_apply v
  have hFG : ∀ᵐ z ∂ν, ∀ v, F.toFun z (G.toFun z v) = v :=
    Eventually.of_forall fun z v ↦ (e z.2).apply_symm_apply v
  have hRule : ∀ᵐ z ∂ν, ∀ q : Jet, stripDirectionalSymbol M a z (stripFibreJetField F.toFun z q) =
      F.toFun z (stripDirectionalSymbol N a z q) := by
    filter_upwards [stripDirectionalSymbol_ae M a, stripDirectionalSymbol_ae N a, hM, hN, Floer.openStrip_ae]
      with z hDzM hDzN hMz hNz hz
    intro q
    have ht : z.2 ∈ Width := Ioo_subset_Icc_self hz
    have hF : F.toFun = fun z : Point ↦ T z.2 := rfl
    have hs0 : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((1 : ℝ), (0 : ℝ)) = 0 := rfl
    have ht1 : (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), (1 : ℝ)) = 1 := rfl
    have hC (v : V) : T z.2 (A z.2 v) = J z.2 (T z.2 v) := hJ z.2 ht v
    have hD (v : V) : J z.2 ((deriv T z.2) v) + Z z.2 (T z.2 v) = 0 := hZ z.2 hz v
    have hTd : DifferentiableAt ℝ T z.2 :=
      (hT.differentiableOn (by simp) _ ht).differentiableAt (Icc_mem_nhds hz.1 hz.2)
    rw [hDzM, stripFibreJetField_apply, hMz, hDzN, hNz, hF,
      fderiv_timeFibre_at T z hTd]
    simp only [ContinuousLinearMap.smulRight_apply, hs0, ht1, zero_smul, one_smul,
      zero_apply, add_zero, map_sub, map_add, map_smul, hC]
    calc
      _ = T z.2 q.2.1 + J z.2 (T z.2 q.2.2) - a • T z.2 q.1 +
          (J z.2 ((deriv T z.2) q.1) + Z z.2 (T z.2 q.1)) := by abel
      _ = _ := by rw [hD, add_zero]
  have hComp := stripJetOperator_intertwines_fibreMap 0 P Q 4 F
    (stripDirectionalSymbol N a) (stripDirectionalSymbol M a) hRule
  let X := F.sourceEquiv G hGF hFG 0 le_rfl 4
  let Y := F.targetEquiv G hGF hFG 4
  obtain ⟨I, hI⟩ := hInv
  refine ⟨(X.symm.trans I).trans Y, ?_⟩
  ext1 q
  obtain ⟨v, rfl⟩ := X.surjective q
  have hq := DFunLike.congr_fun hComp v
  have hv := DFunLike.congr_fun hI v
  change Y (I (X.symm (X v))) = stripJetOperator 0 Q 4 (stripDirectionalSymbol M a) (X v)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact (congrArg Y hv).trans hq.symm

/-- info: 'JainFirst.Pairwise.NativeSelectedContinuationFredholm.signedPhysicalEnd_isInvertible_of_covariantFrame_on_closedWidth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms signedPhysicalEnd_isInvertible_of_covariantFrame_on_closedWidth

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
