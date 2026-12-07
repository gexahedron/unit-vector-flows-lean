module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryFixedInverse
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseColumns

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! One set of actual trace-preserving cutoff maps works in both
directions of the growing-neck comparison and for the two physical
phase columns. The maps preserve the literal same original source. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.PhaseObservations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
set_option maxHeartbeats 3100000
set_option synthInstance.maxHeartbeats 120000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)
local notation "Y" => StripLp (E := E) 4
local notation "patch" => spatialSpliceFramePatch

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "J" => (DirectSplice.movingFrame ψ S T eL eR)
local notation "toWhole" => (fun R i ↦ spatialSpliceToWholeFrame eL eR (J R) i)
local notation "fromWhole" => (fun R i ↦ spatialSpliceFromWholeFrame eL eR (J R) i)
local notation "Model" => (![P,(fun side _ ↦ B side),Q] : Fin 3 → PlaneField)
local notation "shift" => (fun R : ℝ ↦ (![R,0,-R] : Fin 3 → ℝ))

omit [FiniteDimensional ℝ E] in
omit [CompleteSpace E] in
private theorem cylindricalSpliceModelPlanes_eq_shifted (R : ℝ) (i : Fin 3) :
    spatialSpliceModelPlanes P Q B R i = shiftedStripPlanes (Model i) (shift R i) := by
  fin_cases i
  · rfl
  · rfl
  · rfl

/-- Exact cutoff identities and estimates at one length on the one
actual glued and three actual local operators. -/
@[expose] def CylindricalPhysicalPatchesAt
    (coeff : Symbol) (localCoeff : Fin 3 → Symbol) (R K M₂ ε : ℝ) : Prop :=
  let P' := DirectSplice.tracePlanes ψ S T eL eR B R
  let D := stripSmoothWeightSpliceSymbol coeff δ
  ∃ (b : ∀ i, StripFibreMap (shiftedStripPlanes (Model i) (shift R i)) P')
    (c : ∀ i, StripFibreMap P' (shiftedStripPlanes (Model i) (shift R i))),
    (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i z.1 • toWhole R i z) ∧
    (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight R i z.1 • fromWhole R i z) ∧
    (∀ᵐ z ∂ν, ∀ v : E, ∑ i, (b i).toFun z ((c i).toFun z v) = v) ∧
    (∀ i, ‖(b i).sourceMap 0 4‖ ≤ K ∧ ‖(c i).targetMap 4‖ ≤ M₂) ∧
    (∀ i, ∀ᵐ z ∂ν, ‖(D z).comp (stripFibreJetField (b i).toFun z) -
      ((b i).toFun z).comp (localCoeff i (z+(shift R i,0)))‖ ≤ ε) ∧
    (∀ i, ∀ᵐ z ∂ν, ‖(localCoeff i (z+(shift R i,0))).comp (stripFibreJetField (c i).toFun z) -
      ((c i).toFun z).comp (D z)‖ ≤ ε)

omit [CompleteSpace E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The same genuine source and target cutoffs simultaneously have
arbitrarily small forward and backward defects, with fixed map norms.
This is the common family for the original right-inverse construction,
kernel injection, and the two physical translation columns. -/
theorem exists_eventually_cylindricalSplice_physicalPatches
    (coeff : ℝ → Symbol) (localCoeff : Fin 3 → Symbol)
    (hA : ∀ R, ∀ᵐ z ∂ν, ∀ v : E, coeff R z (0,v,0) = v)
    (hLocal : ∀ i, ∀ᵐ z ∂ν, ∀ v : E, localCoeff i z (0,v,0) = v)
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hTrace : ∀ᶠ R : ℝ in atTop, ∀ side s, |s| ≤ R/2 →
      DirectSplice.tracePlanes ψ S T eL eR B R side s = (B side).comap (J R (s,(if side then (1 : ℝ) else 0))).toLinearMap)
    (hSmooth : ∀ᶠ R : ℝ in atTop, ContDiffOn ℝ ∞ (J R) (patch R 1 ∩ closedStrip) ∧
      ∀ z ∈ patch R 1 ∩ closedStrip, (J R z).IsInvertible)
    (hNorm : ∀ᶠ R : ℝ in atTop, ∀ i, ∀ z ∈ patch R i ∩ openStrip,
      ‖toWhole R i z‖ ≤ M₀ ∧ ‖fderiv ℝ (toWhole R i) z‖ ≤ M₁ ∧
      ‖fromWhole R i z‖ ≤ M₂ ∧ ‖fderiv ℝ (fromWhole R i) z‖ ≤ M₃)
    (hCompare : ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop, ∀ i, ∀ᵐ z ∂ν, z ∈ patch R i →
      ‖(stripSmoothWeightSpliceSymbol (coeff R) δ z).comp (stripFibreJetField (toWhole R i) z) -
        (toWhole R i z).comp (localCoeff i (z+(shift R i,0)))‖ ≤ ε) :
    let K := M₀+M₁+(64*cutoffDerivativeBound)*M₀
    ∀ ε > (0 : ℝ), ∀ᶠ R : ℝ in atTop,
      CylindricalPhysicalPatchesAt ψ S T eL eR B (coeff R) localCoeff R K M₂ ε := by
  intro K ε hε
  let A := M₂*(M₂+M₃)
  have hAn : 0 ≤ A := by dsimp [A]; positivity
  have hAe : 0 ≤ A*ε := mul_nonneg hAn hε.le
  let η := ε/(2*(1+A))
  have hη : 0 < η := by dsimp [η]; positivity
  have hη' : η ≤ ε/2 := by
    change ε/(2*(1+A)) ≤ ε/2
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hAn,hε,hAe])
  have hηA : A*η ≤ ε/2 := by
    dsimp only [η]
    rw [← mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [hε])
  let C := (64*cutoffDerivativeBound)*(M₀+M₂)
  have hCutNonneg := cutoffDerivativeBound_nonneg
  let R₀ := max (16 : ℝ) (2*C/ε)
  filter_upwards [eventually_ge_atTop R₀,hTrace,hSmooth,hNorm,hCompare η hη]
    with R hR hPlane hFrame hN hComp
  have h16 : 16 ≤ R := (le_max_left _ _).trans hR
  have hPos : 0 < R := by linarith
  have hCut : C/R ≤ ε/2 := by
    have hh := (div_le_iff₀ hε).1 ((le_max_right (16 : ℝ) (2*C/ε)).trans hR)
    exact (div_le_iff₀ hPos).2 (by nlinarith only [hh])
  have hL : (64*cutoffDerivativeBound/R)*M₀ ≤ ε/2 := by
    rw [div_mul_eq_mul_div]
    refine le_trans (div_le_div_of_nonneg_right ?_ hPos.le) hCut
    dsimp only [C]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hM₂) (by positivity)
  have hR' : (32*cutoffDerivativeBound/R)*M₂ ≤ ε/2 := by
    rw [div_mul_eq_mul_div]
    refine le_trans (div_le_div_of_nonneg_right ?_ hPos.le) hCut
    dsimp only [C]
    exact mul_le_mul (by linarith) (le_add_of_nonneg_left hM₀) hM₂ (by positivity)
  have hMaps := exists_cylindricalSplice_threeFibreMaps ψ S T eL eR B h16 hPlane hFrame.1 hFrame.2
    hM₀ hM₁ hM₂ hM₃ (fun i z hz ↦ (hN i z hz).1) (fun i z hz ↦ (hN i z hz).2.1)
    (fun i z hz ↦ (hN i z hz).2.2.1) (fun i z hz ↦ (hN i z hz).2.2.2) 4
  have hModel : spatialSpliceModelPlanes P Q B R =
      fun i ↦ shiftedStripPlanes (Model i) (shift R i) :=
    funext (cylindricalSpliceModelPlanes_eq_shifted B R)
  rw [hModel] at hMaps
  obtain ⟨b,c,hb,hc,hPart,hBnd⟩ := hMaps
  have hId (i : Fin 3) : (![η,η,η] : Fin 3 → ℝ) i = η := by fin_cases i <;> rfl
  have hFor := cylindricalSplice_threePatchCutoffDefects hPos _ _ (shift R) eL eR (J R)
    (coeff R) localCoeff δ b hb hFrame.1 hFrame.2 hM₀ hη.le hη.le hη.le
    (fun i z hz ↦ (hN i z hz).1) (hA R) (fun i ↦ by rw [hId i]; exact hComp i)
  have hRev := cylindricalSplice_threePatchReverseDefects hPos _ _ (shift R) eL eR (J R)
    (coeff R) localCoeff δ c hc hFrame.1 hFrame.2 hM₂ hM₃ hη.le
    (fun i z hz ↦ ⟨(hN i z hz).2.2.1,(hN i z hz).2.2.2⟩) hLocal hComp
  refine ⟨b,c,hb,hc,hPart,hBnd,fun i ↦ (hFor i).mono ?_,fun i ↦ (hRev i).mono ?_⟩
  · intro z hz
    rw [hId i] at hz
    exact hz.trans (by linarith only [hη',hL])
  · intro z hz
    have h := show M₂*(η*(M₂+M₃)) ≤ ε/2 by
      convert hηA using 1
      dsimp only [A]
      ring
    exact hz.trans (by linarith only [h,hR'])

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem exists_cylindricalPhaseTest_radius (K : InteriorPhaseTest E) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ z ∈ tsupport K.cutoff, |z.1| ≤ R := by
  obtain ⟨M, hM⟩ := K.compact.bddAbove_image
    (continuous_abs.comp continuous_fst).continuousOn
  exact ⟨max M 0, le_max_right _ _, fun z hz ↦
    (hM ⟨z,hz,rfl⟩).trans (le_max_left _ _)⟩

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Resolve all three uses of the same original physical cutoff
packet: raw onto with a uniform right inverse, no additional kernel
direction, and two near-unit physical phase columns. The three inverse
models are literally the two signed exterior symbols and the genuine
stationary symbol, on the same trace planes used by the local operators. -/
theorem exists_eventually_cylindricalSplice_phaseInverse_of_physicalPatches
    (coeff : ℝ → Symbol) (left middle right : Symbol)
    (I₀ : ∀ i, Y →L[ℝ] StripW1p 0 (Model i) 4)
    (hI₀ : ∀ i, (stripJetOperator 0 (Model i) 4 (![left,middle,right] i)).comp (I₀ i) =
      ContinuousLinearMap.id ℝ Y)
    (hFinite : ∀ i, FiniteDimensional ℝ (stripJetOperator 0 (Model i) 4 (![left,middle,right] i)).ker)
    (hRank : (∑ i, Module.finrank ℝ (stripJetOperator 0 (Model i) 4 (![left,middle,right] i)).ker) ≤ 2)
    (hA : ∀ R, ∀ᵐ z ∂ν, ∀ v : E, coeff R z (0,v,0) = v)
    (K C : ℝ) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hPatches : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop,
      CylindricalPhysicalPatchesAt ψ S T eL eR B (coeff R) ![left,middle,right] R K C ε)
    (l : StripW1p 0 P 4) (r : StripW1p 0 Q 4)
    (ξL ξR : Point → E) (hξL : ContDiffOn ℝ ∞ ξL openStrip) (hξR : ContDiffOn ℝ ∞ ξR openStrip)
    (hL : (fun z ↦ (l.val z).1) =ᵐ[ν] fun z ↦ Real.exp (-δ*z.1) • ξL z)
    (hR : (fun z ↦ (r.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ*z.1) • ξR z)
    (hl : stripJetOperator 0 P 4 left l = 0) (hr : stripJetOperator 0 Q 4 right r = 0)
    (KL KR : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    (hKL : (∫ w, KL.cutoff w * KL.covector (ξL w) ∂ν) = 1)
    (hKR : (∫ w, KR.cutoff w * KR.covector (ξR w) ∂ν) = 1) :
    ∃ B' > (0 : ℝ), ∀ᶠ ℓ in atTop,
      let P' := DirectSplice.tracePlanes ψ S T eL eR B ℓ
      let W := StripW1p δ P' 4
      let D := stripJetOperator δ P' 4 (coeff ℓ)
      let Λ := cylindricalPhysicalPhase (planes := P') KL KR hδ ℓ eL eR
      ∃ I : Y →L[ℝ] W, D.comp I = ContinuousLinearMap.id ℝ Y ∧
        I.range = Λ.ker ∧ InjOn D (Λ.ker : Set W) ∧ (D.prod Λ).IsInvertible ∧
        Module.finrank ℝ D.ker = 2 ∧ ‖I‖ ≤ B' := by
  let P' := DirectSplice.tracePlanes ψ S T eL eR B
  let A : Fin 3 → Symbol := ![left,middle,right]
  obtain ⟨B',hB',hRawInverse⟩ :=
    exists_uniform_fixedWeight_nativeSplice_rightInverse 4 δ Model P' shift coeff A I₀ hI₀ hA K C hK hC
      (fun ε hε ↦ (hPatches ε hε).mono fun _ h ↦ by
        obtain ⟨b,c,_,_,hp,hB,hF,_⟩ := h
        exact ⟨b,c,hp,hB,hF⟩)
  obtain ⟨R₀,_,hS₀⟩ := exists_cylindricalPhaseTest_radius KL
  obtain ⟨R₁,_,hS₁⟩ := exists_cylindricalPhaseTest_radius KR
  let R := max R₀ R₁
  let v := ‖l‖ + ‖r‖
  let n := K * (∑ i, ‖I₀ i‖)
  let m := (∫ w, |KL.cutoff w * KL.covector (ξL w)| ∂ν) +
      (∫ w, |KR.cutoff w * KR.covector (ξR w)| ∂ν)
  let V := (Real.exp (|δ|)*(1+|δ|))*K*v
  have hn : 0 ≤ n := mul_nonneg hK (Finset.sum_nonneg fun i _ ↦ norm_nonneg (I₀ i))
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hm : 0 ≤ m := add_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (integral_nonneg fun _ ↦ abs_nonneg _)
  have hV : 0 ≤ V := by dsimp [V]; positivity
  apply exists_eventually_cylindricalPhysicalSliceInverse P' KL KR hδ eL eR
    (fun ℓ ↦ stripJetOperator δ (P' ℓ) 4 (coeff ℓ)) B' V hB' hV
  intro ε hε
  let c₀ := 1+n
  let c₁ := 1+Real.exp (|δ|)*v
  let η := min (1/(2*c₀)) (ε/c₁)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  have hη : 0 < η := lt_min (div_pos zero_lt_one (by positivity)) (div_pos hε hc₁)
  have hη₀ : n*η ≤ 1/2 := by
    calc
      n*η ≤ c₀*(1/(2*c₀)) := mul_le_mul (by dsimp [c₀]; linarith) (min_le_left _ _) hη.le hc₀.le
      _ = 1/2 := by field_simp [hc₀.ne']
  have hη₁ : Real.exp (|δ|)*(η*v) ≤ ε := by
    calc
      Real.exp (|δ|)*(η*v) = (Real.exp (|δ|)*v)*η := by ring
      _ ≤ c₁*(ε/c₁) := mul_le_mul (by dsimp [c₁]; linarith) (min_le_right _ _) hη.le hc₁.le
      _ = ε := by field_simp [hc₁.ne']
  filter_upwards [hRawInverse,hPatches η hη,eventually_ge_atTop (max 1 (max (2*R) (δ*m/ε)))]
    with ℓ hI hPatch hℓ
  have hPos : 0 < ℓ := zero_lt_one.trans_le ((le_max_left _ _).trans hℓ)
  have hWindow : 2*R ≤ ℓ := (le_max_left _ _).trans ((le_max_right _ _).trans hℓ)
  have hLarge : δ*m/ε ≤ ℓ := (le_max_right _ _).trans ((le_max_right _ _).trans hℓ)
  obtain ⟨F,hF,hFn⟩ := hI
  obtain ⟨b,c,hb,_,hPart,hBnd,hFor,hRev⟩ := hPatch
  have hNative (i : Fin 3) : ‖nativeFibrePatch 4 (shift ℓ i) (b i)‖ ≤ K :=
    (norm_nativeFibrePatch_le 4 (shift ℓ i) (b i)).trans (hBnd i).1
  have hSmall : (∑ i, ‖nativeFibrePatch 4 (shift ℓ i) (b i)‖ * (‖I₀ i‖ * η)) ≤ 1/2 := by
    calc
      _ ≤ ∑ i, K*(‖I₀ i‖*η) := Finset.sum_le_sum (fun i _ ↦
        mul_le_mul_of_nonneg_right (hNative i) (mul_nonneg (norm_nonneg (I₀ i)) hη.le))
      _ = n*η := by rw [← Finset.mul_sum,← Finset.sum_mul]; dsimp only [n]; ring
      _ ≤ 1/2 := hη₀
  obtain ⟨hFin,hDim⟩ := cylindricalSplice_weightedKernel_finrank_le_two Model (P' ℓ) (shift ℓ)
    (coeff ℓ) A δ b c I₀ hI₀ (hA ℓ) hPart hFinite hRank (fun _ ↦ η) (fun _ ↦ hη.le) hRev hSmall
  have hSuppL : ∀ z ∈ tsupport KL.cutoff, |z.1| ≤ R := fun z hz ↦
    (hS₀ z hz).trans (le_max_left _ _)
  have hSuppR : ∀ z ∈ tsupport KR.cutoff, |z.1| ≤ R := fun z hz ↦
    (hS₁ z hz).trans (le_max_right _ _)
  obtain ⟨U,hUn,hUR,hUP⟩ := exists_actual_cylindrical_phaseColumns P Q (coeff ℓ) left right (hA ℓ)
    l r ξL ξR hξL hξR hL hR hl hr KL KR hδ hKL hKR hPos hWindow hη.le hSuppL hSuppR
    eL eR (b 0) (b 2) (hb 0) (hb 2) (hNative 0) (hNative 2) (hFor 0) (hFor 2)
  have hErr : (δ/ℓ)*m ≤ ε := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ hPos).2 (by
      have hh := (div_le_iff₀ hε).1 hLarge
      simpa only [mul_comm] using hh)
  exact ⟨F,U,hF,hFn,hUn,hFin,hDim,hUP.trans hErr,hUR.trans hη₁⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_eventually_cylindricalSplice_physicalPatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_eventually_cylindricalSplice_physicalPatches

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_eventually_cylindricalSplice_phaseInverse_of_physicalPatches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_eventually_cylindricalSplice_phaseInverse_of_physicalPatches
