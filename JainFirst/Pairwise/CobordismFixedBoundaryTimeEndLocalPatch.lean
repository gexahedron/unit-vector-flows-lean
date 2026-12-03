module

public import JainFirst.Pairwise.CobordismFixedBoundaryTimeEndParametrix
public import JainFirst.Native.StripAnalysis.ModelPatch
import all JainFirst.Native.StripAnalysis.FibreCutoff
import all JainFirst.Native.BlockF2ClosedCore

/-!
# From a genuine variable reference to exact localized native patches

On its own open region a smooth real frame and its true inverse conjugate
the actual principal to the reference principal. Longitudinal cutoff
and frame derivative bounds make the two actual zeroth-order defects
compact, even though the reference principal may vary in time.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal

namespace JainFirst.Pairwise

open NativeInterface.V2
open Native.StripAnalysis
open Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6100000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (V × V × V)
local notation "Endo" => (V →L[ℝ] V)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
set_option quotPrecheck false in
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The nonautonomous tail reference is retained exactly after localizing
both real frame maps. Their pointwise composition is the squared cutoff. -/
theorem exists_cobordismFixedBoundary_timeEndLocalPatch_of_cutoff
    (P Q : Planes) (J S J₀ : Point → Endo) (M₀ : Lp (Jet →L[ℝ] V) ∞ ν)
    (hM₀ : ∀ᵐ z ∂ν, ∀ q : Jet, M₀ z q = q.2.1 + J₀ z q.2.2)
    (hJ : ContinuousOn J Floer.openStrip) (hS : ContinuousOn S Floer.openStrip)
    (hJ₀ : ContinuousOn J₀ Floer.openStrip)
    {U : Set Point} (hU : IsOpen U) (χ : Point → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (A B : Point → Endo) (hA : ContDiffOn ℝ ∞ A (U ∩ Floer.closedStrip))
    (hB : ContDiffOn ℝ ∞ B (U ∩ Floer.closedStrip))
    (hBA : ∀ z ∈ U ∩ Floer.closedStrip, LeftInverse (B z) (A z))
    (hAB : ∀ z ∈ U ∩ Floer.closedStrip, RightInverse (B z) (A z))
    (hInter : ∀ z ∈ U ∩ Floer.closedStrip, ∀ v, J₀ z (A z v) = A z (J z v))
    (hP : ∀ s, ((s, 0) ∈ U → MapsTo (A (s, 0)) (P false s) (Q false s)) ∧
      ((s, 1) ∈ U → MapsTo (A (s, 1)) (P true s) (Q true s)))
    (hQ : ∀ s, ((s, 0) ∈ U → MapsTo (B (s, 0)) (Q false s) (P false s)) ∧
      ((s, 1) ∈ U → MapsTo (B (s, 1)) (Q true s) (P true s)))
    {B₀ C K L κ : ℝ} (hB₀ : 0 ≤ B₀) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L) (hκ : 0 < κ)
    (hχB : ∀ z ∈ Floer.openStrip, |χ z| ≤ 1)
    (hχD : ∀ z ∈ Floer.openStrip, ‖fderiv ℝ χ z‖ ≤ K * Real.exp (-κ * |z.1|))
    (hABound : ∀ z ∈ U ∩ Floer.openStrip, ‖A z‖ ≤ B₀ ∧ ‖B z‖ ≤ B₀)
    (hADecay : ∀ z ∈ U ∩ Floer.openStrip,
      ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|) ∧
      ‖fderiv ℝ B z‖ ≤ C * Real.exp (-κ * |z.1|))
    (hJBound : ∀ z ∈ Floer.openStrip, ‖J z‖ ≤ L ∧ ‖J₀ z‖ ≤ L)
    (hSDecay : ∀ z ∈ Floer.openStrip, ‖S z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    ∃ F : CobordismFixedBoundaryTimeEndPatch P J S,
      F.modelPlanes = Q ∧ F.modelPrincipal = J₀ ∧ F.modelSymbol = M₀ ∧
      ∀ z ∈ Floer.closedStrip, ∀ v, F.outOfModel.toFun z (F.intoModel.toFun z v) = (χ z)^2 • v := by
  obtain ⟨α, hα, hαsize⟩ := exists_stripFibreMap_cutoff P Q hU χ hχ hχU A hA hP
    hB₀ hC hK hκ hχB hχD (fun z hz ↦ (hABound z hz).1) (fun z hz ↦ (hADecay z hz).1)
  obtain ⟨β, hβ, hβsize⟩ := exists_stripFibreMap_cutoff Q P hU χ hχ hχU B hB hQ
    hB₀ hC hK hκ hχB hχD (fun z hz ↦ (hABound z hz).2) (fun z hz ↦ (hADecay z hz).2)
  have hrev (z : Point) (hz : z ∈ U ∩ Floer.closedStrip) (v : V) : J z (B z v) = B z (J₀ z v) := by
    apply (hBA z hz).injective
    rw [← hInter z hz, hAB z hz v, hAB z hz (J₀ z v)]
  have hin : ∀ᵐ z ∂ν, ∀ v, J₀ z (α.toFun z v) = α.toFun z (J z v) := by
    filter_upwards [Floer.openStrip_ae] with z hz
    intro v
    rw [hα]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hInter z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  have hout : ∀ᵐ z ∂ν, ∀ v, J z (β.toFun z v) = β.toFun z (J₀ z v) := by
    filter_upwards [Floer.openStrip_ae] with z hz
    intro v
    rw [hβ]
    simp only [smul_apply, map_smul]
    by_cases hχz : χ z = 0
    · simp only [hχz, zero_smul]
    · rw [hrev z ⟨hχU (subset_tsupport χ hχz), Ioo_subset_Icc_self hz⟩]
  let D := 2 * C + K * B₀
  have hd : 0 ≤ D := by dsimp [D]; positivity
  have hb₀ : ∀ᵐ z ∂ν, ‖α.toFun z‖ ≤ B₀ ∧ ‖J₀ z‖ ≤ L := by
    filter_upwards [Floer.openStrip_ae] with z hz
    exact ⟨(hαsize z hz).1, (hJBound z hz).2⟩
  have hb₁ : ∀ᵐ z ∂ν, ‖β.toFun z‖ ≤ B₀ ∧ ‖J z‖ ≤ L := by
    filter_upwards [Floer.openStrip_ae] with z hz
    exact ⟨(hβsize z hz).1, (hJBound z hz).1⟩
  have hdec₀ : ∀ᵐ z ∂ν, ‖S z‖ + ‖(0 : Point → Endo) z‖ + ‖fderiv ℝ α.toFun z‖ ≤
      D * Real.exp (-κ * |z.1|) := by
    filter_upwards [Floer.openStrip_ae] with z hz
    have H := add_le_add (hSDecay z hz) (hαsize z hz).2
    simp only [Pi.zero_apply, ContinuousLinearMap.opNorm_zero, add_zero]
    exact H.trans_eq (by dsimp [D]; ring)
  have hdec₁ : ∀ᵐ z ∂ν, ‖(0 : Point → Endo) z‖ + ‖S z‖ + ‖fderiv ℝ β.toFun z‖ ≤
      D * Real.exp (-κ * |z.1|) := by
    filter_upwards [Floer.openStrip_ae] with z hz
    have H := add_le_add (hSDecay z hz) (hβsize z hz).2
    simp only [Pi.zero_apply, ContinuousLinearMap.opNorm_zero, zero_add]
    exact H.trans_eq (by dsimp [D]; ring)
  have hα' : ContDiffOn ℝ 1 α.toFun Floer.openStrip :=
    (α.smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hβ' : ContDiffOn ℝ 1 β.toFun Floer.openStrip :=
    (β.smooth.of_le (by simp)).mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  obtain ⟨hAm, hAe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_endBounds
    α.toFun J₀ S 0 hα' hJ₀ hS continuousOn_const hB₀ hL hd hκ hb₀ hdec₀
  obtain ⟨hBm, hBe⟩ := memLp_and_expDecay_stripFibreCRCorrection_of_endBounds
    β.toFun J 0 S hβ' hJ continuousOn_const hS hB₀ hL hd hκ hb₁ hdec₁
  let F : CobordismFixedBoundaryTimeEndPatch P J S := {
    modelPlanes := Q
    modelPrincipal := J₀
    modelPotential := 0
    modelSymbol := M₀
    modelExact := hM₀.mono (fun z hz q ↦ by simpa only [Pi.zero_apply, zero_apply, add_zero] using hz q)
    intoModel := α
    outOfModel := β
    intoPrincipal := hin
    outPrincipal := hout
    intoBound := hAm
    outBound := hBm
    intoDecay := ⟨(B₀ + 1 + L) * D, by positivity, κ, hκ, hAe⟩
    outDecay := ⟨(B₀ + 1 + L) * D, by positivity, κ, hκ, hBe⟩ }
  refine ⟨F, rfl, rfl, rfl, fun z hz v ↦ ?_⟩
  change β.toFun z (α.toFun z v) = _
  rw [hα, hβ]
  simp only [smul_apply, map_smul, smul_smul, ← pow_two]
  by_cases hχz : χ z = 0
  · simp [hχz]
  · rw [hBA z ⟨hχU (subset_tsupport χ hχz), hz⟩ v]

end JainFirst.Pairwise
