module

public import JainFirst.Pairwise.TrineSpatialGluingPatchBounds
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
public import JainFirst.Floer.V4.PairExistence.CompactSpliceTailNeighborhood
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFeatureBackground
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.StripGluingSplice

/-!+# Compact bounds for the actual three splice frames

The middle frame is the Jacobian of the actual finite splice. Its
stationary value may vary with strip time. Compactness of that family,
invertibility, and the original component feature bounds provide all
four uniform bounds needed by the genuine trace-preserving patch maps.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient.TrineGluing

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis JainFirst.StripGluing
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {X Y E : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Feature" => X × Y × ℝ
local notation "Endo" => E →L[ℝ] E

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] in
/-- Translation does not enlarge either component feature derivative;
the cutoff contributes only its fixed derivative bound. -/
theorem norm_spatialSpliceMiddleFeature_derivative_le
    (L : Point → X) (R : Point → Y)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip)
    {C₀ C₁ : ℝ}
    (hL' : ∀ z ∈ closedStrip, ‖fderivWithin ℝ L closedStrip z‖ ≤ C₀)
    (hR' : ∀ z ∈ closedStrip, ‖fderivWithin ℝ R closedStrip z‖ ≤ C₁)
    (ℓ : ℝ) {z : Point} (hz : z ∈ closedStrip) :
    ‖fderivWithin ℝ (spatialSpliceMiddleFeature L R ℓ) closedStrip z‖ ≤
      max C₀ (max C₁ cutoffDerivativeBound) := by
  change z.2 ∈ Icc (0 : ℝ) 1 at hz
  have hzL : z+(ℓ,0) ∈ closedStrip := by
    change (z+(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_add,add_zero] using hz
  have hzR : z-(ℓ,0) ∈ closedStrip := by
    change (z-(ℓ,0)).2 ∈ Icc (0 : ℝ) 1
    simpa only [Prod.snd_sub,sub_zero] using hz
  have hcut : ‖deriv pregluingCutoff z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤
      cutoffDerivativeBound := by
    rw [norm_smul,Real.norm_eq_abs,ContinuousLinearMap.norm_fst,mul_one]
    exact (exists_abs_deriv_pregluingCutoff_le.choose_spec z.1).trans (le_max_left _ _)
  rw [fderivWithin_spatialSpliceMiddleFeature L R ℓ hL hR hz,
    ContinuousLinearMap.opNorm_prod,Prod.norm_def,
    ContinuousLinearMap.opNorm_prod,Prod.norm_def]
  exact max_le_max (hL' _ hzL) (max_le_max (hR' _ hzR) hcut)

/-- Compact invertible stationary finite frames give a uniform bound
for the actual central frame and both of its first jets on every
sufficiently long overlap. No constant-frame normalization is required. -/
theorem exists_uniform_spatialSplice_middleFrame_bounds
    (L : C(Square,X)) (R : C(Square,Y)) (A : Feature → Endo)
    (J : ℝ → Point → Endo) {U : Set Feature}
    (hU : IsOpen U) (hA : ContDiffOn ℝ ∞ A U)
    (hEnd : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      (L (chordFinish,t),R (chordStart,t),β) ∈ U)
    (hInv : ∀ (t : ChordInterval) (β : ℝ), β ∈ Icc (0 : ℝ) 1 →
      (A (L (chordFinish,t),R (chordStart,t),β)).IsInvertible)
    (hL : ContDiffOn ℝ ∞ (fun z : Point ↦ L (stripParameter z.1,chordParameter z.2)) closedStrip)
    (hR : ContDiffOn ℝ ∞ (fun z : Point ↦ R (stripParameter z.1,chordParameter z.2)) closedStrip)
    {C₀ C₁ : ℝ}
    (hL' : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun z : Point ↦ L (stripParameter z.1,chordParameter z.2)) closedStrip z‖ ≤ C₀)
    (hR' : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun z : Point ↦ R (stripParameter z.1,chordParameter z.2)) closedStrip z‖ ≤ C₁)
    (hJ : ∀ᶠ ℓ : ℝ in atTop, ∀ z ∈ closedStrip, |z.1| ≤ ℓ/2 →
      J ℓ z = A (spatialSpliceMiddleFeature
        (fun w : Point ↦ L (stripParameter w.1,chordParameter w.2))
        (fun w : Point ↦ R (stripParameter w.1,chordParameter w.2)) ℓ z)) :
    ∃ M > (0 : ℝ), ∃ D ≥ (0 : ℝ), ∀ᶠ ℓ : ℝ in atTop,
      ContDiffOn ℝ ∞ (J ℓ) (spatialSpliceFramePatch ℓ 1 ∩ closedStrip) ∧
      (∀ z ∈ spatialSpliceFramePatch ℓ 1 ∩ closedStrip, (J ℓ z).IsInvertible) ∧
      ∀ z ∈ spatialSpliceFramePatch ℓ 1 ∩ openStrip,
        ‖J ℓ z‖ ≤ M ∧ ‖(J ℓ z).inverse‖ ≤ M ∧
        ‖fderiv ℝ (J ℓ) z‖ ≤ D ∧
        ‖fderiv ℝ (fun w ↦ (J ℓ w).inverse) z‖ ≤ D := by
  let e (q : ChordInterval × ℝ) : Feature :=
    (L (chordFinish,q.1),R (chordStart,q.1),q.2)
  let K := e '' ((univ : Set ChordInterval) ×ˢ Icc (0 : ℝ) 1)
  have he : Continuous e := (L.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk
    ((R.continuous.comp (continuous_const.prodMk continuous_fst)).prodMk continuous_snd)
  have hK : IsCompact K := (isCompact_univ.prod isCompact_Icc).image he
  have hKU : K ⊆ U := by
    rintro q ⟨⟨t,β⟩,ht,rfl⟩
    exact hEnd t β ht.2
  have hKI : ∀ q ∈ K, (A q).IsInvertible := by
    rintro q ⟨⟨t,β⟩,ht,rfl⟩
    exact hInv t β ht.2
  obtain ⟨W,M,hW,hKW,_,hM,hAW,hIW,hBounds⟩ :=
    exists_compact_patchFrame_bounds A hK hU hKU hA hKI
  have hEndW (t : ChordInterval) (β : ℝ) (hβ : β ∈ Icc (0 : ℝ) 1) :
      (L (chordFinish,t),R (chordStart,t),β) ∈ W := hKW ⟨(t,β),⟨mem_univ _,hβ⟩,rfl⟩
  let L₀ := fun z : Point ↦ L (stripParameter z.1,chordParameter z.2)
  let R₀ := fun z : Point ↦ R (stripParameter z.1,chordParameter z.2)
  let q := spatialSpliceMiddleFeature L₀ R₀
  let C := max 0 (max C₀ (max C₁ cutoffDerivativeBound))
  have hC : 0 ≤ C := le_max_left _ _
  refine ⟨M,hM,M*C,mul_nonneg hM.le hC,?_⟩
  filter_upwards [hJ,eventually_two_compactTails_mem_of_isOpen L R hW hEndW,
    eventually_ge_atTop (0 : ℝ)] with ℓ hJℓ hWℓ hℓ
  let V := spatialSpliceFramePatch ℓ 1 ∩ closedStrip
  have hBand {z : Point} (hz : z ∈ V) : |z.1| ≤ ℓ/2 := by
    have hs : |z.1| < 7*ℓ/16 := hz.1
    linarith
  have hqW {z : Point} (hz : z ∈ V) : q ℓ z ∈ W := by
    have hw := hWℓ z.1 (chordParameter z.2) (pregluingCutoff z.1) (hBand hz)
      ⟨pregluingCutoff_nonneg _,pregluingCutoff_le_one _⟩
    simpa only [q,spatialSpliceMiddleFeature,L₀,R₀,Prod.fst_add,Prod.snd_add,
      Prod.fst_sub,Prod.snd_sub,add_zero,sub_zero] using hw
  have hEq {z : Point} (hz : z ∈ V) : J ℓ z = A (q ℓ z) := hJℓ z hz.2 (hBand hz)
  have hq : ContDiffOn ℝ ∞ (q ℓ) closedStrip :=
    contDiffOn_spatialSpliceMiddleFeature L₀ R₀ ℓ hL hR
  have hJs : ContDiffOn ℝ ∞ (J ℓ) V :=
    (hAW.comp (hq.mono inter_subset_right) (fun _ hz ↦ hqW hz)).congr (fun _ hz ↦ hEq hz)
  refine ⟨hJs,fun z hz ↦ (hEq hz).symm ▸ (hBounds _ (hqW hz)).1,?_⟩
  intro z hz
  have hzV : z ∈ V := ⟨hz.1,Ioo_subset_Icc_self hz.2⟩
  have hV : V ∈ 𝓝 z := inter_mem
    ((isOpen_spatialSpliceFramePatch ℓ 1).mem_nhds hz.1) (stripClosed_mem_nhds hz.2)
  have hNear : J ℓ =ᶠ[𝓝 z] A ∘ q ℓ := by
    filter_upwards [hV] with w hw
    exact hEq hw
  have hqd : DifferentiableAt ℝ (q ℓ) z :=
    ((hq _ hzV.2).contDiffAt (stripClosed_mem_nhds hz.2)).differentiableAt (by simp)
  have hdq : ‖fderiv ℝ (q ℓ) z‖ ≤ C := by
    rw [← fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz.2)]
    exact (norm_spatialSpliceMiddleFeature_derivative_le L₀ R₀ hL hR hL' hR' ℓ hzV.2).trans
      (le_max_right _ _)
  have hb := hBounds _ (hqW hzV)
  exact patchFrame_composition_bounds A (q ℓ) (J ℓ) hM.le
    (((hAW _ (hqW hzV)).contDiffAt (hW.mem_nhds (hqW hzV))).differentiableAt (by simp))
    (((hIW _ (hqW hzV)).contDiffAt (hW.mem_nhds (hqW hzV))).differentiableAt (by simp))
    hqd hNear hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2 hdq

end JainFirst.Pairwise.TrineAmbient.TrineGluing
