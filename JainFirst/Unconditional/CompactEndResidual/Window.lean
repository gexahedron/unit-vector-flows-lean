module
public import JainFirst.Validation.HomotopyCompositionResidual.PhysicalMemLp


public import JainFirst.Unconditional.ContinuationPreglueResidual.Main

/-! Estimate the weighted physical residual before a frame or a completed equation is chosen. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.CompactEndResidual
open JainFirst.Native.StripAnalysis JainFirst.Validation.HomotopyCompositionResidual
  JainFirst.Validation.CompositionWindowFourths
open ContinuationPreglueResidual ContinuationEndJets

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 240000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1

local notation "μ" => (volume.restrict JainFirst.Floer.openStrip : Measure Point)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {δ : ℝ} {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}


/-- The weighted norm uses the original inclusion and the two-ended weight. -/
def physicalNorm (i : SmoothEmbedding I 𝓘(ℝ,A) ∞ M A) (δ : ℝ)
    (K : ContinuationData form) (m : C(Square,M)) : ℝ≥0∞ :=
  eLpNorm (fun z : Point ↦ Real.exp (δ * |z.1|) •
    (show A from mfderiv I 𝓘(ℝ,A) i (stripMap m z) (continuationNativeResidual K m z))) 4 μ

theorem window_bound {R rate c B : ℝ} (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hc : |c| ≤ R / 2)
    {m : C(Square,M)}
    (hω : form.IsNondegenerate) (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap m) Floer.closedStrip)
    (hb : ∀ z ∈ residualWindow c,
      ‖(show A from mfderiv I 𝓘(ℝ,A) i (stripMap m z) (continuationNativeResidual K m z))‖ ≤
        B * Real.exp (-(rate * (R/2))))
    (hs : ∀ z ∈ openStrip, 1 < |z.1-c| → continuationNativeResidual K m z = 0) :
    physicalNorm i δ K m ≤ ENNReal.ofReal
      ((B * Real.exp δ * (2:ℝ) ^ (1 / (4:ℝ))) * Real.exp (-(((rate-δ)/2)*R))) := by
  let L := B * Real.exp δ * Real.exp (-(((rate-δ)/2)*R))
  have hl : 0 ≤ L := by unfold L; positivity
  have hm := measurableSet_residualWindow c
  have hf : μ (residualWindow c) ≠ ⊤ := by rw [measure_residualWindow]; norm_num
  let g : StripLp (E := ℝ) 4 := indicatorConstLp 4 hm hf L
  have hn : ‖g‖ ≤ L * (2:ℝ) ^ (1/(4:ℝ)) := by
    have h := norm_indicatorConstLp_le (p := 4) (hs := hm) (hμs := hf) (c := L)
    simpa only [g,Real.norm_of_nonneg hl,measureReal_def,measure_residualWindow,
      ENNReal.toReal_ofNat] using h
  have hg : eLpNorm (g : Point → ℝ) 4 μ = ENNReal.ofReal ‖g‖ := by
    rw [Lp.norm_def,ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top g)]
  refine le_trans (b := eLpNorm (g : Point → ℝ) 4 μ) ?_ ?_
  · have hLp := original_weightedPhysical_memLp_of_supported_closedStrip i hω K m δ hu hm
      (K := Icc (c-1) (c+1) ×ˢ Width)
      (fun _ hz ↦ ⟨hz.1,Ioo_subset_Icc_self hz.2⟩) (isCompact_Icc.prod isCompact_Icc)
      (fun _ hz ↦ hz.2) (fun z hz h ↦ by
        have h₀ : 1 < |z.1-c| := lt_of_not_ge (fun a ↦ h (mem_residualWindow_iff.mpr ⟨a,hz⟩))
        simp only [physicalResidual, hs z hz h₀, map_zero])
    unfold physicalNorm
    refine eLpNorm_mono_ae hLp.aestronglyMeasurable ?_
    change ∀ᵐ z ∂μ, ‖Real.exp (δ * |z.1|) •
      (show A from mfderiv I 𝓘(ℝ,A) i (stripMap m z) (continuationNativeResidual K m z))‖ ≤ ‖g z‖
    filter_upwards [indicatorConstLp_coeFn (p := 4) (hs := hm) (hμs := hf) (c := L),
      JainFirst.Floer.openStrip_ae] with z hgz hz
    rw [show g z = _ from hgz]
    by_cases hw : z ∈ residualWindow c
    · rw [indicator_of_mem hw,Real.norm_of_nonneg hl,norm_smul,
        Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_left (hb z hw) (Real.exp_nonneg _)).trans
        (weighted_window_decay hδ hB hc hw)
    · have h : 1 < |z.1-c| := lt_of_not_ge (fun h ↦ hw (mem_residualWindow_iff.mpr ⟨h,hz⟩))
      rw [hs z hz h,map_zero,smul_zero,norm_zero,indicator_of_notMem hw,norm_zero]
  · rw [hg]
    apply ENNReal.ofReal_le_ofReal
    convert hn using 1
    unfold L
    ring

end JainFirst.Unconditional.CompactEndResidual
