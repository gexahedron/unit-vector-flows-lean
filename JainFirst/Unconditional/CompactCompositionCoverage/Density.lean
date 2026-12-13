module
public import JainFirst.Unconditional.MovingEndInverse.Between
public import JainFirst.Unconditional.MovingEndInverse.Constant
public import JainFirst.Unconditional.CompactRelativeLevels.Energy

public import JainFirst.Unconditional.CompactRelativeLevels.Mass
public import JainFirst.Unconditional.MovingHomotopyLevels.Gap

public import JainFirst.Unconditional.MovingHomotopyLevels.Charge
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.AutonomousWindowMassConvergence
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Pointwise convergence of the density on a translated compact relative window. The perturbation can be nonzero at every finite length. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionCoverage
open CompactRelativeLevels MovingEndInverse

open MovingHomotopyLevels CompactHomotopyEquationPassage

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  Pairwise.NativeRelativeContinuation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

variable [FiniteDimensional ℝ E] [I.Boundaryless]


theorem profile_density (hω : form.IsNondegenerate)
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)) (a : ℕ → ℝ)
    {D' : ContinuationData form} (hEx : CoefficientLimit D a D')
    {δ B : ℝ} {K : Set M} {L' : ℝ → Set M} {v : R2 → M}
    (h : Profile u K δ B id a D' L' ∅ v)
    (q : R2) (hqO : q ∈ openStrip) :
    Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q + (a n,0))) atTop
      (𝓝 (continuationLimitDensity D' v q)) := by
  obtain ⟨_,_,hval₀,⟨hs₀,hj₀⟩,_⟩ := h
  simp only [Finset.coe_empty,compl_empty] at hs₀ hval₀ hj₀
  have hv : ContMDiffOn IR I 1 v (closedStrip ∩ univ) := hs₀.of_le (by simp)
  have hval : TendstoLocallyUniformlyOn (maps u id a) v atTop (closedStrip ∩ univ) := hval₀
  have hj (p : M) : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (extChartAt I p ∘ maps u id a n) closedStrip)
      (fderivWithin ℝ (extChartAt I p ∘ v) closedStrip) atTop
      ((closedStrip ∩ univ) ∩ v ⁻¹' (extChartAt I p).source) := by
    let T := continuousMultilinearCurryFin1 ℝ R2 E
    have heq (g : R2 → E) (q : R2) (hq : q ∈ closedStrip) :
        T (iteratedFDerivWithin ℝ 1 g closedStrip q) = fderivWithin ℝ g closedStrip q := by
      apply ContinuousLinearMap.ext
      intro z
      simp [T,iteratedFDerivWithin_one_apply (uniqueDiffOn_closedStrip q hq)]
    exact ((T.isometry.uniformContinuous.comp_tendstoLocallyUniformlyOn (hj₀ p 1)).congr
      (fun n q hq ↦ heq _ q hq.1.1)).congr_right (fun q hq ↦ heq _ q hq.1.1)
  let m (n : ℕ) := compactStripShift (a n) (u n).map
  let f (n : ℕ) := stripMap (m n)
  have hf (n : ℕ) : ContMDiffOn IR I 1 (f n) closedStrip :=
    ((u n).compactStripShift_smooth (a n)).of_le (by simp)
  have hqS : q ∈ closedStrip := Ioo_subset_Icc_self hqO
  have hq' : q ∈ closedStrip ∩ univ := ⟨hqS,mem_univ _⟩
  obtain ⟨F,p,t,α,β,hp₀,ht₀,hF,hF'⟩ := hEx
  obtain ⟨b,hb,hbEq⟩ := family_density_joint F hp₀ ht₀ hF'
    hω isOpen_univ hf hv hval hj hq'
  have hc : Tendsto (fun n : ℕ ↦ (n,q)) atTop
      (atTop ×ˢ 𝓝[(closedStrip ∩ univ) ∩ openStrip] q) :=
    tendsto_id.prodMk (tendsto_const_nhdsWithin ⟨hq',hqO⟩)
  rw [hbEq hqO] at hb
  refine (hb.comp hc).congr' ((hF {q} isCompact_singleton).mono fun n hn ↦ ?_)
  exact on_window (u n) (a n) hqO ((hn q (mem_singleton _)).trans (translated_agrees _ _ _).symm)

end JainFirst.Unconditional.CompactCompositionCoverage
