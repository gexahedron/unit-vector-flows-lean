module
import all JainFirst.Pairwise.HamiltonianImageContinuationEndWindows
public import JainFirst.Unconditional.CompactCompositionCoverage.Density
public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence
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

/-! The density on a central compact strip varies with the actual homotopy parameter. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactEndCoverage
open JainFirst.Unconditional.ContinuationLimitUniqueness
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



theorem density_of_limit (hω : form.IsNondegenerate)
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    {a : ℕ → ℝ} {D' : ContinuationData form} (hEx : CoefficientLimit D a D')
    {l' h' : ChordInterval → Set M} {i o : C(ChordInterval,M)}
    (v : ContinuationStrip D' l' h' i o)
    (h : SmoothReading (I := I) (fun n ↦ (u n).map) a v.map)
    {q : R2} (hq : q ∈ openStrip) :
    Tendsto (fun n ↦ continuationDensity (D n) (u n).map (q+(a n,0))) atTop
      (𝓝 (continuationDensity D' v.map q)) := by
  obtain ⟨F,p,t,α,β,hp₀,ht₀,hF,hF'⟩ := hEx
  have hN : closedStrip ∈ 𝓝 q := Filter.mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  let f (n : ℕ) := stripMap (compactStripShift (a n) (u n).map)
  let g := stripMap v.map
  let z := g q
  let χ := extChartAt I z
  have hχ : z ∈ χ.source := mem_extChartAt_source z
  have hv : Tendsto (fun n ↦ f n q) atTop (𝓝 z) := by
    simpa only [f,g,z,stripMap_compactStripShift_add,comp_apply] using!
      h.values.tendsto_at (show q ∈ closedStrip from Ioo_subset_Icc_self hq)
  have hc : Tendsto (fun n ↦ χ (f n q)) atTop (𝓝 (χ z)) :=
    (continuousAt_extChartAt' hχ).tendsto.comp hv
  have ht : Tendsto (fun n ↦ (p n,q+(t n,0))) atTop (𝓝 (α,q+(β,0))) :=
    hp₀.prodMk_nhds (tendsto_const_nhds.add (ht₀.prodMk_nhds tendsto_const_nhds))
  have A := ((familyJet_continuous F hω z).continuousAt
    (((isOpen_univ.prod (isOpen_extChartAt_target z)).prod isOpen_univ).mem_nhds
      (show (((α,q+(β,0)),χ z),fderiv ℝ (χ ∘ g) q) ∈ (univ ×ˢ χ.target) ×ˢ univ
        from ⟨⟨mem_univ _,χ.map_source hχ⟩,mem_univ _⟩))).tendsto.comp
      ((ht.prodMk_nhds hc).prodMk_nhds (h.firstJetReading.first q hq))
  have he := familyJet_agrees F z (hF' q)
    ((v.smooth.contMDiffAt hN).mdifferentiableAt (by simp)) hχ
  rw [continuationLimitDensity_eq_native] at he
  rw [he] at A
  refine A.congr' ?_
  filter_upwards [hF {q} isCompact_singleton,hv.eventually
      ((isOpen_extChartAt_source z).mem_nhds hχ)] with n hn hn'
  have hg := CompactHomotopyEquationPassage.translated_agrees (F.data (p n)) (t n) q
  exact (familyJet_agrees F z hg
    (((u n).compactStripShift_smooth (a n)).contMDiffAt hN |>.mdifferentiableAt (by simp)) hn').trans
    (on_window (u n) (a n) hq ((hn q (mem_singleton _)).trans hg.symm))

end JainFirst.Unconditional.CompactEndCoverage
