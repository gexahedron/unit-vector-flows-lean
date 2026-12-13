module
public import JainFirst.Unconditional.CompactCompositionCoverage.Density
import all JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInputCore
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

/-! A quiet region has no punctures, and every slice limit there is a complete chord of its own Hamiltonian. -/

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


open ContinuationRemovable ContinuationChordEnds ContinuationChordMatching

theorem read_chord (hω : form.IsNondegenerate)
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    {σ : ℕ → ℕ} {a : ℕ → ℝ} (hq : Quiet u σ a) {d B : ℝ} (hd : 0 < d)
    (hB : ∀ n, (u n).energy ≤ B)
    {P : StripData form} {L₀ : Set M}
    (hc : LimitLevelsComplete (ContinuationData.ofStripData P)
      (fun _ ↦ L₀) (fun _ ↦ U) P P L₀ U L₀ U)
    (hEx : CoefficientLimit (D ∘ σ) a (ContinuationData.ofStripData P))
    {Z : Finset R2} {v : R2 → M}
    (h : Profile u univ d B σ a (ContinuationData.ofStripData P) (fun _ ↦ L₀) Z v)
    [CompactSpace M] :
    ∃ o : HamiltonianChord P L₀ U,
      Tendsto (fun n ↦ slice (u (σ n)) (a n)) atTop (𝓝 o.val) := by
  have hZ := hq.empty hd h
  subst Z
  let D' := ContinuationData.ofStripData P
  have hlim := profile_density (D := D ∘ σ) (low := low ∘ σ)
    (x := x ∘ σ) (y := y ∘ σ) hω (fun n ↦ u (σ n)) a hEx
    (δ := d) (B := B) (v := v) (K := univ) (L' := fun _ ↦ L₀) h
  have hint := (moving_energy_off_finsets
    (D := D ∘ σ) (lower := low ∘ σ) (upper := fun _ _ ↦ U) (input := x ∘ σ) (output := y ∘ σ)
    (fun n ↦ u (σ n)) (fun _ : Unit ↦ a)
    (fun i j hij ↦ (hij (Subsingleton.elim i j)).elim) (fun _ ↦ ∅)
    (e := fun _ ↦ continuationLimitDensity D' v)
    (fun _ q hq' ↦ hlim q hq'.1) (Eventually.of_forall fun n ↦ hB (σ n))).1 ()
  have heq : continuationRawDensity D' v = continuationLimitDensity D' v := by
    funext z
    rw [continuationRawDensity_eq_local,localContinuationDensity_eq_native_limit]
  obtain ⟨_,_,hv,⟨hs,_⟩,he,h₀,h₁⟩ := h
  simp only [Finset.coe_empty,compl_empty,inter_univ] at hv hs he h₀ h₁ hint
  have he' (q : R2) (hq' : q ∈ openStrip) : ContinuationEquationAt D' v q :=
    continuationEquationAt_of_local (localContinuationEquation_of_complexLinear (he q hq'))
  obtain ⟨o,i,w,_,_,hw,hw',_⟩ := hc v hs he' h₀ h₁ (isClosed_closure.isCompact)
    (by rw [show continuationRawDensity _ _ = _ from heq]; exact hint.mono_set (fun _ hz ↦ Ioo_subset_Icc_self hz))
  refine ⟨o,hq.constant hB (w := w) ?_⟩
  constructor
  · simp only [Finset.coe_empty,sdiff_empty]
    exact hv.congr_right (fun z hz ↦ (hw z hz).symm)
  · intro q hq'
    rw [hw' _ hq'.1,show continuationRawDensity _ _ = _ from heq]
    exact hlim q hq'.1

end JainFirst.Unconditional.CompactCompositionCoverage
