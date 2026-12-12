module

public import JainFirst.Unconditional.MovingHomotopyLevels.Energy
public import JainFirst.NativeStripSeparatedWindows
import all JainFirst.StripBubble2Separation
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.SeparatedWindowEnergy
import all JainFirst.StripCompactnessRescaling
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The tolerance in the extraction refers to the same Euclidean footprint
as the original longitudinalWindow definition. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ENNReal ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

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

theorem disc_shift (s : ℝ) :
    shiftedContinuationWindow s disc = L '' longitudinalWindow s 2 := by
  rw [disc,shiftedContinuationWindow,longitudinalWindow,affineFootprint,image_image,image_image]
  congr 1
  funext z
  rw [one_smul,map_add,add_comm]
  rfl

theorem mass_original (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n)) (n : ℕ) (s : ℝ) :
    mass u n s = ∫ z in longitudinalWindow s 2, continuationDensity (D n) (u n).map (L z) := by
  rw [mass,shiftedContinuationWindow_integral,disc_shift]
  exact Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
    Complex.equivRealProdCLM.toHomeomorph.measurableEmbedding _ _

end JainFirst.Unconditional.MovingHomotopyLevels
