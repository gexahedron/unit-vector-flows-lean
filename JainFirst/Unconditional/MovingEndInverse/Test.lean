module

public import JainFirst.Unconditional.MovingEndInverse.Support
import all JainFirst.Native.StripAnalysis.FibrePartition
public import JainFirst.Native.BlockF2FibreFieldBounds
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseColumnResponse
import all JainFirst.Native.BlockF2WeightGauge

/-! Evaluate a fixed physical test through the actual, possibly nonconstant, change of frames. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option synthInstance.maxHeartbeats 240000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Jet" => (V × V × V)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Planes" => (Bool → ℝ → Submodule ℝ V)
local notation "Symbol" => Lp (Jet →L[ℝ] V) ∞ ν
local notation "Endo" => (V →L[ℝ] V)


open JainFirst.Unconditional.MovingEndInverse


open JainFirst.Unconditional.ContinuationBreakingSlicedInverse
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Y" => StripLp (E := V) 4
local notation "W[" δ "," P "]" => StripW1p δ P 4

variable {P Q : Bool → ℝ → Submodule ℝ V} {δ : ℝ}

/-- The extension is unrestricted away from the support of the phase.
There it only serves to define a bounded map on the ambient space. -/
structure PhaseFrame (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  read : Point → V →L[ℝ] V
  jets : MemLp (stripFibreJetField read) ∞ (volume.restrict Floer.openStrip)

def PhaseFrame.test (g : PhaseFrame V) (K : InteriorPhaseTest V) (hδ : 0 ≤ δ)
    (a : ℝ) : W[δ,P] →L[ℝ] ℝ :=
  (K.ambientFunctional δ hδ a (ContinuousLinearEquiv.refl ℝ V)).comp
    ((Lp.operatorMultiplication 4 (g.jets.toLp (stripFibreJetField g.read))).comp
      (StripW1p δ P 4).subtypeL)

omit [CompleteSpace V] in
theorem PhaseFrame.test_apply (g : PhaseFrame V) (K : InteriorPhaseTest V) (hδ : 0 ≤ δ)
    (a : ℝ) (u : W[δ,P]) :
    g.test K hδ a u =
      ∫ z, K.cutoff (z+(a,0)) * (Real.exp (-δ * |z.1|) * K.covector (g.read z (u.val z).1)) ∂ν := by
  let L := g.jets.toLp (stripFibreJetField g.read)
  change K.ambientFunctional δ hδ a (ContinuousLinearEquiv.refl ℝ V)
    (Lp.operatorMultiplication 4 L u.val) = _
  rw [K.ambientFunctional_apply]
  apply integral_congr_ae
  filter_upwards [Lp.operatorMultiplication_ae L u.val,g.jets.coeFn_toLp] with z hz hg
  change L z = stripFibreJetField g.read z at hg
  rw [hz,hg,stripFibreJetField_apply]
  rfl

theorem exists_identity_strip (P : Planes) :
    ∃ b : StripFibreMap P P, (∀ z, b.toFun z = ContinuousLinearMap.id ℝ V) ∧
      ‖b.sourceMap 0 4‖ ≤ 1 := by
  let F : Point → Endo := fun _ ↦ ContinuousLinearMap.id ℝ V
  have hv : MemLp F ∞ ν := by
    exact memLp_top_of_bound aestronglyMeasurable_const ‖ContinuousLinearMap.id ℝ V‖
      (Eventually.of_forall fun _ ↦ le_rfl)
  have hj : MemLp (stripFibreJetField F) ∞ ν := by
    apply memLp_top_stripFibreJetField_of_bound F contDiffOn_const
      (‖ContinuousLinearMap.id ℝ V‖ + ‖(0 : Point →L[ℝ] Endo)‖)
    intro z _
    simp [F]
  let b : StripFibreMap P P := ⟨F,contDiffOn_const,hj,hv,
    fun _ ↦ ⟨fun _ h ↦ h,fun _ h ↦ h⟩⟩
  refine ⟨b,fun _ ↦ rfl,ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_⟩
  intro u
  have he : b.sourceMap 0 4 u = u := by
    apply stripGrowingValueL_injective 0 le_rfl P 4
    exact Lp.ext (b.sourceMap_value_ae 0 4 u)
  rw [he,one_mul]

end JainFirst.Native.StripAnalysis
