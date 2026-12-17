module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalStateIndex
import all JainFirst.Pairwise.NativeSelectedContinuationSectionCoefficients
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockF2TraceBound
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# Physical readouts at the same strip

Bound the actual vertical derivative on the closure of the retained
background. The argument works with two different straightening clocks.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => volume.restrict (Floer.openStrip : Set Point)

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {P Q : Bool → ℝ → Submodule ℝ E}

local instance : ProperSpace E := FiniteDimensional.proper ℝ E

open JainFirst.Pairwise.NativeSelectedContinuationSection
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

variable {A X Y : Type}
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}
  {S : SpatialStripTube I (M := M) δ P} {U : SpatialStripTube I (M := M) δ Q}

local notation "Jet" => X × (Point →L[ℝ] X)

/-- A finite readout of the physical tube, with the original background
and the actual coefficient domain. -/
structure PhysicalReadout (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (S : SpatialStripTube I (M := M) δ P) (X : Type)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] where
  feature : Point → X
  smooth : ContDiffOn ℝ ∞ feature closedStrip
  read : X × E → A
  read_smooth : ContDiff ℝ ∞ read
  read_eq : ∀ z ∈ closedStrip, ∀ b ∈ ball 0 S.radius, read (feature z,b) = i (S.tube (z,b))
  background : Point →ᵇ (X × (Point →L[ℝ] X))
  background_jet : ∀ z ∈ closedStrip,
    background z = (feature z,fderivWithin ℝ feature closedStrip z)
  injective : ∀ q ∈ closure (range background), Injective (vertical read (q.1,0))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ A] [I.Boundaryless] [IsManifold I ∞ M] in
theorem PhysicalReadout.bounds (R : PhysicalReadout i S X) :
    ∃ (K : Set (X × E)) (C M₀ : ℝ), IsCompact K ∧ K ⊆ {p | Injective (fiberDerivative R.read p)} ∧
      MapsTo (fun z ↦ (R.feature z,0)) closedStrip K ∧
      (∀ z ∈ closedStrip, ‖fderivWithin ℝ R.feature closedStrip z‖ ≤ C) ∧
      (∀ z ∈ closedStrip, ‖fderivWithin ℝ (fun w ↦ R.read (R.feature w,0)) closedStrip z‖ ≤ M₀) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  let _ : ProperSpace Jet := FiniteDimensional.proper ℝ _
  let f : Jet → X × E := fun q ↦ (q.1,0)
  let K := f '' closure (range R.background)
  have hc : IsCompact K := R.background.isBounded_range.isCompact_closure.image
    (continuous_fst.prodMk continuous_const)
  have hr : MapsTo (fun z ↦ (R.feature z,0)) closedStrip K := by
    intro z hz
    refine ⟨R.background z,subset_closure (mem_range_self _),?_⟩
    rw [R.background_jet z hz]
  have hb (z : Point) (hz : z ∈ closedStrip) :
      ‖fderivWithin ℝ R.feature closedStrip z‖ ≤ ‖R.background‖ := by
    have h := (norm_snd_le (R.background z)).trans
      (BoundedContinuousFunction.norm_coe_le_norm R.background z)
    rwa [R.background_jet z hz] at h
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn
    (R.read_smooth.continuous_fderiv (by simp)).continuousOn
  refine ⟨K,‖R.background‖,max B 0 * ‖R.background‖,hc,?_,hr,hb,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact R.injective q hq
  intro z hz
  have h := (R.smooth.differentiableOn (by simp) z hz).hasFDerivWithinAt
  have hq := h.prodMk (hasFDerivWithinAt_const (0 : E) z closedStrip (𝕜 := ℝ))
  have hd := R.read_smooth.differentiable (by simp) (R.feature z,0)
  change ‖fderivWithin ℝ (R.read ∘ (fun w ↦ (R.feature w,(0 : E)))) closedStrip z‖ ≤ _
  rw [(hd.hasFDerivAt.comp_hasFDerivWithinAt z hq).fderivWithin (uniqueDiffOn_closedStrip z hz)]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  apply mul_le_mul ((hB _ (hr hz)).trans (le_max_left _ _)) _ (norm_nonneg _) (le_max_right _ _)
  simp only [ContinuousLinearMap.opNorm_prod,Prod.norm_def,norm_zero]
  exact max_le (hb z hz) (norm_nonneg R.background)

end JainFirst.Unconditional.ContinuationActualIndexAttachment
