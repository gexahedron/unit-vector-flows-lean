module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyComparison
public import JainFirst.Unconditional.ContinuationEnergyConvergence.VelocityL2
public import JainFirst.Unconditional.ContinuationEnergyConvergence.CompactImage
public import JainFirst.Unconditional.ContinuationJets.Displacement

/-!
# Energy comparison for the same retained continuation frames and states

Every analytic input in the generic quadratic comparison is supplied here
from the originally fixed feature set, reader, radius, positive weight,
boundary planes and correction states.  The only reference estimate is a
bounded squared longitudinal integral for the original preglues.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationFiniteEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ProperSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {Pminus Pplus : StripData form}

/-- Vanishing original correction norms imply a vanishing difference
between the corrected and original preglued tame energies.  This uses one
fixed reader and the exact supplied sequence of frames and states. -/
theorem framed_tameEnergy_difference_tendsto
    (A : FixedCoefficients incl F) (hδ : 0 < δ) (hi : Isometry incl)
    (normalize : Amb → M) {O : Set Amb} (hO : IsOpen O)
    (hNormalize : ContMDiffOn 𝓘(ℝ, Amb) I ∞ normalize O)
    (hImage : range incl ⊆ O) (hLeft : LeftInverse normalize incl)
    (hNeg : K.ExactOnStripData Pminus (Iic 0))
    (hPos : K.ExactOnStripData Pplus (Ici 1))
    (centre : ℕ → C(Square, M))
    (S : ∀ n, FramedSectionAt K δ lower upper lowerBrane upperBrane
      input output A (centre n))
    (b : ∀ n, StripW1p δ (S n).planes 4)
    (hb : ∀ n, b n ∈ (S n).tube.region)
    (hSmooth : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap ((S n).tube.map (b n))) closedStrip)
    (hCentre : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (centre n)) closedStrip)
    (hCentreLp : ∀ n, MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)) 2 ν)
    (hbase : ∃ B ≥ 0, ∀ᶠ n in atTop,
      (∫ z, ‖fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)‖ ^ 2 ∂ν) ≤ B)
    (hSmall : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ z, tameDensity K ((S n).tube.map (b n)) z ∂ν) -
      (∫ z, tameDensity K (centre n) z ∂ν)) atTop (𝓝 0) := by
  let _ : Nonempty M := ⟨centre 0 (chordStart, chordStart)⟩
  obtain ⟨C, hC, hCrange⟩ := exists_uniform_framed_compact_image
    (K := K) (δ := δ) (lower := lower) (upper := upper)
    (lowerBrane := lowerBrane) (upperBrane := upperBrane)
    (input := input) (output := output) A hi
  have hcompact : ∃ C : Set M, IsCompact C ∧
      ∀ᶠ n in atTop, range ((S n).tube.map (b n)) ⊆ C ∧ range (centre n) ⊆ C := by
    refine ⟨C, hC, Eventually.of_forall fun n ↦ ?_⟩
    exact ⟨(hCrange (S n)).2 (b n) (hb n), (hCrange (S n)).1⟩
  have hdisplacement : ∀ ε > 0, ∀ᶠ n in atTop, ∀ z ∈ closedStrip,
      ‖incl (stripMap ((S n).tube.map (b n)) z) - incl (stripMap (centre n) z)‖ < ε := by
    intro ε hε
    obtain ⟨η, hη, hdisp⟩ := ContinuationJets.exists_uniform_physical_displacement
      (K := K) (lower := lower) (upper := upper)
      (lowerBrane := lowerBrane) (upperBrane := upperBrane)
      (input := input) (output := output) A hδ.le hi hε
    filter_upwards [hSmall.eventually (gt_mem_nhds hη)] with n hn
    intro z hz
    rw [← dist_eq_norm, hi.dist_eq]
    exact hdisp (S n) (b n) (hb n) hn z hz
  exact tendsto_tameDensity_integral_difference K incl normalize hO incl.contMDiff hNormalize
    hImage hLeft hNeg hPos (fun n ↦ (S n).tube.map (b n)) centre
    (Eventually.of_forall hSmooth) (Eventually.of_forall hCentre)
    (Eventually.of_forall fun n ↦ framedSection_physicalLongitudinal_memLp_two
      (S n) hδ (b n) (hb n) (hSmooth n) (hCentreLp n))
    (Eventually.of_forall hCentreLp) hcompact hdisplacement hbase
    (tendsto_integrated_velocity_error_zero A hδ centre S b hb hSmooth hCentre hSmall)

/-- The actual smooth embedding supplies its own normalization.  There is
no additional retraction hypothesis on the selected correction family. -/
theorem framed_tameEnergy_difference_tendsto_of_exactEnds [I.Boundaryless]
    (A : FixedCoefficients incl F) (hδ : 0 < δ) (hi : Isometry incl)
    (hNeg : K.ExactOnStripData Pminus (Iic 0))
    (hPos : K.ExactOnStripData Pplus (Ici 1))
    (centre : ℕ → C(Square, M))
    (S : ∀ n, FramedSectionAt K δ lower upper lowerBrane upperBrane
      input output A (centre n))
    (b : ∀ n, StripW1p δ (S n).planes 4)
    (hb : ∀ n, b n ∈ (S n).tube.region)
    (hSmooth : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap ((S n).tube.map (b n))) closedStrip)
    (hCentre : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (centre n)) closedStrip)
    (hCentreLp : ∀ n, MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)) 2 ν)
    (hbase : ∃ B ≥ 0, ∀ᶠ n in atTop,
      (∫ z, ‖fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)‖ ^ 2 ∂ν) ≤ B)
    (hSmall : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ z, tameDensity K ((S n).tube.map (b n)) z ∂ν) -
      (∫ z, tameDensity K (centre n) z ∂ν)) atTop (𝓝 0) := by
  let _ : Nonempty M := ⟨centre 0 (chordStart, chordStart)⟩
  obtain ⟨O, hO, hImage, _, normalize, hNormalize, hLeft⟩ :=
    incl.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  exact framed_tameEnergy_difference_tendsto A hδ hi normalize hO hNormalize hImage hLeft
    hNeg hPos centre S b hb hSmooth hCentre hCentreLp hbase hSmall

/-- For the original restored zeros, the corrected term is exactly the
original continuation energy density.  The reference remains the
off-shell tame density of the same original preglue. -/
theorem framed_continuationEnergy_sub_tameEnergy_tendsto [I.Boundaryless]
    (A : FixedCoefficients incl F) (hδ : 0 < δ) (hi : Isometry incl)
    (hNeg : K.ExactOnStripData Pminus (Iic 0))
    (hPos : K.ExactOnStripData Pplus (Ici 1))
    (centre : ℕ → C(Square, M))
    (S : ∀ n, FramedSectionAt K δ lower upper lowerBrane upperBrane
      input output A (centre n))
    (b : ∀ n, StripW1p δ (S n).planes 4)
    (hb : ∀ n, b n ∈ (S n).tube.region)
    (hSmooth : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap ((S n).tube.map (b n))) closedStrip)
    (hEquation : ∀ n, ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap ((S n).tube.map (b n))) z (1, 0) +
        K.complexStructure.tangentEndomorphism (z, stripMap ((S n).tube.map (b n)) z)
          (continuationTimeDerivative K ((S n).tube.map (b n)) z) = 0)
    (hCentre : ∀ n, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (centre n)) closedStrip)
    (hCentreLp : ∀ n, MemLp (fun z ↦ fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)) 2 ν)
    (hbase : ∃ B ≥ 0, ∀ᶠ n in atTop,
      (∫ z, ‖fderiv ℝ (incl ∘ stripMap (centre n)) z (1, 0)‖ ^ 2 ∂ν) ≤ B)
    (hSmall : Tendsto (fun n ↦ ‖b n‖) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (∫ z, continuationDensity K ((S n).tube.map (b n)) z ∂ν) -
      (∫ z, tameDensity K (centre n) z ∂ν)) atTop (𝓝 0) := by
  have ht := framed_tameEnergy_difference_tendsto_of_exactEnds A hδ hi hNeg hPos
    centre S b hb hSmooth hCentre hCentreLp hbase hSmall
  apply ht.congr'
  exact Eventually.of_forall fun n ↦ congrArg
    (fun e : ℝ ↦ e - ∫ z, tameDensity K (centre n) z ∂ν)
    (integral_congr_ae (by
      filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
      exact (continuationDensity_eq_tameDensity K ((S n).tube.map (b n)) z (hEquation n z hz)).symm))

end JainFirst.Unconditional.ContinuationEnergyConvergence
