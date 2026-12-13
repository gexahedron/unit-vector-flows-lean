module

public import JainFirst.Unconditional.MovingCompositionInverse.Point
public import JainFirst.Unconditional.CompactCompositionInverse.Parameter
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative

/-! On a translated exterior window the fixed member and its relative shift
are evaluated on the same compact set of features. Control the state
derivative of their physical difference uniformly there. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.MovingCompositionInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError JainFirst.Native.StripAnalysis
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxRecDepth 4096
set_option synthInstance.maxSize 1200
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E Amb F H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance translatedVariationFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance translatedVariationJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))


open JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Pairwise.NativeRelativeContinuationSection.Coefficients
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Pairwise.NativeSelectedContinuationSection

local notation "Jet" => F × (Point →L[ℝ] F)
local notation "S₀" => Floer.closedStrip

variable {D₀ : ContinuationData form} {Pminus Pplus : StripData form}
  {O Kfamily : Set M}
  (family : AdmissibleContinuationFamily D₀ Pminus Pplus O Kfamily)

theorem clip_two (a : HilbertParameters) (z : Point) :
    AgreesAt (family.data a) (family.data a) (continuationBoundedLength 2 z.1,z.2) z := by
  have hn := family.exact_negative a
  have hp := family.exact_positive a
  have h (x : M) := (family.data a).coefficients_at_boundedLength (by norm_num : (0 : ℝ) ≤ 2)
    (P := Pminus) (Q := Pplus)
    ⟨fun s hs ↦ hn.hamiltonian s (show s ≤ 0 from (show s ≤ -(2 : ℝ) from hs).trans (by norm_num)),
      fun s hs ↦ hn.complexStructure s (show s ≤ 0 from (show s ≤ -(2 : ℝ) from hs).trans (by norm_num))⟩
    ⟨fun s hs ↦ hp.hamiltonian s (show 1 ≤ s from (show (1 : ℝ) ≤ 2 by norm_num).trans hs),
      fun s hs ↦ hp.complexStructure s (show 1 ≤ s from (show (1 : ℝ) ≤ 2 by norm_num).trans hs)⟩ z x
  exact ⟨fun x ↦ (h x).1,fun x ↦ (h x).2⟩

theorem member_variation [Nonempty M] [SecondCountableTopology M] (hω : form.IsNondegenerate) (A : FixedCoefficients incl F)
    (hAct : ∀ f ∈ A.featureSet, A.readout (f,0) ∈ range ⇑incl)
    (clock : F → Point) (hclock : ContDiff ℝ ∞ clock)
    (a c : HilbertParameters)
    {lower upper : ℝ → ChordInterval → Set M}
    {lowerBrane upperBrane : ℝ → ChordInterval → BraneData I M}
    {input output : C(ChordInterval, M)}
    (D B : ℝ → ContinuationData form) (U : ℝ → C(Square,M))
    (W : ∀ R, FramedSectionAt (D R) δ (lower R) (upper R) (lowerBrane R) (upperBrane R)
      input output A (U R))
    (Ω : ℝ → Set Point)
    (hData : ∀ᶠ T in atTop, ∀ z ∈ Ω T ∩ Floer.openStrip,
      let q := clock (stripMap (W T).features z)
      AgreesAt (family.data (shiftedParameter a T c)) (D T) q z ∧
        AgreesAt (family.data a) (B T) q z) :
    ∀ ε > (0 : ℝ), ∀ᶠ T in atTop, ∀ z ∈ Ω T ∩ Floer.openStrip,
      ‖fderiv ℝ ((W T).tube.continuationZerothResidualInFrame (D T) z) 0 -
        fderiv ℝ ((W T).tube.continuationZerothResidualInFrame (B T) z) 0‖ ≤ ε := by
  let q := A.readout
  have hq : ContDiff ℝ ∞ q := A.readout_smooth
  obtain ⟨Oa,hOa,hiO,_,ρ,hρ,hleft⟩ := incl.exists_contMDiffOn_retraction isOpen_univ
    (subset_univ _)
  let H₀ := parameterZeroth q clock (parameterAmbientStructure incl ρ family.data)
    (parameterAmbientHamiltonian incl ρ family.data)
  have hJ := contDiffOn_parameterAmbientStructure incl ρ family.data hOa incl.contMDiff hρ (by
    simp only [family.sameComplexStructure]
    exact D₀.complexStructure.contMDiff_tangentEndomorphism.comp
      (contMDiff_fst.snd.prodMk contMDiff_snd))
  have hXH := contDiffOn_parameterAmbientHamiltonian incl ρ family.data hω incl.contMDiff hρ
    family.jointSmooth_hamiltonian
  have hH := (contDiffOn_parameterCoefficients q clock hq hclock hJ hXH).2
  have hHa (k : HilbertParameters) (b : Jet) (hb : b ∈ A.backgroundSet) :
      ContDiffAt ℝ ∞ H₀ (k,b,0) := by
    rw [A.backgroundSet_eq] at hb
    have hu : (b,(0 : E)) ∈ domain q Oa :=
      ⟨A.readout_injective b.1 hb.1,hiO (hAct b.1 hb.1)⟩
    exact hH.contDiffAt ((isOpen_univ.prod (isOpen_domain q hq hOa)).mem_nhds
      (show (k,b,(0 : E)) ∈ univ ×ˢ domain q Oa from ⟨mem_univ _,hu⟩))
  let p (r : ℝ) := a + r • c
  have hP : Continuous p := continuous_const.add (continuous_id.smul continuous_const)
  intro ε hε
  filter_upwards [vertical_limit A.backgroundSet_compact H₀ p hP hHa
    tendsto_relativeScale_zero ε hε,hData] with T ht hD
  intro z hz
  let L := W T
  have hc : z ∈ S₀ := Ioo_subset_Icc_self hz.2
  let χ := stripMap L.features
  have hr (w : Point) (hw : w ∈ S₀) (x : E) (hx : x ∈ ball (0 : E) L.tube.radius) :
      q (χ w,x) = incl (L.tube.tube (w,x)) := L.readout_tube w hw x (by rwa [← L.tube_radius])
  have read (k : HilbertParameters) (K : ContinuationData form)
      (h : AgreesAt (family.data k) K (clock (χ z)) z) :
      fderiv ℝ (L.tube.continuationZerothResidualInFrame K z) 0 =
        fderiv ℝ (fun x ↦ H₀ (k,L.background z,x)) 0 := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [ball_mem_nhds (0 : E) L.tube.radius_pos] with x hx
    have hI : Injective (vertical q (χ z,x)) :=
      A.readout_injective_ball _ (L.features_mem _) x (by rwa [← L.tube_radius])
    rw [L.background_eq z hc]
    exact (exact_point_readout q clock L.tube incl ρ hOa incl.contMDiff hρ
      (fun y _ ↦ hiO (mem_range_self y)) hleft family.data χ L.features_smooth hq K
      hr k (fun y ↦ ⟨h.1 y,h.2 y⟩) hz.2 hx hI).2.symm
  have hz' := hD z hz
  have hzero : p 0 = a := by simp [p]
  rw [read _ _ hz'.1,read _ _ hz'.2]
  have he := ht _ (L.background_mem z)
  rw [hzero] at he
  exact he

end JainFirst.Unconditional.MovingCompositionInverse
