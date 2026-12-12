module

public import JainFirst.Pairwise.NativePrescribedTransportFrameGauge
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianIntertwining
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.V4.PairExistence.SpatialTubeShiftedHamiltonian
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all JainFirst.Floer.StripDomain
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The actual Hamiltonian jet for a prescribed transport frame

The original certified transport determines the physical ambient frame.
The production tube constructor is applied to that exact frame, retaining
its zero-frame identity, both full branes and both end maps.  No equality
between independently chosen nonlinear tubes is asserted.

For the original autonomous datum, the actual continuation equation makes
the two central residuals zero.  The production geometric first-jet
identity then gives both directions of the exact full Hamiltonian gauge,
including the Hamiltonian derivative term.  The bounded completed maps
are the same maps already constructed from the original C and Tu.

This is a source-only construction.  Identifying a separately prescribed
nonlinear tube, a neck-dependent alignment, or a completed coefficient
chosen elsewhere remains a separate attachment.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.NativeRelativeContinuationSection
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "R²" => (EuclideanSpace ℝ (Fin 2))
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

local instance prescribedHamiltonianGaugeFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) :=
  ⟨by norm_num⟩

section Residual

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

/-- At the original autonomous solution, the full Hamiltonian residual
vanishes in any actual tube whose zero map is that solution. -/
private theorem shiftedPairResidual_zero_of_autonomousStrip
    (T : SpatialStripTube I (M := M) δ planes)
    {A : StripData form} {K : ContinuationData form}
    {L₀ L₁ : Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (hK : K = ContinuationData.ofStripData A) (hmap : T.map 0 = u.map)
    {z : Point} (hz : z ∈ Floer.openStrip) :
    T.shiftedPairResidual (fun _ : Point ↦ (0 : E)) A z 0 = 0 := by
  have hZero := T.continuationZerothResidualInFrame_eq_zero_of_strip K u hmap hz
  rw [hK] at hZero
  have hPair :
      T.continuationZerothResidualInFrame (ContinuationData.ofStripData A) z 0 =
        T.pairZerothResidualInFrame A z 0 := by
    simp only [SpatialStripTube.continuationZerothResidualInFrame,
      SpatialStripTube.pairZerothResidualInFrame, ContinuationData.ofStripData,
      ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
      ContMDiffAlmostComplexStructureFamily.comp,
      ContMDiffAlmostComplexStructureFamily.ofContMDiff,
      ContMDiffSection.coeFn_mk, ContMDiffMap.coeFn_mk]
  have hPairZero : T.pairZerothResidualInFrame A z 0 = 0 :=
    hPair.symm.trans hZero
  simpa only [SpatialStripTube.shiftedPairResidual, fderivWithin_const_apply,
    zero_apply, _root_.map_zero, zero_add] using hPairZero

end Residual

section ZeroFrames

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {m : C(Square, M)} {δ : ℝ}
  {planes planes' : Bool → ℝ → Submodule ℝ E}

omit [IsManifold I ∞ M] in
/-- The Gram field is the actual zero-frame composition; the inputs are
the concrete zero-frame certificates, not an intertwining assumption. -/
private theorem ambientFrameChange_eq_zeroTubeFrames
    (F G : CobordismFixedBoundaryAmbientFrame i m)
    (T : SpatialStripTube I (M := M) δ planes)
    (T' : SpatialStripTube I (M := M) δ planes')
    (hF : ∀ w v (h0 : (0 : E) ∈ ball 0 T.radius),
      ((T.tube_frame w 0 h0).symm v : E) =
        (F.frame (stripParameter w.1, chordParameter w.2) v : E))
    (hG : ∀ w v (h0 : (0 : E) ∈ ball 0 T'.radius),
      ((T'.tube_frame w 0 h0).symm v : E) =
        (G.frame (stripParameter w.1, chordParameter w.2) v : E))
    (z : Point) (h0 : (0 : E) ∈ ball 0 T.radius)
    (h0' : (0 : E) ∈ ball 0 T'.radius) :
    ambientFrameChange F G z =
      (T'.tube_frame z 0 h0' : E ≃L[ℝ] E).toContinuousLinearMap.comp
        (T.tube_frame z 0 h0 : E ≃L[ℝ] E).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  rw [ambientFrameChange_apply]
  apply (G.frame (stripParameter z.1, chordParameter z.2)).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  change (F.frame (stripParameter z.1, chordParameter z.2) v : E) =
    (G.frame (stripParameter z.1, chordParameter z.2)
      (T'.tube_frame z 0 h0' ((T.tube_frame z 0 h0).symm v)) : E)
  exact (hF z v h0).symm.trans (by
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      hG z (T'.tube_frame z 0 h0' ((T.tube_frame z 0 h0).symm v)) h0')

end ZeroFrames

section Prescribed

variable {D : Type} [Fintype D]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {j₀ : SmoothEmbedding I₀ (sphereProductModel D) ∞ N₀ (D → UnitSphere)}
  {j₁ : SmoothEmbedding I₁ (sphereProductModel D) ∞ N₁ (D → UnitSphere)}
  {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {input output : C(ChordInterval, D → UnitSphere)}
  {u : ContinuationStrip K (fun _ ↦ range j₀) (fun _ ↦ range j₁) input output}
  {δ R : ℝ}

/-- Construct one spatial tube from the literal prescribed Tu frame and
derive both exact Hamiltonian jet identities with the original retained C.
All completed maps keep the original δ and the complete raw first jet.
The Hamiltonian is arbitrary; only the actual full-datum identity hK is
used to read the original autonomous solution equation. -/
theorem exists_retained_to_prescribedTransport_hamiltonianGauge
    {A : StripData form} (hK : K = ContinuationData.ofStripData A)
    (hσ : form.IsNondegenerate)
    {A₀ : StripData form} {L₀ L₁ : Set (D → UnitSphere)}
    {γ : C(ChordInterval, D → UnitSphere)}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {coordinates : ChordFlowCoordinates A₀ L₀ L₁ γ V}
    (flow : ChordRotationFlow coordinates)
    {C : FixedSphereProductReadout j₀ j₁ u δ R}
    (g : FixedSphereProductReadoutGeometry C)
    (Tu : ∀ d, SphereStripTransport (stripSphereCoordinate (coordinates.straightC u.map) d))
    (hTu : ∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate (coordinates.straightC u.map) d) (Tu d).matrix)
    (hEnd : ContinuationStripFullEndJets u δ) (hδ : 0 ≤ δ) :
    let F := (flow.prescribedPhysicalRotationField u.map Tu).ambientFrame
    let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
    ∃ (S : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ Q)
      (forward : StripFibreMap C.planes Q) (reverse : StripFibreMap Q C.planes)
      (e : StripW1p δ C.planes 4 ≃L[ℝ] StripW1p δ Q 4)
      (t : StripLp (E := D → R²) 4 ≃L[ℝ] StripLp (E := D → R²) 4),
      S.map 0 = u.map ∧
      (∀ z v (h0 : (0 : D → R²) ∈ ball 0 S.radius),
        ((S.tube_frame z 0 h0).symm v : D → R²) =
          (F.frame (stripParameter z.1, chordParameter z.2) v : D → R²)) ∧
      (∀ b s, S.map b (chordStart, s) = output s ∧
        S.map b (chordFinish, s) = input s) ∧
      (∀ b ∈ S.region, ∀ s,
        S.map b (stripParameter s, chordStart) ∈ range j₀ ∧
        S.map b (stripParameter s, chordFinish) ∈ range j₁) ∧
      forward.toFun = ambientFrameChange g.ambientFrame F ∧
      reverse.toFun = ambientFrameChange F g.ambientFrame ∧
      e.toContinuousLinearMap = forward.sourceMap δ 4 ∧
      e.symm.toContinuousLinearMap = reverse.sourceMap δ 4 ∧
      t.toContinuousLinearMap = forward.targetMap 4 ∧
      t.symm.toContinuousLinearMap = reverse.targetMap 4 ∧
      (∀ z v, reverse.toFun z (forward.toFun z v) = v) ∧
      (∀ z v, forward.toFun z (reverse.toFun z v) = v) ∧
      (∀ v : StripW1p δ C.planes 4, (e v).val =ᵐ[μStrip] fun z ↦
        stripFibreJetField forward.toFun z (v.val z)) ∧
      (∀ f : StripLp (E := D → R²) 4, t f =ᵐ[μStrip] fun z ↦
        forward.toFun z (f z)) ∧
      (∀ z ∈ Floer.openStrip, ∀ j : (D → R²) × (D → R²) × (D → R²),
        S.shiftedPairFirstJet A (fun _ : Point ↦ (0 : D → R²)) z
            (stripFibreJetField forward.toFun z j) =
          forward.toFun z
            (C.tube.shiftedPairFirstJet A (fun _ : Point ↦ (0 : D → R²)) z j)) ∧
      (∀ z ∈ Floer.openStrip, ∀ j : (D → R²) × (D → R²) × (D → R²),
        C.tube.shiftedPairFirstJet A (fun _ : Point ↦ (0 : D → R²)) z
            (stripFibreJetField reverse.toFun z j) =
          reverse.toFun z
            (S.shiftedPairFirstJet A (fun _ : Point ↦ (0 : D → R²)) z j)) := by
  let F := (flow.prescribedPhysicalRotationField u.map Tu).ambientFrame
  let Q := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame u.atLower u.atUpper
  obtain ⟨forward, reverse, e, t, hForward, hReverse, he, heInv, ht, htInv, hJet, hValue⟩ :=
    exists_retained_to_prescribedTransport_completedEquivalences
      flow g Tu hTu hEnd hδ
  obtain ⟨S, hS, hSFrame, hSEnds, hSSides⟩ :=
    exists_cobordismFixedBoundary_nativeWeightedTube
      (cobordismFixedBoundary_sphereProductInclusion D) j₀ j₁ u.map
      F.matrix F.frame F.matrix_eq u.atLower u.atUpper u.smooth F.matrix_smooth δ hδ
  have hC0 : (0 : D → R²) ∈ ball 0 C.tube.radius := by
    simpa only [mem_ball_zero_iff, norm_zero] using C.tube.radius_pos
  have hS0 : (0 : D → R²) ∈ ball 0 S.radius := by
    simpa only [mem_ball_zero_iff, norm_zero] using S.radius_pos
  have hTube (z : Point) :
      C.tube.tube (z, 0) = S.tube (z, 0) := by
    calc
      C.tube.tube (z, 0) =
          C.tube.compactTube ((stripParameter z.1, chordParameter z.2), 0) :=
        (C.tube.compactTube_pullback z 0).symm
      _ = C.tube.map 0 (stripParameter z.1, chordParameter z.2) :=
        (C.tube.map_zero _).symm
      _ = u.map (stripParameter z.1, chordParameter z.2) :=
        congrArg (fun f ↦ f (stripParameter z.1, chordParameter z.2)) C.map_zero
      _ = S.map 0 (stripParameter z.1, chordParameter z.2) :=
        (congrArg (fun f ↦ f (stripParameter z.1, chordParameter z.2)) hS).symm
      _ = S.compactTube ((stripParameter z.1, chordParameter z.2), 0) := S.map_zero _
      _ = S.tube (z, 0) := S.compactTube_pullback z 0
  have hForwardFrame (z : Point) :
      forward.toFun z =
        (S.tube_frame z 0 hS0 : (D → R²) ≃L[ℝ] (D → R²)).toContinuousLinearMap.comp
          (C.tube.tube_frame z 0 hC0 : (D → R²) ≃L[ℝ] (D → R²)).symm.toContinuousLinearMap := by
    rw [hForward]
    exact ambientFrameChange_eq_zeroTubeFrames g.ambientFrame F C.tube S
      g.tube_frame_zero hSFrame z hC0 hS0
  have hReverseFrame (z : Point) :
      reverse.toFun z =
        (C.tube.tube_frame z 0 hC0 : (D → R²) ≃L[ℝ] (D → R²)).toContinuousLinearMap.comp
          (S.tube_frame z 0 hS0 : (D → R²) ≃L[ℝ] (D → R²)).symm.toContinuousLinearMap := by
    rw [hReverse]
    exact ambientFrameChange_eq_zeroTubeFrames F g.ambientFrame S C.tube
      hSFrame g.tube_frame_zero z hS0 hC0
  refine ⟨S, forward, reverse, e, t, hS, hSFrame, ?_, hSSides,
    hForward, hReverse, he, heInv, ht, htInv, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b s
    exact ⟨(hSEnds b s).1.trans (u.atOutput s),
      (hSEnds b s).2.trans (u.atInput s)⟩
  · intro z v
    rw [hForward, hReverse]
    exact ambientFrameChange_leftInverse g.ambientFrame F z v
  · intro z v
    rw [hForward, hReverse]
    exact ambientFrameChange_leftInverse F g.ambientFrame z v
  · simpa only [hForward] using hJet
  · simpa only [hForward] using hValue
  · intro z hz j
    have hFD : DifferentiableAt ℝ forward.toFun z :=
      ((forward.smooth z (Ioo_subset_Icc_self hz)).contDiffAt
        (stripClosed_mem_nhds hz)).differentiableAt (by simp)
    exact C.tube.shiftedPairFirstJet_intertwines S A
      (fun _ : Point ↦ (0 : D → R²)) (fun _ : Point ↦ (0 : D → R²))
      hσ contDiffOn_const contDiffOn_const
      (fun _ _ ↦ hC0) (fun _ _ ↦ hS0) (fun z _ ↦ hTube z)
      forward.toFun hz hFD (fun z _ ↦ hForwardFrame z)
      (shiftedPairResidual_zero_of_autonomousStrip C.tube u hK C.map_zero hz)
      (shiftedPairResidual_zero_of_autonomousStrip S u hK hS hz) j
  · intro z hz j
    have hFD : DifferentiableAt ℝ reverse.toFun z :=
      ((reverse.smooth z (Ioo_subset_Icc_self hz)).contDiffAt
        (stripClosed_mem_nhds hz)).differentiableAt (by simp)
    exact S.shiftedPairFirstJet_intertwines C.tube A
      (fun _ : Point ↦ (0 : D → R²)) (fun _ : Point ↦ (0 : D → R²))
      hσ contDiffOn_const contDiffOn_const
      (fun _ _ ↦ hS0) (fun _ _ ↦ hC0) (fun z _ ↦ (hTube z).symm)
      reverse.toFun hz hFD (fun z _ ↦ hReverseFrame z)
      (shiftedPairResidual_zero_of_autonomousStrip S u hK hS hz)
      (shiftedPairResidual_zero_of_autonomousStrip C.tube u hK C.map_zero hz) j

end Prescribed

end JainFirst.Unconditional.ContinuationBreakingFrames
