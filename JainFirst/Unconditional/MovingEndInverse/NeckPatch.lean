module
public import JainFirst.Unconditional.MovingEndInverse.Location
public import JainFirst.Unconditional.MovingEndInverse.Slope
public import JainFirst.Unconditional.CompactCompositionInverse.Derivative
public import JainFirst.Unconditional.MovingEndInverse.Distances
public import JainFirst.Unconditional.MovingCompositionInverse.Bound
public import JainFirst.Unconditional.MovingEndInverse.NeckCompare
public import JainFirst.Unconditional.MovingEndInverse.Triplet
public import JainFirst.Unconditional.MovingEndInverse.NeckInverse
public import JainFirst.Unconditional.CompactCompositionInverse.Patches
public import JainFirst.Native.StripAnalysis.JetOperatorCore
import all JainFirst.Native.StripAnalysis.StripSourceTranslation

public import JainFirst.Pairwise.NativeContinuationPreglueReadoutActualCollars
public import JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
public import JainFirst.Floer.V4.PairExistence.SpatialTubeHamiltonianLocalIntertwining
import all JainFirst.Pairwise.NativeSelectedContinuationReadoutGeometricJet
import all JainFirst.Floer.V4.PairExistence.SpatialStripClassicalEquation
import all JainFirst.Native.BlockF2ClosedCore

public import JainFirst.Unconditional.CompactCompositionInverse.Uniform
public import JainFirst.Unconditional.CompactCompositionInverse.Translation
public import JainFirst.Unconditional.CompactCompositionInverse.Frozen
import all JainFirst.Unconditional.CompactCompositionInverse.Frozen
public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation
import all JainFirst.Pairwise.HamiltonianImageContinuationWeightedChain
import all JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Attach the stationary model to the moving centre, including both boundary trace maps. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationData
open JainFirst.Unconditional.ContinuationEndJets
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Pairwise.NativeSelectedContinuationRegularity
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds stripFibreJetField)

open JainFirst.Pairwise.NativeRelativeContinuation
open JainFirst.Unconditional.CompactCompositionError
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

variable {E Amb F X H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}

local instance endNeckPatchFibreProper : ProperSpace E :=
  FiniteDimensional.proper ℝ E

local instance endNeckPatchJetFProper : ProperSpace (F × (Point →L[ℝ] F)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] F) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (F × (Point →L[ℝ] F))

local instance endNeckPatchJetXProper : ProperSpace (X × (Point →L[ℝ] X)) := by
  let _ : FiniteDimensional ℝ (Point →L[ℝ] X) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ (X × (Point →L[ℝ] X))


variable {P Q : Bool → ℝ → Submodule ℝ E}
  {S : SpatialStripTube I (M := M) δ P}
  {U : SpatialStripTube I (M := M) δ Q}
  {x : StripW1p δ P 4} {y : StripW1p δ Q 4}


open JainFirst.Native.StripAnalysis
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Symbol" => Lp ((E × E × E) →L[ℝ] E) ∞ ν
local notation "Endo" => (E →L[ℝ] E)
local notation "Δ" R:max i:max => ((![R,0,-R] : Fin 3 → ℝ) i)
variable {K D : ContinuationData form} {lo hi lower upper : ChordInterval → Set M}
  {l h lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output i₀ o₀ : C(ChordInterval, M)} {v : ContinuationStrip K lo hi i₀ o₀}


open JainFirst.Native.Slice.Block (stripOpen_ae)


open JainFirst.Unconditional.MovingCompositionInverse
open JainFirst.Unconditional.CompactCompositionInverse
open JainFirst.Native.Slice.Block

namespace BreakingNeck

local notation "S₀" => Floer.closedStrip
local notation "Triple" => (E × E × E)

variable [BoundarylessManifold I M] {P₀ : StripData form} {L₀ L₁ : Set M}
  {g : HamiltonianChord P₀ L₀ L₁}
  {A : FixedCoefficients incl F} {Y : ℝ → C(ChordInterval × ChordInterval,M)}
  (U : ∀ R, FramedSectionAt D δ lower upper lowerBrane upperBrane input output A (Y R))
  (side : Bool) (N : NeckChart P₀ g)

local notation "Ω" T:max => domain side T

theorem stationary_patch
    (hω : form.IsSymplectic)
    (L H : BraneData I M) [L.model.Boundaryless] [H.model.Boundaryless]
    (hl : hω.isNondegenerate.IsLagrangianEmbedding L.model L.embedding)
    (hu : hω.isNondegenerate.IsLagrangianEmbedding H.model H.embedding)
    (hl' : L.support = L₀) (hu' : H.support = L₁)
    {gap : ℝ} (hδ : 0 ≤ δ) (hg : δ < gap)
    (hSpec : EndSpectralRealization P₀ L H (fun _ x ↦ x) g gap)
    (hv : vertical A) (hs : small U side N) (he : stationaryData D P₀ side)
    (hb : ∀ᶠ R in atTop, ∀ s, (s,0) ∈ domain side R →
      lower (stripParameter s) = L.support ∧ upper (stripParameter s) = H.support ∧
      lowerBrane (stripParameter s) = L ∧ upperBrane (stripParameter s) = H) :
    ∃ B : EndPatch E (fun R ↦ (U R).planes) (fun R ↦ (U R).stateSymbol) side δ 1,
      (stripJetOperator 0 B.X 4 B.A).IsInvertible := by
  obtain ⟨M₀,hm,hds,hI⟩ :=
    N.signed_stationary hω L H hl hu hl' hu' ((abs_breakingSlope side hδ).trans_lt hg) hSpec
  obtain ⟨B,hB,hcontrol⟩ := control U side N hs hv
  let c := breakingCenter side
  let b := fun R (z : Point) ↦ N.fromModel (U R).tube (z+(c R,0))
  let a := fun R (z : Point) ↦ N.toModel (U R).tube (z+(c R,0))
  refine ⟨⟨N.planes,_,hds,b,a,B,B,B,B,hB,hB,hB,hB,?_,
    compare U side N hδ hv hs he M₀ hm⟩,hI⟩
  filter_upwards [hcontrol,hs 1 zero_lt_one,hb] with R hc h hR
  let S := U R
  have hmap : MapsTo (fun z : Point ↦ z+(c R,0))
      (spatialSpliceFramePatch R 1 ∩ S₀) ((Ω R) ∩ S₀) := by
    intro z hz
    refine ⟨shift_mem hz.1,?_⟩
    change (z+(c R,0)).2 ∈ Icc (0:ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hz.2
  have htrace (r : ℝ) (hz : (r,0) ∈ spatialSpliceFramePatch R 1) :
      (MapsTo (b R (r,0)) (N.planes false r) (S.planes false (r+c R)) ∧
        MapsTo (a R (r,0)) (S.planes false (r+c R)) (N.planes false r)) ∧
      (MapsTo (b R (r,1)) (N.planes true r) (S.planes true (r+c R)) ∧
        MapsTo (a R (r,1)) (S.planes true (r+c R)) (N.planes true r)) := by
    have hz₀ : (r+c R,(0:ℝ)) ∈ (Ω R) ∩ S₀ := by
      have hh := hmap (x := (r,0)) ⟨hz,show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩⟩
      simpa only [Prod.mk_add_mk,add_zero] using hh
    have hz₁ : (r+c R,(1:ℝ)) ∈ (Ω R) ∩ S₀ := by
      have hh := hmap (x := (r,1)) ⟨hz,show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩⟩
      simpa only [Prod.mk_add_mk,add_zero] using hh
    obtain ⟨h₀,h₁,h₀',h₁'⟩ := hR _ hz₀.1
    have low : stripMap (S.tube.map 0) (r+c R,0) ∈ L.support := by
      rw [← h₀]
      change S.tube.map 0 (stripParameter _,chordParameter 0) ∈ _
      rw [show chordParameter (0 : ℝ) = chordStart from projIcc_of_mem zero_le_one chordStart.property]
      exact (S.full_sides _ S.tube.zero_mem_region _).1
    have high : stripMap (S.tube.map 0) (r+c R,1) ∈ H.support := by
      rw [← h₁]
      change S.tube.map 0 (stripParameter _,chordParameter 1) ∈ _
      rw [show chordParameter (1 : ℝ) = chordFinish from projIcc_of_mem zero_le_one chordFinish.property]
      exact (S.full_sides _ S.tube.zero_mem_region _).2
    have hlow := N.trace S.tube hz₀.2 L hl.isSmoothEmbedding N.low
      (by rw [hl']; exact N.lower) (S.planes false (r+c R)) low
      (by rw [← h₀']; exact S.lower_tangent 0 S.tube.zero_mem_core _) (h _ hz₀).1
    have hhigh := N.trace S.tube hz₁.2 H hu.isSmoothEmbedding N.high
      (by rw [hu']; exact N.upper) (S.planes true (r+c R)) high
      (by rw [← h₁']; exact S.upper_tangent 0 S.tube.zero_mem_core _) (h _ hz₁).1
    simpa only [b,a,Prod.mk_add_mk,add_zero,NeckChart.planes,Bool.false_eq_true,ite_true,ite_false,S] using And.intro hlow hhigh
  refine ⟨hc.2.1.comp (contDiff_id.add contDiff_const).contDiffOn hmap,
    hc.1.comp (contDiff_id.add contDiff_const).contDiffOn hmap,
    fun r ↦ ⟨fun hz ↦ (htrace r hz).1.1,fun hz ↦ (htrace r hz).2.1⟩,
    fun r ↦ ⟨fun hz ↦ (htrace r hz).1.2,fun hz ↦ (htrace r hz).2.2⟩,?_,?_⟩
  · intro z hz x
    exact (N.invertible S.tube (hmap hz).2 (h _ (hmap hz)).1).inverse_apply_self x
  · intro z hz
    have ho : z+(c R,0) ∈ Floer.openStrip := by
      change (z+(c R,0)).2 ∈ Ioo (0:ℝ) 1
      rw [Prod.snd_add,add_zero]
      exact hz.2
    have hw := hc.2.2 _ ⟨shift_mem hz.1,ho⟩
    unfold b a
    rw [fderiv_comp_add_right,fderiv_comp_add_right]
    exact ⟨hw.2.2.1,hw.2.2.2.1,hw.1,hw.2.1⟩

end BreakingNeck

end JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft
