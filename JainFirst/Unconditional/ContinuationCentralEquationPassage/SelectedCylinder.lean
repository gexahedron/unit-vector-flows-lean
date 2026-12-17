module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingSelectedGradient
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.MovingGraphData
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.PaperInterface
public import JainFirst.Unconditional.CrossBlock.Compactness.Cylinder
import all JainFirst.StripCompactnessRescaling
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces

/-! Paper acceptance for central limits of each actual selected cylindrical
continuation member, in either original direction, on its exact moving tracks. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralEquationPassage

open ContinuationCentralSmallEnergy ContinuationEndWindowPassage Extraction.SmallEnergy StripCompactness Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationData
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "ι" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "form" => (NativeCylindricalEdgeFirst.edgeForm RD)

theorem selected_cylindrical_central_limits
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (a_cyl : Dart E → Vec3) (A : StripData form)
    (forward : Bool) (K : Family G φ edge hRef upper hUpper hR W s a_cyl A forward)
    (b : HilbertParameters) :
    ∃ δ > 0, ∀
      {input : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
        (upperBrane edge hR s).support}
      {output : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
        (upperBrane edge hR s).support}
      (u : ℕ → ContinuationStrip (K.family.data b)
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val)
      (Z : Finset ℂ),
      (∀ z ∈ complexStrip \ (Z : Set ℂ), ∃ r > 0, ∀ᶠ n in atTop,
        (∫ q in relativeContinuationDisk z r, continuationDensity (K.family.data b) (u n).map q)
          < δ) → CentralContinuationLimits u Z := by
  let hf : SmoothTwoForm.IsNondegenerate form :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let P := originalHeightData hRef upper hUpper a_cyl (∅,false)
  let Q := compactSupport edge (originalMovedLower G hRef upper hUpper a_cyl)
  let L₀ := lowerBrane G φ edge P (contDiff_cylindricalTestProfile W.H (W.C+1))
  let U := upperBrane edge hR s
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : U.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold U.model ∞ U.carrier := upperBrane_isManifold edge hR s
  have hLo₀ : hf.IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge P _
  have hUp : hf.IsLagrangianEmbedding U.model U.embedding := upperBrane_isLagrangian edge hR s
  have hcl₀ : IsClosed (range L₀.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile W.H (W.C+1))).isClosedMap.isClosed_range
  have hclU : IsClosed (range U.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRange₀ : range L₀.embedding = cobordismFixedBoundaryLower W.outgoingProfile Q := by
    rw [show range L₀.embedding = L₀.support from rfl, lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a_cyl (∅,false)]
    rfl
  let B := cylindricalCompactPerturbationRegion edge W
  have hB : IsCompact B := isCompact_cylindricalCompactPerturbationRegion edge W
  have hι : ContMDiff _ _ 1 ι := (ι).contMDiff.of_le (by simp)
  have hcL (c : ChordInterval) :
      IsClosed (movingLowerTrack G edge hRef upper hUpper W a_cyl forward c) := by
    change IsClosed (cobordismFixedBoundaryLower (movingProfile W forward c) Q)
    exact moving_lower_track_isClosed W forward (by rw [← hRange₀]; exact hcl₀) c
  have hcU : IsClosed (upperBrane edge hR s).support := hclU
  obtain ⟨δ,hδ,C,hC,hEst⟩ :=
    selected_cylindrical_continuation_gradient G φ edge hRef upper hUpper hR W s a_cyl A forward K b
  refine ⟨δ / 2,half_pos hδ,?_⟩
  intro input output u Z hEn
  have hConf (n : ℕ) : MapsTo (stripMap (u n).map) Floer.closedStrip B :=
    fun _ _ ↦ K.uniform_confinement b (u n) _
  refine central_continuation_limits_of_windows hf
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD) hι
    hB hcL (fun _ ↦ hcU) hδ hC u hConf
    (fun n {z r} hz hr hr4 hE ↦ by
      simpa only [relativeBall] using hEst (u n) hz hr hr4 hE) ?_ Z hEn
  intro w v V A' hV hA hVA hConf' hvK hv hval hgrad
  exact native_moving_window_smooth_and_jets W forward hf (K.family.data b)
    hLo₀ hUp hcl₀ hclU hRange₀ w hB hConf'
    hV hA (inter_subset_right.trans hVA) hv hvK hval hgrad

end JainFirst.Unconditional.ContinuationCentralEquationPassage

/-- info: 'JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_central_limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralEquationPassage.selected_cylindrical_central_limits
