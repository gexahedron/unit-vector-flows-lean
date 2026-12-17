module

public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.MovingGlobalGradient
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonInterfaces

/-! Apply the full closed-strip estimate to every fixed member of the
actual selected cylindrical comparison, in either original direction. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationCentralSmallEnergy

open ContinuationEndWindowPassage Extraction.SmallEnergy StripCompactness Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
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

theorem selected_cylindrical_continuation_gradient
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (a_cyl : Dart E → Vec3) (A : StripData form)
    (forward : Bool) (K : Family G φ edge hRef upper hUpper hR W s a_cyl A forward)
    (b : HilbertParameters) :
    ∃ δ > 0, ∃ C ≥ 0, ∀
      {input : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
        (upperBrane edge hR s).support}
      {output : HamiltonianChord A
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
        (upperBrane edge hR s).support}
      (u : ContinuationStrip (K.family.data b)
        (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
        (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
      ∀ ⦃z : ℝ × ℝ⦄ ⦃r : ℝ⦄, z ∈ closedStrip → 0 < r → r ≤ 1 / 4 →
      r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity (K.family.data b) u.map p < δ →
      r ^ 2 * ‖fderivWithin ℝ (ι ∘ stripMap u.map) closedStrip z‖ ^ 2 ≤
        C * (r ^ 2 + ∫ p in ball z r ∩ closedStrip, continuationDensity (K.family.data b) u.map p) := by
  let hf : SmoothTwoForm.IsNondegenerate form :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let P := originalHeightData hRef upper hUpper a_cyl (∅,false)
  let Q := compactSupport edge (originalMovedLower G hRef upper hUpper a_cyl)
  let L₀ := lowerBrane G φ edge P (contDiff_cylindricalTestProfile W.H (W.C+1))
  let L₁ := lowerBrane G φ edge P (contDiff_cylindricalTestProfile W.H (-W.C-2))
  let U := upperBrane edge hR s
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : L₁.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : U.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold L₁.model ∞ L₁.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold U.model ∞ U.carrier := upperBrane_isManifold edge hR s
  have hLo₀ : hf.IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge P _
  have hLo₁ : hf.IsLagrangianEmbedding L₁.model L₁.embedding := lowerBrane_isLagrangian G φ edge P _
  have hUp : hf.IsLagrangianEmbedding U.model U.embedding := upperBrane_isLagrangian edge hR s
  have hcl₀ : IsClosed (range L₀.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile W.H (W.C+1))).isClosedMap.isClosed_range
  have hcl₁ : IsClosed (range L₁.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile W.H (-W.C-2))).isClosedMap.isClosed_range
  have hclU : IsClosed (range U.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRange₀ : range L₀.embedding = cobordismFixedBoundaryLower W.outgoingProfile Q := by
    rw [show range L₀.embedding = L₀.support from rfl, lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a_cyl (∅,false)]
    rfl
  have hrLo : (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅,false))
      (contDiff_cylindricalTestProfile W.H (W.C+1))).support = range L₀.embedding := rfl
  have hrLi : (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅,false))
      (contDiff_cylindricalTestProfile W.H (-W.C-2))).support = range L₁.embedding := rfl
  let B := cylindricalCompactPerturbationRegion edge W
  have hB : IsCompact B := isCompact_cylindricalCompactPerturbationRegion edge W
  have hι : ContMDiff _ _ 1 ι := (ι).contMDiff.of_le (by simp)
  obtain ⟨δ₀,hδ₀,C₀,hC₀,hG₀⟩ := exists_localGradientEstimate (P := A)
    hf hι (ι).isEmbedding hLo₀ hUp hcl₀ hclU hB
  obtain ⟨δ₁,hδ₁,C₁,hC₁,hG₁⟩ := exists_localGradientEstimate (P := A)
    hf hι (ι).isEmbedding hLo₁ hUp hcl₁ hclU hB
  have hL (r : ChordInterval) : movingLowerTrack G edge hRef upper hUpper W a_cyl forward r =
      cobordismFixedBoundaryLower (movingProfile W forward r) Q := rfl
  cases forward with
  | true =>
    obtain ⟨δ,hδ,C,hC,h⟩ := exists_original_moving_global_gradient W true hf
      (K.family.data b) hLo₀ hUp hcl₀ hclU hRange₀ hB
      (K.family.exact_negative b) (K.family.exact_positive b)
      hδ₀ hδ₁ hC₀ hC₁ hG₀ hG₁
      (fun r hr ↦ by simpa only [hL, ite_true, hrLo, hrLi] using
        K.lower_negative_collar (stripParameter r) (Or.inr ⟨r,hr,rfl⟩))
      (fun r hr ↦ by simpa only [hL, ite_true, hrLo, hrLi] using
        K.lower_positive_collar (stripParameter r) (Or.inr ⟨r,hr,rfl⟩))
    refine ⟨δ,hδ,C,hC,?_⟩
    intro input output u z r hz hr hr4 hE
    exact h u (fun q _ ↦ K.uniform_confinement b u _) hz hr hr4 hE
  | false =>
    obtain ⟨δ,hδ,C,hC,h⟩ := exists_original_moving_global_gradient W false hf
      (K.family.data b) hLo₀ hUp hcl₀ hclU hRange₀ hB
      (K.family.exact_negative b) (K.family.exact_positive b)
      hδ₁ hδ₀ hC₁ hC₀ hG₁ hG₀
      (fun r hr ↦ by simpa only [hL, Bool.false_eq_true, ite_false, hrLo, hrLi] using
        K.lower_negative_collar (stripParameter r) (Or.inr ⟨r,hr,rfl⟩))
      (fun r hr ↦ by simpa only [hL, Bool.false_eq_true, ite_false, hrLo, hrLi] using
        K.lower_positive_collar (stripParameter r) (Or.inr ⟨r,hr,rfl⟩))
    refine ⟨δ,hδ,C,hC,?_⟩
    intro input output u z r hz hr hr4 hE
    exact h u (fun q _ ↦ K.uniform_confinement b u _) hz hr hr4 hE

end JainFirst.Unconditional.ContinuationCentralSmallEnergy

/-- info: 'JainFirst.Unconditional.ContinuationCentralSmallEnergy.selected_cylindrical_continuation_gradient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationCentralSmallEnergy.selected_cylindrical_continuation_gradient
