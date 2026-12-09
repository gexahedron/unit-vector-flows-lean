module

public import JainFirst.Unconditional.ContinuationJets.EndpointJets
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassGeneric
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.SelectedEscapingLimits

/-!
# Endpoint jets at the original paper geometries

The compact branches use the branes already stored by the original
nondegenerate end. The moving branches use the exact end slice of the same
selected family, for either continuation direction and either breaking end.
No additional brane or ambient geometry certificate is required there.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationJets

open Floer Floer.V4 JainFirst.Analysis JainFirst.NativeInterface.V2
  ContinuationBreakingFrames ContinuationBreakingPreglue
  ContinuationCentralEquationPassage ContinuationEndWindowPassage
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000

local notation "R2" => (ℝ × ℝ)

section Compact

variable {E : Type} [Fintype E]

local notation "Mₛ" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σ" => sphereProductForm (Dart E)

/-- The existing compact end's branes discharge every geometric premise
of the negative endpoint derivative upgrade. -/
theorem compact_negative_endpoint_jets_of_nondegenerateEnd
    {K : ContinuationData σ} {A P : StripData σ} {L₀ L₁ : Set Mₛ}
    (frame : NondegenerateEnd A L₀ L₁) (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (hcol : NegativeExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {input output : C(ChordInterval, Mₛ)}
    (u : ℕ → ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    {v : R2 → Mₛ} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z - (length n, (0 : ℝ)))) v atTop Floer.closedStrip) :
    ∀ p (Q : Set R2), IsCompact Q →
      Q ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt Iₛ p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt Iₛ p ∘ fun z ↦ stripMap (u n).map (z - (length n, (0 : ℝ)))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₛ p ∘ v) Floer.closedStrip) atTop Q := by
  let _ : frame.low.model.Boundaryless := frame.low_boundaryless
  let _ : frame.high.model.Boundaryless := frame.high_boundaryless
  let _ : IsManifold frame.low.model ∞ frame.low.carrier := frame.low_manifold
  let _ : IsManifold frame.high.model ∞ frame.high.carrier := frame.high_manifold
  have hr₀ : range frame.low.embedding = L₀ := frame.low_support
  have hr₁ : range frame.high.embedding = L₁ := frame.high_support
  have hc₀' : IsClosed (range frame.low.embedding) := by rwa [hr₀]
  have hc₁' : IsClosed (range frame.high.embedding) := by rwa [hr₁]
  have hcol' : NegativeExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P
      (range frame.low.embedding) (range frame.high.embedding) := by
    simpa only [hr₀, hr₁] using hcol
  exact negative_endpoint_jets (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    frame.nondegenerate.1 frame.nondegenerate.2.1 hc₀' hc₁'
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    hcol' u length hLength hv hval

/-- The existing compact end's branes discharge every geometric premise
of the positive endpoint derivative upgrade. -/
theorem compact_positive_endpoint_jets_of_nondegenerateEnd
    {K : ContinuationData σ} {A P : StripData σ} {L₀ L₁ : Set Mₛ}
    (frame : NondegenerateEnd A L₀ L₁) (hc₀ : IsClosed L₀) (hc₁ : IsClosed L₁)
    (hcol : PositiveExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P L₀ L₁)
    {input output : C(ChordInterval, Mₛ)}
    (u : ℕ → ContinuationStrip K (fun _ ↦ L₀) (fun _ ↦ L₁) input output)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    {v : R2 → Mₛ} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z + (length n, (0 : ℝ)))) v atTop Floer.closedStrip) :
    ∀ p (Q : Set R2), IsCompact Q →
      Q ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt Iₛ p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt Iₛ p ∘ fun z ↦ stripMap (u n).map (z + (length n, (0 : ℝ)))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₛ p ∘ v) Floer.closedStrip) atTop Q := by
  let _ : frame.low.model.Boundaryless := frame.low_boundaryless
  let _ : frame.high.model.Boundaryless := frame.high_boundaryless
  let _ : IsManifold frame.low.model ∞ frame.low.carrier := frame.low_manifold
  let _ : IsManifold frame.high.model ∞ frame.high.carrier := frame.high_manifold
  have hr₀ : range frame.low.embedding = L₀ := frame.low_support
  have hr₁ : range frame.high.embedding = L₁ := frame.high_support
  have hc₀' : IsClosed (range frame.low.embedding) := by rwa [hr₀]
  have hc₁' : IsClosed (range frame.high.embedding) := by rwa [hr₁]
  have hcol' : PositiveExactCollar K (fun _ ↦ L₀) (fun _ ↦ L₁) P
      (range frame.low.embedding) (range frame.high.embedding) := by
    simpa only [hr₀, hr₁] using hcol
  exact positive_endpoint_jets (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
    frame.nondegenerate.1 frame.nondegenerate.2.1 hc₀' hc₁'
    (sphereProductInclusion_isometry (Dart E)) (sphereProductInclusion_isImmersion (Dart E))
    hcol' u length hLength hv hval

end Compact

section Moving

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
  (s : Finset E) (a_cyl : Dart E → Vec3)
  (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
  (forward : Bool) (K : Family G φ edge hRef upper hUpper hR W s a_cyl A forward)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "Iₘ" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "L" => JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingLowerTrack
  G edge hRef upper hUpper W a_cyl forward
local notation "U" => JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR s)

/-- Both moving directions and both endpoint signs use the actual
selected end branes and exact coefficient ray. Their geometry and ambient
inclusion are discharged here from the original selected family. -/
theorem selected_moving_endpoint_jets_of_escape (b : HilbertParameters) (positive : Bool)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip (K.family.data b) L (fun _ ↦ U) input output)
    (a : ℕ → ℝ) (ha : Tendsto a atTop (if positive then atTop else atBot))
    {v : R2 → M} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (a n) (u n).map)) v atTop Floer.closedStrip) :
    ∀ p (Q : Set R2), IsCompact Q →
      Q ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt Iₘ p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt Iₘ p ∘ stripMap (compactStripShift (a n) (u n).map)) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ v) Floer.closedStrip) atTop Q := by
  let c : ChordInterval := if positive then chordFinish else chordStart
  let H := originalHeightData hRef upper hUpper a_cyl (∅, false)
  let L₀ := lowerBrane G φ edge H (K.lower_slice_smooth c)
  let U₀ := upperBrane edge hR s
  let hf : SmoothTwoForm.IsNondegenerate form :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let _ : L₀.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : U₀.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L₀.model ∞ L₀.carrier := lowerBrane_isManifold G φ edge H _
  let _ : IsManifold U₀.model ∞ U₀.carrier := upperBrane_isManifold edge hR s
  have hLagL : hf.IsLagrangianEmbedding L₀.model L₀.embedding := lowerBrane_isLagrangian G φ edge H _
  have hLagU : hf.IsLagrangianEmbedding U₀.model U₀.embedding := upperBrane_isLagrangian edge hR s
  have hRangeL : range L₀.embedding = L c := (K.lower_slice_support c).symm
  have hRangeU : range U₀.embedding = U := rfl
  have hCL : IsClosed (range L₀.embedding) :=
    (lowerBrane_isProperMap G φ edge H (K.lower_slice_smooth c)).isClosedMap.isClosed_range
  have hCU : IsClosed (range U₀.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRay : (if positive then Ici (if positive then (1 : ℝ) else 0) else
      Iic (if positive then (1 : ℝ) else 0)) ⊆
      exactEndpointLocus (K.family.data b) A L (fun _ ↦ U)
        (range L₀.embedding) (range U₀.embedding) := by
    rw [hRangeL, hRangeU]
    cases positive with
    | false =>
      simpa only [c, Bool.false_eq_true, ite_false] using
        selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR W s a_cyl A forward K b false
    | true =>
      simpa only [c, ite_true] using
        selected_cylindrical_exact_endpoint_ray G φ edge hRef upper hUpper hR W s a_cyl A forward K b true
  exact endpoint_jets_of_locallyUniformly hf hLagL hLagU hCL hCU
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
    (cobordismFixedBoundary_fullAmbientInclusion RD).isImmersion u a
    (eventually_exact_endpoint_windows_of_escape positive hRay ha) hv hval

/-- The negative moving end uses the actual shift `−R`, with all
geometric certificates supplied by the same selected family. -/
theorem selected_moving_negative_endpoint_jets (b : HilbertParameters)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip (K.family.data b) L (fun _ ↦ U) input output)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    {v : R2 → M} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z - (length n, (0 : ℝ)))) v atTop Floer.closedStrip) :
    ∀ p (Q : Set R2), IsCompact Q →
      Q ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt Iₘ p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt Iₘ p ∘ fun z ↦ stripMap (u n).map (z - (length n, (0 : ℝ)))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ v) Floer.closedStrip) atTop Q := by
  have hmap (n : ℕ) : stripMap (compactStripShift (-length n) (u n).map) =
      fun z ↦ stripMap (u n).map (z - (length n, (0 : ℝ))) := by
    funext z
    rw [stripMap_compactStripShift]
    congr 1
    ext <;> simp [sub_eq_add_neg]
  have hval' : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (-length n) (u n).map)) v atTop Floer.closedStrip := by
    simpa only [hmap] using hval
  simpa only [hmap] using selected_moving_endpoint_jets_of_escape G φ edge hRef upper hUpper
    hR W s a_cyl A forward K b false u (fun n ↦ -length n)
    (tendsto_neg_atTop_atBot.comp hLength) hv hval'

/-- The positive moving end uses the actual shift `+R`, with all
geometric certificates supplied by the same selected family. -/
theorem selected_moving_positive_endpoint_jets (b : HilbertParameters)
    {input output : C(ChordInterval, M)}
    (u : ℕ → ContinuationStrip (K.family.data b) L (fun _ ↦ U) input output)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    {v : R2 → M} (hv : ContinuousOn v Floer.closedStrip)
    (hval : TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (u n).map (z + (length n, (0 : ℝ)))) v atTop Floer.closedStrip) :
    ∀ p (Q : Set R2), IsCompact Q →
      Q ⊆ Floer.closedStrip ∩ v ⁻¹' (extChartAt Iₘ p).source → ∀ k,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt Iₘ p ∘ fun z ↦ stripMap (u n).map (z + (length n, (0 : ℝ)))) Floer.closedStrip)
        (iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ v) Floer.closedStrip) atTop Q := by
  have hmap (n : ℕ) : stripMap (compactStripShift (length n) (u n).map) =
      fun z ↦ stripMap (u n).map (z + (length n, (0 : ℝ))) := by
    funext z
    rw [stripMap_compactStripShift]
    congr 1
    ext <;> simp
  have hval' : TendstoLocallyUniformlyOn
      (fun n ↦ stripMap (compactStripShift (length n) (u n).map)) v atTop Floer.closedStrip := by
    simpa only [hmap] using hval
  simpa only [hmap] using selected_moving_endpoint_jets_of_escape G φ edge hRef upper hUpper
    hR W s a_cyl A forward K b true u length hLength hv hval'

end Moving

end JainFirst.Unconditional.ContinuationJets
