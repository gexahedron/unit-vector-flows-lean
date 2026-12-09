module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionRescalingCore
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtraction

/-! Actual C∞ graph rescaling of the original central moving and signed
autonomous concentration windows. The branes are the actual retained
native branes, not arbitrary realizers of an untyped support. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward


local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))



/-- The original fixed selected moving central sequence admits a literal
plane or half-plane C∞ rescaling at each actual selected finite puncture. -/
theorem retained_cylindrical_central_bubble_graph_rescaling
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {δ : ℝ} {Z : Finset R2} {v : R2 → Target}
    (h : NativeSelectedBubbleWindows u σ (fun _ ↦ 0) δ Bret Z v) {q : R2} (hq : q ∈ Z) :
    SelectedPhysicalGraphRescaling eG (continuationGaugedGraphACS WB forward hω (K.family.data c))
      ((Gmove).symm '' (closedBall q 1 ×ˢ Bret)) Lout Uret σ
      (selectedWindowGaugedComplexGraph Gmove u σ (fun _ ↦ 0)) q := by
  let Hd := originalHeightData hRef upper hUpper a (∅,false)
  let sm := contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)
  let Lo := lowerBrane G φ edge Hd sm
  let Hi := upperBrane edge hR s
  let _ : Lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Hi.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold Lo.model ∞ Lo.carrier := lowerBrane_isManifold G φ edge Hd _
  let _ : IsManifold Hi.model ∞ Hi.carrier := upperBrane_isManifold edge hR s
  have hLo : (hω).IsLagrangianEmbedding Lo.model Lo.embedding :=
    lowerBrane_isLagrangian G φ edge Hd _
  have hHi : (hω).IsLagrangianEmbedding Hi.model Hi.embedding := upperBrane_isLagrangian edge hR s
  have hCL : IsClosed (range Lo.embedding) :=
    (lowerBrane_isProperMap G φ edge Hd sm).isClosedMap.isClosed_range
  have hCH : IsClosed (range Hi.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRL : range Lo.embedding = Lout := by
    rw [show range Lo.embedding = Lo.support from rfl,lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (∅,false)]
    rfl
  have hRH : range Hi.embedding = Uret := rfl
  have heIso := source_graph_embedding_isometry
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
  have hE := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion
  obtain ⟨hInputs,hLower,hUpper'⟩ := retained_cylindrical_central_bubble_graph_input hQ W s p b K c
    u σ (isCompact_closedBall q 1)
  obtain ⟨τ,x,hτ,hx,hlim,hblow⟩ := retained_cylindrical_bubble_window_blowup hQ W s p b K c u h hq
  exact selected_physical_graph_rescaling hω (K.family.data c) Gmove u h.strict (fun _ ↦ 0)
    heIso hE ((physicalAmbientReadback_smooth (F := RD) WB forward).of_le (by simp))
    hLo hHi hCL hCH hRL hRH (h.punctures_in_strip hq) hInputs hτ hx hlim hblow
    (fun n z ↦ inversePhysicalSourceGraph_first WB forward (selectedBubbleWindowMap u σ (fun _ ↦ 0) n) (L z))
    (Eventually.of_forall fun n z hz ↦
      retained_cylindrical_central_graph_ambient_readback hQ W s p b K c u σ n hz.1)
    (Eventually.of_forall fun n z _ ↦ ⟨hLower n z,hUpper' n z⟩)

/-- On either signed end, the same physical rescaling theorem uses the
original stationary lower/upper labels and the exact endpoint coefficients.
Its witness consists of translated charts of the original continuation
strips, not new autonomous approximating strips. -/
theorem retained_cylindrical_escaping_bubble_graph_rescaling
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target}
    {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret (Lret (if positive then chordFinish else chordStart)) Uret Bret
        u σ shift positive δ B χ Z v Qw Rw)
    (h : NativeSelectedBubbleWindows u σ shift δ Bret Z (v ∘ Complex.equivRealProdCLM.symm))
    {q : R2} (hq : q ∈ Z) :
    SelectedPhysicalGraphRescaling eG
      (SmoothAlmostComplexStructure.pullback Gfixed
        (continuationPhysicalGraphACS hω (ContinuationData.ofStripData Aret)))
      ((Gfixed).symm '' (closedBall q 1 ×ˢ Bret)) (Lret (if positive then chordFinish else chordStart))
      Uret σ (selectedWindowGaugedComplexGraph Gfixed u σ shift) q := by
  let s₀ : ChordInterval := if positive then chordFinish else chordStart
  let Hd := originalHeightData hRef upper hUpper a (∅,false)
  let Lo := lowerBrane G φ edge Hd (K.lower_slice_smooth s₀)
  let Hi := upperBrane edge hR s
  let _ : Lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Hi.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold Lo.model ∞ Lo.carrier := lowerBrane_isManifold G φ edge Hd _
  let _ : IsManifold Hi.model ∞ Hi.carrier := upperBrane_isManifold edge hR s
  have hLo : (hω).IsLagrangianEmbedding Lo.model Lo.embedding := lowerBrane_isLagrangian G φ edge Hd _
  have hHi : (hω).IsLagrangianEmbedding Hi.model Hi.embedding := upperBrane_isLagrangian edge hR s
  have hCL : IsClosed (range Lo.embedding) :=
    (lowerBrane_isProperMap G φ edge Hd (K.lower_slice_smooth s₀)).isClosedMap.isClosed_range
  have hCH : IsClosed (range Hi.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRL : range Lo.embedding = Lret s₀ := (K.lower_slice_support s₀).symm
  have hRH : range Hi.embedding = Uret := rfl
  have heIso := source_graph_embedding_isometry
    (CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
  have hE := (retained_cylindrical_bubble_graph_embedding (edge := edge)).isImmersion
  obtain ⟨hInputs,hTr⟩ := retained_cylindrical_escaping_bubble_graph_input hQ W s p b K c
    u hProfile (isCompact_closedBall q 1)
  obtain ⟨τ,x,hτ,hx,hlim,hblow⟩ := retained_cylindrical_bubble_window_blowup hQ W s p b K c u h hq
  exact selected_physical_graph_rescaling hω (ContinuationData.ofStripData Aret) Gfixed u h.strict shift
    heIso hE (contDiff_snd : ContDiff ℝ 1 (Prod.snd : R2 × Y → Y))
    hLo hHi hCL hCH hRL hRH (h.punctures_in_strip hq) hInputs hτ hx hlim hblow
    (fun _ _ ↦ rfl) (Eventually.of_forall fun _ _ _ ↦ rfl)
    (hTr.mono fun n hn z hz ↦ hn z ⟨hz.1,ball_subset_closedBall hz.2⟩)

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_bubble_graph_rescaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_bubble_graph_rescaling

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_bubble_graph_rescaling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_bubble_graph_rescaling

