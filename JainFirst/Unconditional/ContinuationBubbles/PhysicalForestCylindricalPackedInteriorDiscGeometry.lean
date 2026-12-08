module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionPhysical

/-! Boundary terminal closure on the two exact graph gauges at a
retained moving comparison site. Neither case assumes a second
rescaling or a replacement for the frozen physical brane. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationEndWindowPassage ContinuationCentralEquationPassage
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 900000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm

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




/-- Terminal discs at an actual central site retain the physical
tapered lower slice at the literal source coordinate. The gauged
outgoing label is only a trace coordinate, not the physical brane. -/
theorem retained_cylindrical_central_selected_disc_closure
    (K : CylFamily) (c : HilbertParameters) (q : R2) (top : Bool) :
    SelectedDiscClosure hω (K.family.data c) Gmove q Bret top
      (if top then Uret else Lout) (if top then Uret else Lret (stripParameter q.1)) := by
  intro Γ hq hΓ hBase hCR hTrace hConf hArea hNC
  exact selected_moving_boundary_disc_of_graph G φ edge hRef upper hUpper hR WB s a
    (K.family.data c) forward top
    (NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB)
    hq hΓ hBase hCR hTrace hConf hArea hNC

/-- At either exact escaping end the straightening is the identity.
Both incoming and outgoing frozen lower labels are the original
stationary slices, and the upper label is unchanged. -/
theorem retained_cylindrical_signed_selected_disc_closure
    (K : CylFamily) (positive : Bool) (q : R2) (top : Bool) :
    SelectedDiscClosure hω (ContinuationData.ofStripData Aret) Gfixed q Bret top
      (if top then Uret else Lret (if positive then chordFinish else chordStart))
      (if top then Uret else Lret (if positive then chordFinish else chordStart)) := by
  intro Γ hq hΓ hBase hCR hTrace hConf hArea hNC
  let D' := ContinuationData.ofStripData Aret
  let s₀ := if positive then chordFinish else chordStart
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
  have hRL : Lret s₀ = range Lo.embedding := K.lower_slice_support s₀
  have hRH : Uret = range Hi.embedding := rfl
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have he := (e).isSmoothEmbedding_toFun
  have hCR' : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ,ℂ) Ig Γ boundaryHalfPlane z Complex.I =
        continuationPhysicalGraphACS hω D' (Γ z)
          (mfderivWithin 𝓘(ℝ,ℂ) Ig Γ boundaryHalfPlane z (1 : ℂ)) := by
    simpa only [SmoothAlmostComplexStructure.pullback_refl] using hCR
  cases top
  · refine fixed_boundary_disc_of_physical_graph hω (hΩ).isClosed D' he hLo hCL hRL hK
      hΓ hBase hCR' ?_ hConf hArea hNC
    intro z hz
    rw [graphProductLabel_range,← hRL]
    exact ⟨congrArg Prod.snd (hBase z hz.ge),hTrace z hz⟩
  · refine fixed_boundary_disc_of_physical_graph hω (hΩ).isClosed D' he hHi hCH hRH hK
      hΓ hBase hCR' ?_ hConf hArea hNC
    intro z hz
    rw [graphProductLabel_range,← hRH]
    exact ⟨congrArg Prod.snd (hBase z hz.ge),hTrace z hz⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_selected_disc_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_selected_disc_closure

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_signed_selected_disc_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_signed_selected_disc_closure
