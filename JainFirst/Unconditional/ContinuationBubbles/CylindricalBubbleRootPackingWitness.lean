module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleRootPackingWitnessCore
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionRescaling
public import JainFirst.Unconditional.ContinuationBubbles.BoundarySelectedDisc

/-! A genuine first nonconstant sphere or disc above each actual cylindrical
selected concentration. The terminal maps carry the original area and the
actual frozen boundary and compatible structure, and their literal source
rescaling jets. Finite trees and attachment conservation are separate. -/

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




/-- At every actual central puncture of the fixed cylindrical member,
the original strips realize a genuine nonconstant frozen sphere or disc.
The upper/lower disc brane is the actual label at its attaching point. -/
theorem retained_cylindrical_central_packing_root_at
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {δ : ℝ} {Z : Finset R2} {v : R2 → Target}
    (h : NativeSelectedBubbleWindows u σ (fun _ ↦ 0) δ Bret Z v) {q : R2} (hq : q ∈ Z)
    {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv q))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ (fun _ ↦ 0) n z) ≤ A) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      SelectedNativePhysicalPackingRootOn hω (K.family.data c) Gmove eG Bret
        (fun top ↦ if top then Uret else Lret (stripParameter (L (LInv q)).1))
        (selectedWindowGaugedComplexGraph Gmove u σ (fun _ ↦ 0) ∘ τ) q A := by
  let D' := K.family.data c
  let B (top : Bool) := if top then Uret else Lret (stripParameter (L (LInv q)).1)
  have he := (e).isSmoothEmbedding_toFun
  have heG := retained_cylindrical_bubble_graph_embedding (edge := edge)
  have hG := (retained_cylindrical_central_bubble_graph_input hQ W s p b K c u σ
    (isCompact_closedBall q 1)).1
  have hRes := retained_cylindrical_central_bubble_graph_rescaling hQ W s p b K c u h hq
  refine selected_native_packing_root_from_graph_rescaling hΩ D' Gmove he.isEmbedding
    he.isImmersion.contMDiff heG.isEmbedding u σ (fun _ ↦ 0) h.compact h.confined hG
    Lout Uret B hRes hU hNear hA ?_
  intro top Γ hp hΓ hBase hCR hTrace hGK hArea hNC
  exact selected_moving_boundary_disc_of_graph G φ edge hRef upper hUpper hR WB s a D'
    forward top h.compact hp hΓ hBase hCR hTrace hGK hArea hNC

/-- At every actual signed cylindrical puncture the literal shifted
original sequence gives a genuine frozen physical bubble. Its boundary
uses the true constant original label of that retained end, on either
edge, with the original frozen almost complex structure. -/
theorem retained_cylindrical_escaping_packing_root_at
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target}
    {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret (Lret (if positive then chordFinish else chordStart)) Uret Bret
      u σ shift positive δ B χ Z v Qw Rw)
    (h : NativeSelectedBubbleWindows u σ shift δ Bret Z (v ∘ Complex.equivRealProdCLM.symm))
    {q : R2} (hq : q ∈ Z) {U : Set ℂ} (hU : MeasurableSet U) (hNear : U ∈ 𝓝 (LInv q))
    {A : ℝ} (hA : ∀ᶠ n in atTop, (∫ z in U, selectedShiftedBubbleDensity u σ shift n z) ≤ A) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ StrictMono (σ ∘ τ) ∧
      SelectedNativePhysicalPackingRootOn hω (ContinuationData.ofStripData Aret) Gfixed eG Bret
        (fun top ↦ if top then Uret else Lret (if positive then chordFinish else chordStart))
        (selectedWindowGaugedComplexGraph Gfixed u σ shift ∘ τ) q A := by
  let D' := ContinuationData.ofStripData Aret
  let s₀ := if positive then chordFinish else chordStart
  let B' (top : Bool) := if top then Uret else Lret s₀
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
  have he := (e).isSmoothEmbedding_toFun
  have heG := retained_cylindrical_bubble_graph_embedding (edge := edge)
  have hG := (retained_cylindrical_escaping_bubble_graph_input hQ W s p b K c u hProfile
    (isCompact_closedBall q 1)).1
  have hRes := retained_cylindrical_escaping_bubble_graph_rescaling hQ W s p b K c u hProfile h hq
  refine selected_native_packing_root_from_graph_rescaling hΩ D' Gfixed he.isEmbedding
    he.isImmersion.contMDiff heG.isEmbedding u σ shift h.compact h.confined hG (Lret s₀) Uret B'
    hRes hU hNear hA ?_
  intro top Γ hp hΓ hBase hCR hTrace hGK hArea hNC
  have hCR' : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin 𝓘(ℝ,ℂ) Ig Γ boundaryHalfPlane z Complex.I =
        continuationPhysicalGraphACS hω D' (Γ z)
          (mfderivWithin 𝓘(ℝ,ℂ) Ig Γ boundaryHalfPlane z (1 : ℂ)) := by
    simpa only [SmoothAlmostComplexStructure.pullback_refl] using hCR
  cases top
  · refine fixed_boundary_disc_of_physical_graph hω (hΩ).isClosed D' he hLo hCL hRL h.compact
      hΓ hBase hCR' ?_ hGK hArea hNC
    intro z hz
    rw [graphProductLabel_range,← hRL]
    exact ⟨congrArg Prod.snd (hBase z hz.ge),hTrace z hz⟩
  · refine fixed_boundary_disc_of_physical_graph hω (hΩ).isClosed D' he hHi hCH hRH h.compact
      hΓ hBase hCR' ?_ hGK hArea hNC
    intro z hz
    rw [graphProductLabel_range,← hRH]
    exact ⟨congrArg Prod.snd (hBase z hz.ge),hTrace z hz⟩

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_packing_root_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_packing_root_at

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_packing_root_at' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_escaping_packing_root_at

