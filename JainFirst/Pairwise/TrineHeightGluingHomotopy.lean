module

public import JainFirst.Pairwise.TrineHeightGluingConvergence
public import JainFirst.Floer.V4.PairExistence.SpatialStripRadialHomotopy
public import JainFirst.Floer.SignedSquareHomotopy
public import JainFirst.Floer.StripQuotientClass
public import JainFirst.Floer.SplitProductCounts

/-!
# Relative class of an actual trine gluing correction

Radial contraction of the completed correction takes place inside the
same physical tube. Every intermediate map fixes the entire two outer
chord paths and retains both original curved boundary conditions. It
therefore preserves the native signed integral square class and its
character weights. The initial map is the literal chord-flow preglue.

This compares the corrected map with its preglue. An identification of
the preglue class with the sum of the two component classes is a separate
geometric statement.
-/

public noncomputable section

open CategoryTheory Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 Floer.SplitProduct NativeInterface.V2 JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local notation "P" => TrineProduct
local notation "Fibre" => TrineArcFibre
local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Chart" => PartialDiffeomorph I₃ 𝓘(ℝ,Fibre) P Fibre ∞
local notation "hσ" => isSymplectic_trineProductForm.isNondegenerate
local notation "Labels" => stripLabels globalTrine globalEquators
local notation "Class" => PolygonClass (TopCat.of P) Labels
local notation "time" b => (ite (b = true) (1 : ℝ) 0)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  {q₀ : IsolatedStrip middle output} {q₁ : IsolatedStrip input middle} {δ : ℝ}
  {L : TrineHeightIsolatedGluingData q₀ δ} {R : TrineHeightIsolatedGluingData q₁ δ}
  {ψ : Chart} {B : Bool → Submodule ℝ Fibre}
  {I : TrineHeightGluingInverseFamily L R ψ B}

local notation "Correction" rate:max K:max ρ:max ℓ:max =>
  TrineHeightGluingCorrectionData L R ψ B I rate K ρ ℓ
local notation "Source" ℓ => StripW1p δ
  (chordSplicedPlanes D hσ ψ L.component.tube R.component.tube
    I.left_alignment I.right_alignment B ℓ) 4

/-- The literal compactification of the uncorrected physical preglue. -/
@[expose] def TrineHeightGluingCorrectionData.preglueMap
    {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) : C(Square,P) :=
  C.tube_data.tube.map 0

/-- The zero-state compactification reads back as the prescribed
chord-flow chart preglue at every point of the closed strip. -/
theorem TrineHeightGluingCorrectionData.preglueMap_literal
    {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) :
    EqOn (stripMap C.preglueMap)
      (chordFlowChartPreglue D isSymplectic_trineProductForm
        L.representative R.representative ψ ℓ) Floer.closedStrip :=
  C.tube_data.map_zero

/-- Every state in the same compactified tube has the original full
output chord path. -/
theorem TrineHeightGluingCorrectionData.tubeMap_at_output
    {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) (b : Source ℓ) (t : ChordInterval) :
    C.tube_data.tube.map b (chordStart,t) = output.val t := by
  calc
    C.tube_data.tube.map b (chordStart,t) = C.physicalMap (chordStart,t) :=
      (C.tube_data.tube.map_at_start b t).trans
        (C.tube_data.tube.map_at_start C.correction t).symm
    _ = output.val t := C.physicalMap_at_output t

/-- Every state in the same compactified tube has the original full
input chord path. -/
theorem TrineHeightGluingCorrectionData.tubeMap_at_input
    {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) (b : Source ℓ) (t : ChordInterval) :
    C.tube_data.tube.map b (chordFinish,t) = input.val t := by
  calc
    C.tube_data.tube.map b (chordFinish,t) = C.physicalMap (chordFinish,t) :=
      (C.tube_data.tube.map_at_finish b t).trans
        (C.tube_data.tube.map_at_finish C.correction t).symm
    _ = input.val t := C.physicalMap_at_input t

/-- Every state in the completed coordinate region retains both actual
curved branes on the entire compact square. -/
theorem TrineHeightGluingCorrectionData.tubeMap_boundary
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ)
    (b : Source ℓ) (hb : b ∈ C.tube_data.tube.region) (side : Bool) (c : ChordInterval) :
    C.tube_data.tube.map b (c,if side then chordFinish else chordStart) ∈ Labels side := by
  have hTrace (s : ℝ) :
      stripMap (C.tube_data.tube.map b) (s,time side) ∈ Labels side :=
    C.tube_data.tube.stripMap_mem_originalTrace_of_region hδ hb Labels
      (fun a r x hx hPlane ↦ C.tube_data.traces a r x
        (by simpa only [C.tube_data.radius_eq] using hx) hPlane) side s
  let t : ChordInterval := if side then chordFinish else chordStart
  have hE := stripEndHomeomorph.apply_symm_apply c
  generalize he : stripEndHomeomorph.symm c = q at hE
  cases q using EReal.rec with
  | bot =>
    rw [stripEndHomeomorph_bot] at hE
    rw [← hE,C.tubeMap_at_output]
    cases side
    · exact output.property.1
    · exact output.property.2.1
  | top =>
    rw [stripEndHomeomorph_top] at hE
    rw [← hE,C.tubeMap_at_input]
    cases side
    · exact input.property.1
    · exact input.property.2.1
  | coe s =>
    rw [stripEndHomeomorph_coe] at hE
    rw [← hE]
    have ht : chordParameter (time side) = t := by cases side <;> apply projIcc_of_mem
    simpa only [stripMap,ht,t] using hTrace s

/-- The literal preglue has the same two compact boundary conditions. -/
theorem TrineHeightGluingCorrectionData.preglueMap_boundary
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ)
    (side : Bool) (c : ChordInterval) :
    C.preglueMap (c,if side then chordFinish else chordStart) ∈ Labels side :=
  C.tubeMap_boundary hδ 0 C.tube_data.tube.zero_mem_region side c

/-- The actual correction is joined to its literal preglue by the radial
physical homotopy. Both entire chord paths stay fixed, and each labelled
boundary edge stays on its original curved brane for every homotopy time. -/
theorem TrineHeightGluingCorrectionData.exists_relative_preglue_homotopy
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) :
    ∃ H : C.preglueMap.Homotopy C.physicalMap,
      (∀ τ : unitInterval, (τ : ℝ) • C.correction ∈ C.tube_data.tube.region) ∧
      (∀ (τ : unitInterval) (q : Square),
        H (τ,q) = C.tube_data.tube.map ((τ : ℝ) • C.correction) q) ∧
      (∀ τ t, H (τ,(chordStart,t)) = output.val t) ∧
      (∀ τ t, H (τ,(chordFinish,t)) = input.val t) ∧
      ∀ τ side c, H (τ,(c,if side then chordFinish else chordStart)) ∈ Labels side := by
  obtain ⟨H,hRegion,hRead⟩ :=
    C.tube_data.tube.exists_spatialTube_radialHomotopy C.correction_region
  refine ⟨H,hRegion,hRead,?_,?_,?_⟩
  · intro τ t
    rw [hRead]
    exact C.tubeMap_at_output _ t
  · intro τ t
    rw [hRead]
    exact C.tubeMap_at_input _ t
  · intro τ side c
    rw [hRead]
    exact C.tubeMap_boundary hδ _ (hRegion τ) side c

/-- The physical completed correction and its literal preglue determine
the same native signed integral relative square class. -/
theorem TrineHeightGluingCorrectionData.signedSquareClass_physicalMap_eq_preglueMap
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ) :
    signedSquareClass Labels false true C.physicalMap
      (C.physicalMap_boundary hδ false) (C.physicalMap_boundary hδ true) =
    signedSquareClass Labels false true C.preglueMap
      (C.preglueMap_boundary hδ false) (C.preglueMap_boundary hδ true) := by
  obtain ⟨H,_hRegion,_hRead,hOutput,hInput,hBoundary⟩ := C.exists_relative_preglue_homotopy hδ
  exact (signedSquareClass_eq_of_fixed_end_homotopy Labels false true
    C.preglueMap C.physicalMap
    (C.preglueMap_boundary hδ false) (C.preglueMap_boundary hδ true)
    (C.physicalMap_boundary hδ false) (C.physicalMap_boundary hδ true)
    H output.val input.val (fun τ s ↦ hBoundary τ false s)
    (fun τ s ↦ hBoundary τ true s) hOutput hInput).symm

/-- Every unit-valued character of the original integral class gives the
same coefficient weight before and after the actual correction. -/
theorem TrineHeightGluingCorrectionData.characterValue_physicalMap_eq_preglueMap
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ)
    {𝕜 : Type*} [CommRing 𝕜] (w : Class →+ Additive 𝕜ˣ) :
    characterValue w (signedSquareClass Labels false true C.physicalMap
      (C.physicalMap_boundary hδ false) (C.physicalMap_boundary hδ true)) =
    characterValue w (signedSquareClass Labels false true C.preglueMap
      (C.preglueMap_boundary hδ false) (C.preglueMap_boundary hδ true)) :=
  congrArg (characterValue w) (C.signedSquareClass_physicalMap_eq_preglueMap hδ)

/-- Any smooth-strip recovery of this exact physical map has the native
integral class of the original literal preglue. -/
theorem TrineHeightGluingCorrectionData.polygonClass_eq_preglue_of_map_eq
    (hδ : 0 ≤ δ) {rate K ρ ℓ : ℝ} (C : Correction rate K ρ ℓ)
    (g : Strip D input output) (hg : g.map = C.physicalMap) :
    g.polygonClass = signedSquareClass Labels false true C.preglueMap
      (C.preglueMap_boundary hδ false) (C.preglueMap_boundary hδ true) := by
  rw [g.polygonClass_eq_signedSquareClass]
  simpa only [hg] using C.signedSquareClass_physicalMap_eq_preglueMap hδ

end JainFirst.Pairwise.TrineAmbient
