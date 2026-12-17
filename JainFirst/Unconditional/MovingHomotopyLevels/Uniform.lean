module

public import JainFirst.Unconditional.MovingHomotopyLevels.Escape
public import JainFirst.Unconditional.MovingHomotopyLevels.SelectedGap
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import all JainFirst.StripCompactnessRescaling

/-! Uniform thresholds for both prescribed configurations. The complete chords and
the unknown strip sequence are quantified after all constants. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingHomotopyLevels

open ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 800000

local notation "R2" => (ℝ × ℝ)

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Unconditional.ContinuationCentralSmallEnergy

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
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

set_option quotPrecheck false
local notation "Lfix" => cobordismFixedBoundaryLower (WB).outgoingProfile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "Lend" => (fun b' : Bool ↦ Lret (if b' then chordFinish else chordStart))
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)

open Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationMoving

variable
  (Kfirst : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) forward)
  (Ksecond : Family G φ edge hRef upper hUpper hR (NativeCylindricalAdmissible.bufferedWindow W)
    s a (retainedData hQ W p s b) (!forward))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB a forward
local notation "Lrev" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a (!forward)

variable {T : ℕ → ℝ}

def UniformLevels (δ χ : ℝ) : Prop :=
    ∀ (T : ℕ → ℝ), (∀ n, 0 ≤ T n) →
    ∀ {input output : HamiltonianChord Aret (Lret chordStart) Uret}
      (u : ∀ n, ContinuationStrip (datum (T n)) (track (T n)) (fun _ ↦ Uret)
        input.val output.val) {B : ℝ}, (∀ n, (u n).energy ≤ B) →
    ∀ {J : Type} [Fintype J] (centres : J → ℕ → ℝ)
      (H : J → ContinuationData (NativeCylindricalEdgeFirst.edgeForm RD)) (labels : J → ℝ → Set M),
      (∀ i j, i ≠ j → Tendsto (fun n ↦ |centres i n - centres j n|) atTop atTop) →
      Selects T centres → (∀ i, Reading WB Lfix (datum ∘ T) (track ∘ T)
        (centres i) (H i) (labels i)) →
      Levels (D := datum ∘ T) (low := track ∘ T) (x := fun _ ↦ input.val)
        (y := fun _ ↦ output.val) u Bret δ B χ (fun _ ↦ Aret) Lend centres H labels

theorem uniform_levels (he : edge ∉ s) :
    ∃ δ > 0, ∃ χ > 0,
      UniformLevels hQ W s p b Kfirst Ksecond bfirst bsecond c δ χ := by
  let Wb := NativeCylindricalAdmissible.bufferedWindow W
  let hf : SmoothTwoForm.IsNondegenerate (NativeCylindricalEdgeFirst.edgeForm RD) :=
    (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)).isNondegenerate
  let P := originalHeightData hRef upper hUpper a (∅,false)
  let L := lowerBrane G φ edge P (contDiff_cylindricalTestProfile Wb.H (Wb.C+1))
  let Up := upperBrane edge hR s
  let Qlower := compactSupport edge (originalMovedLower G hRef upper hUpper a)
  let _ : L.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Up.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold L.model ∞ L.carrier := lowerBrane_isManifold G φ edge P _
  let _ : IsManifold Up.model ∞ Up.carrier := upperBrane_isManifold edge hR s
  have hLo : hf.IsLagrangianEmbedding L.model L.embedding := lowerBrane_isLagrangian G φ edge P _
  have hUp : hf.IsLagrangianEmbedding Up.model Up.embedding := upperBrane_isLagrangian edge hR s
  have hclLo : IsClosed (range L.embedding) :=
    (lowerBrane_isProperMap G φ edge P (contDiff_cylindricalTestProfile Wb.H (Wb.C+1))).isClosedMap.isClosed_range
  have hclUp : IsClosed (range Up.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRange : range L.embedding = cobordismFixedBoundaryLower Wb.outgoingProfile Qlower := by
    rw [show range L.embedding = L.support from rfl, lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (∅,false)]
    rfl
  let K := cylindricalCompactPerturbationRegion edge Wb
  have hK : IsCompact K := isCompact_cylindricalCompactPerturbationRegion edge Wb
  obtain ⟨δ,hδ,C,hC,hEstimate⟩ := retained_homotopy_small_energy hQ W Kfirst Ksecond bfirst bsecond c
  obtain ⟨η,hη,hGap⟩ := selected_gap hQ W s p b Kfirst he
  let χ := min (δ/2) (η/2)
  have hχ : 0 < χ := lt_min (half_pos hδ) (half_pos hη)
  have hχη : χ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  refine ⟨δ/2,half_pos hδ,χ,hχ,?_⟩
  intro T hT input output u B hB J inst centres H labels hsep hsel hr
  refine native_levels WB (D := datum ∘ T) (low := track ∘ T)
    (x := fun _ ↦ input.val) (y := fun _ ↦ output.val)
    (P := fun _ ↦ Aret) (left := Lend) (H := H) (boundary := labels)
    hf hLo hUp hclLo hclUp u hK ?_ hδ hC hB ?_ hχ (min_le_left _ _)
    (hGap χ hχη) ?_ hsep ?_ ?_
  · intro n q _
    exact translatedData_uniform_confinement hQ W Kfirst Ksecond bfirst bsecond (hT n) c (u n) _
  · intro n z r hz hr' hr4 hm
    exact hEstimate (T n) (hT n) (u n) hz hr' hr4 hm
  · rw [hRange]
    exact lower_endpoint (forward := forward) W
  · rw [hRange]
    exact hr
  intro σ hσ shift hs
  obtain ⟨τ,i,hτ,hi⟩ := hsel σ hσ shift hs
  exact ⟨τ,i,hτ,autonomous_reading hQ W s p b Kfirst Ksecond bfirst bsecond c
    (T := T ∘ σ ∘ τ) (fun n ↦ hT (σ (τ n))) hi⟩

end JainFirst.Unconditional.MovingHomotopyLevels
