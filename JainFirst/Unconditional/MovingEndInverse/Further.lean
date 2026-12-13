module

public import JainFirst.Unconditional.MovingHomotopyLevels.Escape
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.CylindricalTailRealization
import JainFirst.Unconditional.CrossBlock.Mass.AreaPositivity
import all JainFirst.StripCompactnessRescaling
public import JainFirst.Unconditional.MovingHomotopyLevels.Graph

/-! Retain the original estimates when taking a further profile at a putative
unrecorded transition. No lower bound on its mass is needed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.MovingEndInverse

open MovingHomotopyLevels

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


theorem further_profile
    (hT : ∀ n, 0 ≤ T n)
    {input output : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ∀ n, ContinuationStrip (datum (T n)) (track (T n)) (fun _ ↦ Uret)
      input.val output.val) {B : ℝ} (hB : ∀ n, (u n).energy ≤ B)
    {σ : ℕ → ℕ} {a' : ℕ → ℝ} {middle : Bool} (hr : Region (T ∘ σ) a' middle) :
    ∃ (τ : ℕ → ℕ) (Z : Finset R2) (v : R2 → M) (δ : ℝ), StrictMono τ ∧ 0 < δ ∧
      Profile (D := datum ∘ T) (low := track ∘ T)
        (x := fun _ ↦ input.val) (y := fun _ ↦ output.val)
        u Bret δ B (σ ∘ τ) (a' ∘ τ) (ContinuationData.ofStripData Aret)
          (fun _ ↦ Lend middle) Z v := by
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
  have hh := autonomous_reading hQ W s p b Kfirst Ksecond bfirst bsecond c
    (T := T ∘ σ) (fun n ↦ hT (σ n)) hr
  have hw (n : ℕ) : MapsTo (stripMap (u (σ n)).map) Floer.closedStrip K :=
    fun q _ ↦ translatedData_uniform_confinement hQ W Kfirst Ksecond bfirst bsecond
      (hT (σ n)) c (u (σ n)) _
  have hL : ∃ t, Lend middle = planarGaugeMotion WB t '' range L.embedding := by
    rw [hRange]
    exact lower_endpoint (forward := forward) W middle
  obtain ⟨τ,Z,v,hτ,hv⟩ := passage WB (D := datum ∘ T ∘ σ) (low := track ∘ T ∘ σ)
    (x := fun _ ↦ input.val) (y := fun _ ↦ output.val)
    hf hLo hUp hclLo hclUp (fun n ↦ u (σ n)) hK hw (hh.reading WB hL)
      hδ hC (fun n ↦ hB (σ n)) (fun n _ _ hz hr' hr4 hm ↦
        hEstimate (T (σ n)) (hT (σ n)) (u (σ n)) hz hr' hr4 hm)
  exact ⟨τ,Z,v,δ/2,hτ,half_pos hδ,hv⟩

end JainFirst.Unconditional.MovingEndInverse
