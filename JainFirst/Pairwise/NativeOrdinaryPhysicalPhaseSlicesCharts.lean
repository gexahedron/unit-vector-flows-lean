module

public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesRetained
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesUnion

/-! One pair of physical inverse charts on the full union of the retained
ordinary-stage radii. All later necks read these same fixed charts. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

open Floer Floer.V4 NativeInterface.V2 OrdinaryStagePreglue
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.Frames.NeckContinuity
open NativeOrdinaryTwistedSpliceSource

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Point" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ,Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v)

local notation "Fibre" => Dart E → Plane
local notation "Pt" => Dart E → UnitSphere
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "IE" => 𝓘(ℝ,Fibre)
local notation "PhaseChart" => PartialDiffeomorph (ModelWithCorners.prod IP IE)
  (ModelWithCorners.prod IP Iₛ) (Point × Fibre) (Point × Pt) ∞

local instance phaseChartsManifold : IsManifold Iₛ ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

/-- The window is fixed once, contains the two actual nonzero translation
witnesses, and supports all future phase tests. -/
def componentPhaseWindow (B : ℝ) : Set Point := Ioo (-B) B ×ˢ Ioo 0 1

theorem isOpen_componentPhaseWindow (B : ℝ) : IsOpen (componentPhaseWindow B) :=
  isOpen_Ioo.prod isOpen_Ioo

theorem componentPhaseWindow_subset_openStrip (B : ℝ) : componentPhaseWindow B ⊆ Floer.openStrip :=
  fun _ hw ↦ hw.2

/-- The actual tube radii on the fixed later ray; no lower-bound radius
has been substituted for the one of any original restored section. -/
def originalTubeOnRay {N : ℝ} (hN : W.frames.start ≤ N) (R : Ici N) :=
  (W.restored R.val (hN.trans R.property)).coefficientSection.tube

def originalRadiusUnion {N : ℝ} (hN : W.frames.start ≤ N) : Set Fibre :=
  admittedRadiusUnion (fun R : Ici N ↦ (originalTubeOnRay W hN R).radius)

/-- Actual fixed component inverse charts cover all radii occurring on
the later ray, while their physical maps are the same fixed component
formulas at every neck. -/
theorem exists_originalComponentUnionCharts (B N : ℝ)
    (hN : W.frames.start ≤ N) (hBN : B+1 ≤ N) :
    ∃ (Cleft Cright : PhaseChart),
      Cleft.source = componentPhaseWindow B ×ˢ originalRadiusUnion W hN ∧
      Cright.source = componentPhaseWindow B ×ˢ originalRadiusUnion W hN ∧
      (Cleft : Point × Fibre → Point × Pt) = (fun p ↦ (p.1,leftTube W p)) ∧
      (Cright : Point × Fibre → Point × Pt) = (fun p ↦ (p.1,rightTube W p)) := by
  let planes : Ici N → Bool → ℝ → Submodule ℝ Fibre := fun R ↦
    let A := W.restored R.val (hN.trans R.property)
    mixedStageCompatibleCoreSpatialPlanes G φ A.auxiliaryAxes
      (FullPhysicalPreglue.core G (A.construction.physical G φ P)) A.transport
  let S := originalTubeOnRay W hN
  let Θ : Ici N → Fibre ≃ₗᵢ[ℝ] Fibre := fun R ↦
    cornerTwist (W.frames.transport R.val (hN.trans R.property))
  have hleft (R : Ici N) (w : Point) (hw : w ∈ componentPhaseWindow B) (v : Fibre) :
      leftTube W (w,v) = (S R).tube (w-(R.val,0),Θ R v) := by
    apply (restoredTube_left W (neckRayInclusion G φ W hN R) w
      (Ioo_subset_Icc_self hw.2) ?_ v).symm
    change w.1-R.val ≤ -1
    have hb := hw.1.2
    have hn : N ≤ R.val := R.property
    linarith
  have hright (R : Ici N) (w : Point) (hw : w ∈ componentPhaseWindow B) (v : Fibre) :
      rightTube W (w,v) = (S R).tube (w-(-R.val,0),Θ R v) := by
    apply (restoredTube_right W (neckRayInclusion G φ W hN R) w
      (Ioo_subset_Icc_self hw.2) ?_ v).symm
    change 1 ≤ w.1+R.val
    have hb := hw.1.1
    have hn : N ≤ R.val := R.property
    linarith
  obtain ⟨CL,hCL,hFL⟩ := exists_augmentedRadiusUnionChart_of_tubes
    planes S Θ (fun R ↦ R.val) (componentPhaseWindow B) (isOpen_componentPhaseWindow B)
    (componentPhaseWindow_subset_openStrip B) (leftTube W) hleft
  obtain ⟨CR,hCR,hFR⟩ := exists_augmentedRadiusUnionChart_of_tubes
    planes S Θ (fun R ↦ -R.val) (componentPhaseWindow B) (isOpen_componentPhaseWindow B)
    (componentPhaseWindow_subset_openStrip B) (rightTube W) hright
  exact ⟨CL,CR,hCL,hCR,hFL,hFR⟩

end JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

/-- info: 'JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_originalComponentUnionCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices.exists_originalComponentUnionCharts
