module

public import JainFirst.Validation.OriginalCompactCompletedPhysicalReadout
public import JainFirst.Validation.OriginalCompactCompletedPhysicalJet
public import JainFirst.Unconditional.SelectedSection.Planes
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PhysicalFrameIndex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactMaslov
public import JainFirst.Floer.ContinuationCore
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.MixedStageSpatialPlanes

/-!
A calibrated comparison at the same autonomous strip fixes the index of
the original completed derivative. The comparator and its readout are
inputs. Its planes are not identified with the planes of the completed
section: both are read on the two actual brane tangent spaces.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis
open JainFirst.Unconditional.ContinuationActualIndexAttachment
open JainFirst.NativeInterface
open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

local instance compactMatchedPhysicalTransferLpFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Transfer to the given weighted section and its actual fixed-state
derivative. No parameter direction is added and the weight is unchanged. -/
theorem completed_physical_calibrated_index
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {P : Bool → ℝ → Submodule ℝ Fibre}
    {S : SpatialStripTube Iₛ (M := Pt) δ P}
    {L : StripW1p δ P 4 →L[ℝ] StripLp (E := Fibre) 4}
    (R : PhysicalReadout (cobordismFixedBoundary_sphereProductInclusion D) S X)
    (hMap : S.map 0 = u.map)
    (hLower : ∀ (s : ℝ) (v : Fibre), S.frame 0 (s,0) v ∈ P false s ↔
      (B₀).TangentAt (stripMap (S.map 0) (s,0)) v)
    (hUpper : ∀ (s : ℝ) (v : Fibre), S.frame 0 (s,1) v ∈ P true s ↔
      (nativeStageBrane stage).TangentAt (stripMap (S.map 0) (s,1)) v)
    (hL : IsPhysicalState S (ContinuationData.ofStripData A) L)
    (hFred : L.IsFredholm)
    (hCal : HasIndex B₀ (nativeStageBrane stage) A A i.val o.val u.map L.index) :
    C.linearization.IsFredholm ∧ C.linearization.index = L.index ∧
    HasIndex B₀ (nativeStageBrane stage) A A i.val o.val u.map C.linearization.index ∧
    (fderiv ℝ C.chart.sectionMap 0).index = L.index := by
  obtain ⟨R'⟩ := completed_physical_reader G φ C
  have ht : SameTraces S C.tube := by
    intro s
    constructor
    · intro v
      exact ((hLower s v).trans
        (congrArg (fun x : C(ChordInterval × ChordInterval, Pt) ↦
          (B₀).TangentAt (stripMap x (s,0)) (show Fibre from v)) hMap).to_iff).trans
        (C.centre_boundaryPlanes false s v).symm
    intro v
    exact ((hUpper s v).trans
      (congrArg (fun x : C(ChordInterval × ChordInterval, Pt) ↦
        (nativeStageBrane stage).TangentAt (stripMap x (s,1)) (show Fibre from v)) hMap).to_iff).trans
      (C.centre_boundaryPlanes true s v).symm
  have hδ : 0 < δ := C.realized.2.2.2.1
  obtain ⟨hF,hI⟩ := physicalFrame_index R R' (ContinuationData.ofStripData A)
    (sphereProductForm_isSymplectic D).isNondegenerate u.toContinuation
    hMap C.map_zero ht hδ.le (L := L) (L' := C.linearization)
    hL (completed_physical_state G φ C hH) hFred
  have hd : fderiv ℝ C.chart.sectionMap 0 = C.linearization := C.hasFDerivAt.fderiv
  refine ⟨hF,hI,?_,?_⟩
  · rw [hI]
    exact hCal
  rw [hd]
  exact hI

/-- info: 'JainFirst.Unconditional.SelectedSection.completed_physical_calibrated_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms completed_physical_calibrated_index

end JainFirst.Unconditional.SelectedSection
