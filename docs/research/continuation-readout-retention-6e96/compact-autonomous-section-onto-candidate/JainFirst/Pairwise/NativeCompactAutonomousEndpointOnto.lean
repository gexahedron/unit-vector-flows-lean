module

public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Bridge
public import JainFirst.Unconditional.CylindricalEndData.Interfaces
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialHeightField
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians

/-!
# The original autonomous compact endpoint regularity on a supplied spatial section

UNCOMPILED RESEARCH CANDIDATE.

The source chart C and its possibly nonzero state x are explicit inputs.
The target T is also supplied: its section is realized for the SAME
autonomous datum, full branes, complete chords, physical strip and weight.
The existing arbitrary-Hamiltonian chart-independence theorem transfers
surjectivity to this actual target once its component Fredholm property
has independently been established.

For physical and selected compact data the original round-height
Hamiltonian is kept, including its nonzero derivative. For the literal
final-frame datum, zero Hamiltonian follows from that actual definition;
its supplied moved lower brane is not changed. These statements construct
no new chart, state, endpoint datum, parameter, packet, recovery or phase.

No directional Fredholmness, directional kernel rank, translation column,
commutator estimate, whole-preglue inverse or nine-case closure is asserted.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCompactAutonomousEndpoint

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Analysis
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
open JainFirst.Unconditional.CylindricalEndData
open JainFirst.Pairwise.NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Point" => (ℝ × ℝ)
local instance compactAutonomousOntoFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The canonical ambient extension is C¹ at every actual sphere point. -/
private theorem compactAutonomous_complexStructure_at_inclusion
    {D : Type} [Fintype D]
    (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel D) (D → UnitSphere)
      𝓘(ℝ) ℝ ⊤) (t : ℝ) (q : D → UnitSphere) :
    ContDiffAt ℝ 1 (roundSpatialAmbientStructure D J)
      (t, sphereProductInclusion D q) := by
  have hmem : (t, sphereProductInclusion D q) ∈
      (univ ×ˢ (sphereProductAmbientOpen D : Set (D → Vec3))) :=
    ⟨mem_univ t, sphereProductInclusion_mem_ambientOpen D q⟩
  exact ((contDiffOn_roundSpatialAmbientStructure D J).contDiffAt
    ((isOpen_univ.prod (sphereProductAmbientOpen D).isOpen).mem_nhds hmem)).of_le
    (by exact_mod_cast le_top)

/-- Transfer the regularity of the supplied original autonomous chart/state
to the supplied realized spatial section. The height Hamiltonian is literal;
its ambient vector field is constructed from the same axes, not set to zero. -/
theorem originalHeight_spatialLinearization_onto
    {D : Type} [Fintype D]
    (P : StripData (I := sphereProductModel D) (M := D → UnitSphere) (sphereProductForm D))
    (axes : D → Vec3)
    (hHamiltonian : ∀ t q, P.hamiltonian (t, q) = sphereProductHeight axes q)
    {L₀ L₁ : Set (D → UnitSphere)}
    {input output : HamiltonianChord P L₀ L₁}
    (lower upper : BraneData (sphereProductModel D) (D → UnitSphere)) {δ : ℝ}
    (u : Strip P input output)
    (C : StripSectionChart P input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized P input output lower upper)
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    {planes : Bool → ℝ → Submodule ℝ (D → EuclideanSpace ℝ (Fin 2))}
    (T : SpatialStripTube (sphereProductModel D) (M := D → UnitSphere) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × (D → EuclideanSpace ℝ (Fin 2)) → (D → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (D → EuclideanSpace ℝ (Fin 2)))
    (F : Z × (D → EuclideanSpace ℝ (Fin 2)) → (D → EuclideanSpace ℝ (Fin 2)))
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hBackground : background ∈ boundedCompositionDomain U)
    (hReal : (T.spatialSectionChart background U hU G F hG hF P input output).SectionRealized
      P input output lower upper)
    (hCentre : T.map 0 = u.map)
    (hFred : (T.spatialLinearization background U hU G F hG hF).IsFredholm) :
    Surjective (T.spatialLinearization background U hU G F hG hF) := by
  have hOriginal : ActualStripStateRegular lower upper δ u :=
    ⟨C, hC, x, hx, hMap, hZero, hOnto⟩
  have hX (t : ℝ) (q : D → UnitSphere) :
      (fun a : ℝ × (D → Vec3) ↦ spatialAmbientHeightField D axes a.2)
          (t, sphereProductInclusion D q) =
        mfderiv (sphereProductModel D) 𝓘(ℝ, D → Vec3) (sphereProductInclusion D) q
          ((sphereProductForm D).hamiltonianVectorField
            (fun y ↦ P.hamiltonian (t, y)) q) := by
    have hSlice : (fun y : D → UnitSphere ↦ P.hamiltonian (t, y)) =
        sphereProductHeight axes := funext (hHamiltonian t)
    rw [hSlice]
    exact spatialAmbientHeightField_eq D axes q
  have hDerivative :
      fderiv ℝ (T.spatialSection background U hU G F hG hF) 0 =
        T.spatialLinearization background U hU G F hG hF :=
    (T.spatialSection_hasFDerivAt_zero background U hU G F hG hF hBackground).fderiv
  have hFredDerivative :
      (fderiv ℝ (T.spatialSection background U hU G F hG hF) 0).IsFredholm := by
    rw [hDerivative]
    exact hFred
  have hResult := spatialChartIndependenceH P (sphereProductInclusion D)
    (sphereProductInclusion_contMDiff D) (norm_mvfderiv_sphereProductInclusion D)
    (roundSpatialAmbientStructure D P.complexStructure)
    (roundSpatialAmbientStructure_apply_inclusion D P.complexStructure)
    (compactAutonomous_complexStructure_at_inclusion P.complexStructure)
    (fun a ↦ spatialAmbientHeightField D axes a.2) hX
    (fun _ _ ↦ ((spatialAmbientHeightField D axes).contDiff.comp contDiff_snd).contDiffAt)
    lower upper u hOriginal T background U hU G F hG hF hReal hCentre hFredDerivative
  rwa [hDerivative] at hResult

/-- A selected compact member keeps the original height exactly by the
EndFamily record. The selected parameter p, index k, source chart C/state x,
target T, physical map, weight and full branes are not reselected. -/
theorem selectedEnd_spatialLinearization_onto
    {E : Type} [Fintype E] [DecidableEq E]
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (Jupper : Finset E × Bool → SmoothAlmostComplexStructure
      (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ k, (sphereProductForm (Dart E)).Compatible (Jupper k))
    (axes : Dart E → Vec3) (collar : Set (Dart E → UnitSphere))
    (Q : EndFamily hRef Jupper hUpper axes collar)
    (p : HilbertParameters) (k : Finset E × Bool)
    {L₀ L₁ : Set (Dart E → UnitSphere)}
    {input output : HamiltonianChord (Q.data p k) L₀ L₁}
    (lower upper : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)) {δ : ℝ}
    (u : Strip (Q.data p k) input output)
    (C : StripSectionChart (Q.data p k) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (Q.data p k) input output lower upper)
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
    (T : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × (Dart E → EuclideanSpace ℝ (Fin 2)) → (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
    (F : Z × (Dart E → EuclideanSpace ℝ (Fin 2)) → (Dart E → EuclideanSpace ℝ (Fin 2)))
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hBackground : background ∈ boundedCompositionDomain U)
    (hReal : (T.spatialSectionChart background U hU G F hG hF (Q.data p k) input output).SectionRealized
      (Q.data p k) input output lower upper)
    (hCentre : T.map 0 = u.map)
    (hFred : (T.spatialLinearization background U hU G F hG hF).IsFredholm) :
    Surjective (T.spatialLinearization background U hU G F hG hF) := by
  have hHamiltonian : ∀ t q,
      (Q.data p k).hamiltonian (t, q) = sphereProductHeight axes q := by
    intro t q
    rw [Q.sameHamiltonian p k]
    rfl
  exact originalHeight_spatialLinearization_onto (Q.data p k) axes hHamiltonian
    lower upper u C x hC hx hMap hZero hOnto
    T background U hU G F hG hF hBackground hReal hCentre hFred

/-- The actual final-frame datum has zero Hamiltonian by definition. Applying
the height bridge at the zero ambient height retains this SAME datum and
its supplied full final-frame branes; it does not identify it with a
physical compact datum or replace either boundary record. -/
theorem originalFinal_spatialLinearization_onto
    {E : Type} [Fintype E] [DecidableEq E]
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (Jupper : Finset E × Bool → SmoothAlmostComplexStructure
      (sphereProductModel (Dart E)) (Dart E → UnitSphere))
    (hUpper : ∀ k, (sphereProductForm (Dart E)).Compatible (Jupper k))
    (axes : Dart E → Vec3) (k : Finset E × Bool)
    {L₀ L₁ : Set (Dart E → UnitSphere)}
    {input output : HamiltonianChord (originalFinalData hRef Jupper hUpper axes k) L₀ L₁}
    (lower upper : BraneData (sphereProductModel (Dart E)) (Dart E → UnitSphere)) {δ : ℝ}
    (u : Strip (originalFinalData hRef Jupper hUpper axes k) input output)
    (C : StripSectionChart (originalFinalData hRef Jupper hUpper axes k) input output 4 δ)
    (x : StripW1p δ C.planes 4)
    (hC : C.SectionRealized (originalFinalData hRef Jupper hUpper axes k) input output lower upper)
    (hx : x ∈ C.core) (hMap : C.map x = u.map) (hZero : C.sectionMap x = 0)
    (hOnto : Surjective (fderiv ℝ C.sectionMap x))
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
    {planes : Bool → ℝ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
    (T : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × (Dart E → EuclideanSpace ℝ (Fin 2)) → (Dart E → EuclideanSpace ℝ (Fin 2)) →L[ℝ] (Dart E → EuclideanSpace ℝ (Fin 2)))
    (F : Z × (Dart E → EuclideanSpace ℝ (Fin 2)) → (Dart E → EuclideanSpace ℝ (Fin 2)))
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hBackground : background ∈ boundedCompositionDomain U)
    (hReal : (T.spatialSectionChart background U hU G F hG hF (originalFinalData hRef Jupper hUpper axes k) input output).SectionRealized
      (originalFinalData hRef Jupper hUpper axes k) input output lower upper)
    (hCentre : T.map 0 = u.map)
    (hFred : (T.spatialLinearization background U hU G F hG hF).IsFredholm) :
    Surjective (T.spatialLinearization background U hU G F hG hF) := by
  have hHamiltonian : ∀ t q,
      (originalFinalData hRef Jupper hUpper axes k).hamiltonian (t, q) =
        sphereProductHeight (0 : Dart E → Vec3) q := by
    intro t q
    rw [originalFinalData_hamiltonian]
    simp only [sphereProductHeight, sphereHeightComponent, Pi.zero_apply,
      inner_zero_left, Finset.sum_const_zero]
  exact originalHeight_spatialLinearization_onto
    (originalFinalData hRef Jupper hUpper axes k) 0 hHamiltonian
    lower upper u C x hC hx hMap hZero hOnto
    T background U hU G F hG hF hBackground hReal hCentre hFred

end JainFirst.Pairwise.NativeCompactAutonomousEndpoint
