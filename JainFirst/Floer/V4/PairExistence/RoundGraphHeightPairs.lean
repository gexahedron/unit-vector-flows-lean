module

public import JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.PairExistence.RoundGraphNativePairs
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate
import all JainFirst.Floer.V4.Cards.GeneratorsDisjoint
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all JainFirst.Floer.V4.PairExistence.HeightHamiltonians
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.RoundReference
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# Round graph pairs with recorded height parameters

This choice records the Sard parameters themselves. Its overlapping Hamiltonians
are height sums with a constant normalization. Its disjoint Hamiltonians vanish.
-/

public noncomputable section

open Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

namespace JainFirst.Floer.V4

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "F" => sphereProductForm (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)
local notation "L" X => V2.decoratedLabels G X
local notation "j" X => decoratedBraneParam G φ (V2.decoration X)
local notation "Iᴸ" X => V5.braneModel V E (V2.decoration X)
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)

private theorem exists_nondegenerate_roundGraphHeight (X Y : Option V2.Label) :
    ∃ a : Dart E → Vec3,
      NondegenerateChordEndpoints (I₀ := Iᴸ X) (I₁ := Iᴸ Y)
        (sphereHeightStripData (roundReferenceStripData (Dart E)) a) (j X) (j Y) := by
  have hX := decoratedBraneParam_half_dimension G φ (V2.decoration X)
  have hY := decoratedBraneParam_half_dimension G φ (V2.decoration Y)
  exact exists_sphereHeight_nondegenerate_stripData _ _ _
    (contMDiff_decoratedBraneParam G φ (V2.decoration X))
    (contMDiff_decoratedBraneParam G φ (V2.decoration Y)) (by omega)

/-- The chosen independent height axes for each ordered decorated pair. -/
def roundGraphHeightAxes (X Y : Option V2.Label) : Dart E → Vec3 := by
  classical
  exact if ((L X) ∩ (L Y)).Nonempty then (exists_nondegenerate_roundGraphHeight G φ X Y).choose else 0

private def roundGraphReferencePoint : Dart E → UnitSphere :=
  fun _ ↦ ⟨EuclideanSpace.basisFun (Fin 3) ℝ 0, by simp⟩

/-- The literal selected height pair, with exactly the disjoint-Hamiltonian policy. -/
def roundGraphHeightPairData (X Y : Option V2.Label) : StripData F :=
  selectedStripData
    (sphereHeightStripData (roundReferenceStripData (Dart E)) (roundGraphHeightAxes G φ X Y))
    (roundGraphReferencePoint (E := E)) (L X) (L Y)

/-- The selected Hamiltonian has the same height vector field at every time. -/
theorem roundGraphHeightPairData_vectorField (X Y : Option V2.Label) :
    chordVectorField (roundGraphHeightPairData G φ X Y) =
      fun _ ↦ (F).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
  classical
  by_cases h : ((L X) ∩ (L Y)).Nonempty
  · funext t
    rw [roundGraphHeightPairData, selectedStripData, ite_eq_left h]
    exact normalizedStripHamiltonian_vectorField
      (sphereHeightStripData (roundReferenceStripData (Dart E)) (roundGraphHeightAxes G φ X Y))
      (roundGraphReferencePoint (E := E)) t
  · funext t
    simp only [roundGraphHeightPairData, selectedStripData, ite_eq_right h,
      zeroStripHamiltonian, roundGraphHeightAxes]
    have hH : sphereProductHeight (0 : Dart E → Vec3) = fun _ ↦ (0 : ℝ) := by
      funext x
      simp [sphereProductHeight, sphereHeightComponent]
    rw [hH]
    rfl

/-- The stronger selection still uses the fixed reference complex structure. -/
theorem roundGraphHeightPairData_complexStructure (X Y : Option V2.Label) (t : ℝ)
    (x : Dart E → UnitSphere) :
    (roundGraphHeightPairData G φ X Y).complexStructure.tangentEndomorphism (t, x) =
      (J₀).toEndomorphism x := by
  have h := selectedStripData_complexStructure
    (sphereHeightStripData (roundReferenceStripData (Dart E)) (roundGraphHeightAxes G φ X Y))
    (roundGraphReferencePoint (E := E)) (L X) (L Y)
  change (roundGraphHeightPairData G φ X Y).complexStructure = _ at h
  rw [h]
  rfl

/-- The stronger pair selection has the prescribed zero-Hamiltonian convention. -/
theorem roundGraphHeightPairData_zero_iff (X Y : Option V2.Label) :
    (∀ t x, (roundGraphHeightPairData G φ X Y).hamiltonian (t, x) = 0) ↔
      ¬ ((L X) ∩ (L Y)).Nonempty := selectedStripData_zero_iff _ _ _ _

/-- Nondegeneracy of every pair for these exact height axes. -/
theorem roundGraphHeightPairData_nondegenerate (X Y : Option V2.Label) :
    NondegenerateChordEndpoints (I₀ := Iᴸ X) (I₁ := Iᴸ Y)
      (roundGraphHeightPairData G φ X Y) (j X) (j Y) := by
  classical
  let raw := sphereHeightStripData (roundReferenceStripData (Dart E)) (roundGraphHeightAxes G φ X Y)
  let p := roundGraphReferencePoint (E := E)
  have hX : range (j X) = L X := range_decoratedBraneParam G φ _
  have hY : range (j Y) = L Y := range_decoratedBraneParam G φ _
  let hσ := (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
  have hn := selectedStripData_nondegenerate raw hσ p (j X) (j Y)
    (fun h ↦ by
      have ho : ((L X) ∩ (L Y)).Nonempty := hX ▸ hY ▸ h
      change NondegenerateChordEndpoints (I₀ := Iᴸ X) (I₁ := Iᴸ Y)
        (sphereHeightStripData _ (roundGraphHeightAxes G φ X Y)) (j X) (j Y)
      rw [roundGraphHeightAxes, ite_eq_left ho]
      exact (exists_nondegenerate_roundGraphHeight G φ X Y).choose_spec)
  simpa only [hX, hY, raw, p, roundGraphHeightPairData] using hn

/-- The finite generator bases come from the actual endpoint condition. -/
@[instance_reducible] def roundGraphHeightPairGenerators (X Y : Option V2.Label) :
    Fintype (HamiltonianChord (roundGraphHeightPairData G φ X Y) (L X) (L Y)) := by
  have h : Finite (HamiltonianChord (roundGraphHeightPairData G φ X Y) (L X) (L Y)) := by
    have hX : range (j X) = L X := range_decoratedBraneParam G φ _
    have hY : range (j Y) = L Y := range_decoratedBraneParam G φ _
    rw [← hX, ← hY]
    exact finite_chords_of_nondegenerate_endpoints _
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate (j X) (j Y)
      (contMDiff_decoratedBraneParam G φ _).continuous
      (contMDiff_decoratedBraneParam G φ _).continuous
      (roundGraphHeightPairData_nondegenerate G φ X Y)
  exact @Fintype.ofFinite _ h

/-- The stronger family satisfies the native nondegenerate smooth endpoint condition. -/
theorem roundGraphHeightPairData_nativeNondegenerate (X Y : Option V2.Label) :
    NativeInterface.V2.NondegeneratePair (I₀ := (B X).model) (I₁ := (B Y).model)
      (roundGraphHeightPairData G φ X Y)
      (sphereProductForm_isSymplectic (Dart E)).isNondegenerate
      (B X).embedding (B Y).embedding (chordFlow (roundGraphHeightPairData G φ X Y) 0) := by
  have hX := graphBranes_half_dimension G φ (V2.decoration X)
  have hY := graphBranes_half_dimension G φ (V2.decoration Y)
  refine nondegeneratePair_chordFlow _ _ _ _
    (graphLagrangianObligation G φ (V2.decoration X))
    (graphLagrangianObligation G φ (V2.decoration Y)) (by omega) ?_
  exact (graphBranes_nondegenerate_iff G φ _ _ _).2 (roundGraphHeightPairData_nondegenerate G φ X Y)

end JainFirst.Floer.V4
