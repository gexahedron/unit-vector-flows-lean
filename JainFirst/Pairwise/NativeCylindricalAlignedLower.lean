module

public import JainFirst.Pairwise.NativeCylindricalAlignedSplitData
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage

/-! The retained lower structure depends only on the common lower slice and
the supplied height. In particular it is independent of every perturbation
parameter in the isolated-end family. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalAligned

open Floer GraphTrace NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [Fintype E]

local instance : Fact (Module.finrank ℝ Vec3 = 2 + 1) := ⟨by simp [Vec3]⟩
local instance : IsManifold (𝓡 2) ∞ UnitSphere :=
  IsManifold.of_le (I := 𝓡 2) (M := UnitSphere) (m := ∞) (n := ω) le_top
local instance : IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) :=
  TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

/-- Strip data retain no further non-propositional fields once their
Hamiltonian and complete complex-structure family agree. -/
theorem stripData_eq_of_hamiltonian_complexStructure
    {A C : StripData (sphereProductForm (Dart E))}
    (hH : A.hamiltonian = C.hamiltonian)
    (hJ : A.complexStructure = C.complexStructure) : A = C := by
  rcases A with ⟨HA, JA, hTA, hIA⟩
  rcases C with ⟨HC, JC, hTC, hIC⟩
  dsimp only at hH hJ
  subst hH hJ
  rfl

/-- Full final-frame lower slices agree across distinct reference bundles,
not only across the indices within one bundle. -/
theorem originalFinalData_lower_eq (B C : AlignedEndReferences E)
    (hLower : B.lower = C.lower) (a : Dart E → Vec3)
    (i j : Finset E × Bool) :
    (originalFinalData B a i).complexStructure.freezeSmooth 0 =
      (originalFinalData C a j).complexStructure.freezeSmooth 0 := by
  have h : ∀ (x : Dart E → UnitSphere)
      (v : TangentSpace (sphereProductModel (Dart E)) x),
      (originalFinalData B a i).complexStructure.tangentEndomorphism (0, x) v =
        (originalFinalData C a j).complexStructure.tangentEndomorphism (0, x) v := by
    apply nativeCylindricalFinalFrame_common_lower
      (sphereProductForm_isSymplectic (Dart E))
      (originalHeightData B a i) (originalHeightData C a j)
      (funext fun y ↦ nativeTraceEnds_heightFlow_reference_eq
        (B.reference i) (C.reference j) a 1 0 y)
    intro y w
    change (B.reference i).complexStructure.tangentEndomorphism (0, y) w =
      (C.reference j).complexStructure.tangentEndomorphism (0, y) w
    rw [B.reference_lower_apply, C.reference_lower_apply, hLower]
  apply SmoothAlmostComplexStructure.ext
  intro x v
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact ((originalFinalData B a i).complexStructure.freeze_apply 0 x v).trans
    ((h x v).trans ((originalFinalData C a j).complexStructure.freeze_apply 0 x v).symm)

/-- One lower structure works before choosing either the end-family
parameter or an end index. -/
theorem originalLower_eq (B C : AlignedEndReferences E)
    (hLower : B.lower = C.lower) (a : Dart E → Vec3) :
    originalLower B a = originalLower C a :=
  originalFinalData_lower_eq B C hLower a (∅, false) (∅, false)

/-- The very same lower structure is retained in the selected-edge compact
coordinates. No new compatible structure is chosen. -/
theorem actualCompactLower_eq [DecidableEq E] (edge : E) (B C : AlignedEndReferences E)
    (hLower : B.lower = C.lower) (a : Dart E → Vec3) :
    actualCompactLower edge B a = actualCompactLower edge C a := by
  unfold actualCompactLower
  rw [originalLower_eq B C hLower a]

/-- Reinstalling the already present height Hamiltonian leaves the entire
datum unchanged, including its actual time-dependent complex structure. -/
theorem heightData_eq_of_hamiltonian (B : AlignedEndReferences E) (a : Dart E → Vec3)
    (i : Finset E × Bool)
    (hH : (B.reference i).hamiltonian = (originalHeightData B a i).hamiltonian) :
    originalHeightData B a i = B.reference i :=
  stripData_eq_of_hamiltonian_complexStructure hH.symm rfl

/-- Under the actual retained Hamiltonian identity, the compact ends are
the final frames of the supplied paths themselves. -/
theorem originalFinalData_eq_of_hamiltonian (B : AlignedEndReferences E)
    (a : Dart E → Vec3) (i : Finset E × Bool)
    (hH : (B.reference i).hamiltonian = (originalHeightData B a i).hamiltonian) :
    originalFinalData B a i =
      Floer.V4.chordFinalFrameData (B.reference i)
        (sphereProductForm_isSymplectic (Dart E)) := by
  unfold originalFinalData
  rw [heightData_eq_of_hamiltonian B a i hH]

/-- The arbitrary reference Hamiltonians are replaced by the one retained
height; equality of the complete reference structures therefore gives
equality of the entire height data. -/
theorem originalHeightData_eq_of_reference_structures (B C : AlignedEndReferences E)
    (hJ : ∀ i, (B.reference i).complexStructure = (C.reference i).complexStructure)
    (a : Dart E → Vec3) (i : Finset E × Bool) :
    originalHeightData B a i = originalHeightData C a i :=
  stripData_eq_of_hamiltonian_complexStructure rfl (hJ i)

/-- Equality of the actual retained height equations gives equality of the
whole cylindrical baseline, not just an isomorphism of its end equations. -/
theorem actualSharedData_eq_of_height_data [DecidableEq E] (edge : E) (B C : AlignedEndReferences E)
    (a : Dart E → Vec3)
    (hP : ∀ i, originalHeightData B a i = originalHeightData C a i)
    (s : Finset E) (c : ℝ) :
    actualSharedData edge B s a c = actualSharedData edge C s a c := by
  have hF : originalFinalData B a = originalFinalData C a := by
    funext i
    unfold originalFinalData
    rw [hP i]
  unfold actualSharedData actualCompactEnds actualCompactLower originalLower
  simp only [hF]

/-- The seed interpolation is recovered whenever the whole reference
structure family agrees with it, even if the references already carry the
height Hamiltonian. -/
theorem actualSharedData_eq_of_reference_structures [DecidableEq E] (edge : E)
    (B C : AlignedEndReferences E)
    (hJ : ∀ i, (B.reference i).complexStructure = (C.reference i).complexStructure)
    (s : Finset E) (a : Dart E → Vec3) (c : ℝ) :
    actualSharedData edge B s a c = actualSharedData edge C s a c :=
  actualSharedData_eq_of_height_data edge B C a
    (originalHeightData_eq_of_reference_structures B C hJ a) s c

end JainFirst.Pairwise.NativeCylindricalAligned
