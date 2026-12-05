module

public import JainFirst.Pairwise.NativeCylindricalAlignedSplitData
public import JainFirst.Unconditional.CylindricalEndData.FirstLemmas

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

variable {E : Type} [Fintype E] [DecidableEq E]

/-- Full final-frame lower slices agree across distinct reference bundles,
not only across the indices within one bundle. -/
theorem originalFinalData_lower_eq (B C : AlignedEndReferences E)
    (hLower : B.lower = C.lower) (a : Dart E → Vec3)
    (i j : Finset E × Bool) :
    (originalFinalData B a i).complexStructure.freezeSmooth 0 =
      (originalFinalData C a j).complexStructure.freezeSmooth 0 := by
  apply JainFirst.Unconditional.CylindricalEndData.finalFrame_freezeSmooth_zero_eq rfl
  change (B.reference i).complexStructure.freezeSmooth 0 =
    (C.reference j).complexStructure.freezeSmooth 0
  rw [B.reference_lower, C.reference_lower, hLower]

/-- One lower structure works before choosing either the end-family
parameter or an end index. -/
theorem originalLower_eq (B C : AlignedEndReferences E)
    (hLower : B.lower = C.lower) (a : Dart E → Vec3) :
    originalLower B a = originalLower C a :=
  originalFinalData_lower_eq B C hLower a (∅, false) (∅, false)

/-- The very same lower structure is retained in the selected-edge compact
coordinates. No new compatible structure is chosen. -/
theorem actualCompactLower_eq (edge : E) (B C : AlignedEndReferences E)
    (hLower : B.lower = C.lower) (a : Dart E → Vec3) :
    actualCompactLower edge B a = actualCompactLower edge C a := by
  unfold actualCompactLower
  rw [originalLower_eq B C hLower a]

/-- Reinstalling the already present height Hamiltonian leaves the entire
datum unchanged, including its actual time-dependent complex structure. -/
theorem heightData_eq_of_hamiltonian (B : AlignedEndReferences E) (a : Dart E → Vec3)
    (i : Finset E × Bool)
    (hH : (B.reference i).hamiltonian = (originalHeightData B a i).hamiltonian) :
    originalHeightData B a i = B.reference i := by
  have h := hH
  change (B.reference i).hamiltonian =
    (Floer.V4.sphereHeightStripData (B.reference i) a).hamiltonian at h
  cases hP : B.reference i with
  | mk H J hTame hInvariant =>
    simp only [hP] at h
    change (Floer.V4.sphereHeightStripData
      (⟨H, J, hTame, hInvariant⟩ : StripData (sphereProductForm (Dart E))) a) =
      ⟨H, J, hTame, hInvariant⟩
    cases h
    rfl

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

end JainFirst.Pairwise.NativeCylindricalAligned
