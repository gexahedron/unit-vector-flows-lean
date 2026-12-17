module

public import JainFirst.Pairwise.NativeCylindricalEndReferenceData
public import JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Pairwise.NativeCylindricalEndsSimultaneousImage

/-!
# Actual common-image selection with aligned lower and prescribed upper data

The reference paths are constructed before the common height parameter is
selected. Thus the original selector retains the constructed paths, its full
nondegeneracy and finite native chord conclusions, and the same original flow.
The final-frame lower alignment is derived from these exact same witnesses.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Mₛ" => (D → UnitSphere)


/-- The literal reference family supplied to the unchanged common-image
selector, with one lower endpoint and independently prescribed upper ends. -/
def nativeCylindricalAlignedReferences
    {J₀ : SmoothAlmostComplexStructure Iₛ Mₛ} (h₀ : (σ).Compatible J₀)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σ).Compatible (upper i)) (i : Finset E × Bool) : StripData (I := Iₛ) (M := Mₛ) σ :=
  nativeCylindricalEndReferenceData h₀ (hUpper i)

/-- One actual height parameter and the selected original equations retain
all native end carriers. Common lower and prescribed upper final-frame values
are conclusions, not supplied endpoint identities. -/
theorem exists_nativeCylindricalEnds_aligned_references
    {J₀ : SmoothAlmostComplexStructure Iₛ Mₛ} (h₀ : (σ).Compatible J₀)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
    (hUpper : ∀ i, (σ).Compatible (upper i)) {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) :
    ∃ a : D → Vec3,
      let ref := nativeCylindricalAlignedReferences h₀ upper hUpper
      let P := fun i ↦ sphereHeightStripData (ref i) a
      let Q := fun i ↦ chordFinalFrameData (I := Iₛ) (M := Mₛ) (form := σ) (P i) hσ
      (∀ i : Finset E × Bool, NondegenerateChordEndpoints
        (I₀ := ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ)))
        (I₁ := nativeStageModel i.1) (P i) (vertexBraneParam G φ)
        (nativeTraceEndStageParam hR hsmall e i)) ∧
      (∀ i : Finset E × Bool, Finite (HamiltonianChord (P i)
        G.vertexConstraint (range (nativeTraceEndStageParam hR hsmall e i)))) ∧
      (∀ i j s t x, chordFlow (P i) s t x = chordFlow (P j) s t x) ∧
      (∀ i j (x : Mₛ) (v : TangentSpace Iₛ x),
        (Q i).complexStructure.tangentEndomorphism (0, x) v =
          (Q j).complexStructure.tangentEndomorphism (0, x) v) ∧
      (∀ i (x : Mₛ) (v : TangentSpace Iₛ x),
        (Q i).complexStructure.tangentEndomorphism (1, x) v = (upper i).toEndomorphism x v) ∧
      (∀ i t x, (Q i).hamiltonian (t, x) = 0) := by
  let : IsManifold Iₛ ω Mₛ := TauCeti.instIsManifoldPi
    (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)
  let : IsManifold Iₛ ∞ Mₛ := IsManifold.of_le (I := Iₛ) (M := Mₛ)
    (m := ∞) (n := ω) le_top
  let ref := nativeCylindricalAlignedReferences h₀ upper hUpper
  obtain ⟨a, _, hFlow, hEnd, hFinite⟩ :=
    exists_nativeTraceEnds_simultaneous_finite_chords_prescribedReferences
      G φ hR hsmall e ref
  let P := fun i ↦ sphereHeightStripData (ref i) a
  let Q := fun i ↦ chordFinalFrameData (I := Iₛ) (M := Mₛ) (form := σ) (P i) hσ
  refine ⟨a, hEnd, hFinite, hFlow, ?_, ?_, fun _ _ _ ↦ rfl⟩
  · intro i j x v
    apply nativeCylindricalFinalFrame_common_lower hσ (P i) (P j)
      (funext fun y ↦ hFlow i j 1 0 y)
    intro y w
    change (ref i).complexStructure.tangentEndomorphism (0, y) w =
      (ref j).complexStructure.tangentEndomorphism (0, y) w
    exact (nativeCylindricalEndReferenceData_lower h₀ (hUpper i) le_rfl y w).trans
      (nativeCylindricalEndReferenceData_lower h₀ (hUpper j) le_rfl y w).symm
  · intro i x v
    rw [nativeCylindricalFinalFrame_upper hσ (P i) x v]
    change (ref i).complexStructure.tangentEndomorphism (1, x) v = _
    exact nativeCylindricalEndReferenceData_upper h₀ (hUpper i) le_rfl x v

end JainFirst.Pairwise
