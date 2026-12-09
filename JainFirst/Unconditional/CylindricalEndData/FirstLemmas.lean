module

public import JainFirst.Unconditional.CylindricalEndData.Interfaces
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.Cards.GeneratorsNondegenerate

/-!
# The two first lemmas of `cylindrical-test-curves--end-perturbations`

Named by the decision (`consult-021-reply.md:58–68`), neither uses regularity:

* `heightFinalFrameCommonLower`: for arbitrary references with one common lower slice `Jref`, the final-frame
  data of their height equations at one common height have one common lower slice. More generally
  (`finalFrame_freezeSmooth_zero_eq`), two strip data with the same Hamiltonian and the same time-zero slice have
  final-frame data with the same time-zero slice. Start: `nativeCylindricalFinalFrame_common_lower` and the
  Hamiltonian-only dependence of the flow (`nativeTraceEnds_heightFlow_reference_eq`).
* `chordDataReferenceIndependent`: the chord flow, the endpoint nondegeneracy against any parametrized branes
  (the `chordEndpointPairs`/`chordEndpointDifference` argument) and the finiteness of the chord carriers depend
  only on the Hamiltonian. The chord carriers themselves are identified by `chordEquivOfHamiltonian`.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.CylindricalEndData

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E : Type} [Fintype E]

local notation "σ" => sphereProductForm (Dart E)
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)
local notation "Mₛ" => (Dart E → UnitSphere)

/-- The chord flow depends only on the Hamiltonian. -/
theorem chordFlow_eq_of_hamiltonian {A B : StripData σ} (hH : A.hamiltonian = B.hamiltonian) :
    chordFlow A = chordFlow B := by
  funext s t x
  unfold chordFlow chordVectorField
  rw [hH]

/-- The chord carriers of two strip data with the same Hamiltonian are the same paths. -/
def chordEquivOfHamiltonian {A B : StripData σ} (hH : A.hamiltonian = B.hamiltonian)
    (L₀ L₁ : Set Mₛ) : HamiltonianChord A L₀ L₁ ≃ HamiltonianChord B L₀ L₁ where
  toFun g := ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
    simpa only [hH] using hv t ht⟩
  invFun g := ⟨g.val, by
    obtain ⟨h₀, h₁, hs, hv⟩ := g.property
    refine ⟨h₀, h₁, hs, fun t ht ↦ ?_⟩
    simpa only [hH] using hv t ht⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl

@[simp] theorem chordEquivOfHamiltonian_val {A B : StripData σ}
    (hH : A.hamiltonian = B.hamiltonian) (L₀ L₁ : Set Mₛ) (g : HamiltonianChord A L₀ L₁) :
    (chordEquivOfHamiltonian hH L₀ L₁ g).val = g.val := rfl

/-- Endpoint nondegeneracy depends only on the Hamiltonian (same pairs, same endpoint difference). -/
theorem nondegenerateChordEndpoints_iff_of_hamiltonian {A B : StripData σ}
    (hH : A.hamiltonian = B.hamiltonian)
    {F₀ H₀ N₀ F₁ H₁ N₁ : Type} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
    (j₀ : N₀ → Mₛ) (j₁ : N₁ → Mₛ) :
    NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) A j₀ j₁ ↔
      NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) B j₀ j₁ := by
  have hFlow := chordFlow_eq_of_hamiltonian hH
  have hPairs : chordEndpointPairs A j₀ j₁ = chordEndpointPairs B j₀ j₁ := by
    ext p
    change (chordFlow A 0 1 (j₀ p.1) = j₁ p.2) ↔ (chordFlow B 0 1 (j₀ p.1) = j₁ p.2)
    rw [hFlow]
  have hDifference : chordEndpointDifference A j₀ j₁ = chordEndpointDifference B j₀ j₁ := by
    funext p q
    unfold chordEndpointDifference
    rw [hFlow]
  unfold NondegenerateChordEndpoints
  rw [hPairs, hDifference]

/-- **Second first lemma.** -/
theorem chordDataReferenceIndependent : ChordDataReferenceIndependent (E := E) := by
  intro A B hH
  refine ⟨chordFlow_eq_of_hamiltonian hH, fun j₀ j₁ ↦
    nondegenerateChordEndpoints_iff_of_hamiltonian hH j₀ j₁, fun L₀ L₁ ↦ ?_⟩
  exact (chordEquivOfHamiltonian hH L₀ L₁).finite_iff

/-- Equal time-`t` slices give equal tangent endomorphisms at time `t`. -/
theorem tangentEndomorphism_eq_of_freezeSmooth_eq {A B : StripData σ} {t : ℝ}
    (h : A.complexStructure.freezeSmooth t = B.complexStructure.freezeSmooth t)
    (x : Mₛ) (v : TangentSpace (sphereProductModel (Dart E)) x) :
    A.complexStructure.tangentEndomorphism (t, x) v =
      B.complexStructure.tangentEndomorphism (t, x) v := by
  have h' := congrArg (fun J : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) Mₛ ↦
    J.toEndomorphism x v) h
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism] at h'
  exact (A.complexStructure.freeze_apply t x v).symm.trans
    (h'.trans (B.complexStructure.freeze_apply t x v))

/-- Equal tangent endomorphisms at time `t` give equal time-`t` slices. -/
theorem freezeSmooth_eq_of_tangentEndomorphism_eq {A B : StripData σ} {t : ℝ}
    (h : ∀ (x : Mₛ) (v : TangentSpace (sphereProductModel (Dart E)) x),
      A.complexStructure.tangentEndomorphism (t, x) v =
        B.complexStructure.tangentEndomorphism (t, x) v) :
    A.complexStructure.freezeSmooth t = B.complexStructure.freezeSmooth t := by
  apply SmoothAlmostComplexStructure.ext
  intro x v
  simp only [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism]
  exact (A.complexStructure.freeze_apply t x v).trans
    ((h x v).trans (B.complexStructure.freeze_apply t x v).symm)

/-- Same Hamiltonian and same time-zero slice give final-frame data with the same time-zero slice. -/
theorem finalFrame_freezeSmooth_zero_eq {A B : StripData σ} (hH : A.hamiltonian = B.hamiltonian)
    (hLower : A.complexStructure.freezeSmooth 0 = B.complexStructure.freezeSmooth 0) :
    (chordFinalFrameData A hσ).complexStructure.freezeSmooth 0 =
      (chordFinalFrameData B hσ).complexStructure.freezeSmooth 0 := by
  apply freezeSmooth_eq_of_tangentEndomorphism_eq
  intro x v
  exact nativeCylindricalFinalFrame_common_lower hσ A B
    (funext fun y ↦ congrFun (congrFun (congrFun (chordFlow_eq_of_hamiltonian hH) 1) 0) y)
    (fun y w ↦ tangentEndomorphism_eq_of_freezeSmooth_eq hLower y w) x v

/-- **First lemma (lower alignment), in the consult's form.** -/
theorem heightFinalFrameCommonLower : HeightFinalFrameCommonLower (E := E) := by
  intro ι refs Jref hRefs a i j
  exact finalFrame_freezeSmooth_zero_eq rfl
    (((hRefs i).trans (hRefs j).symm : _))

end JainFirst.Unconditional.CylindricalEndData
