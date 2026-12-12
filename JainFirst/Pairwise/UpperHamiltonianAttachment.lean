module

public import JainFirst.Pairwise.UpperHamiltonianWeights
import all JainFirst.Pairwise.UpperHamiltonianWeights
import all JainFirst.Pairwise.UpperHamiltonianStrips
import all JainFirst.Pairwise.UpperHamiltonianMap
import all JainFirst.Pairwise.UpperHamiltonianChord
import all JainFirst.Pairwise.HamiltonianImageStripWeights
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Attaching an independently specified endpoint image

The upper set and its integral lift are fixed before changing variables.
Only the equality of time-one homeomorphisms is needed to identify them.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold BigOperators Classical

namespace JainFirst.Floer.V4.UpperTransport

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (A P : StripData form) (hω : form.IsSymplectic) {L₀ L₁ : Set M}

variable {C : Type} [AddCommGroup C] {χ : CohomologyTwo (ModuleCat.of ℤ C) (TopCat.of M)}
  (β₀ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₀) (ModuleCat.of ℤ C) χ)
  (β₁ : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) L₁) (ModuleCat.of ℤ C) χ)


open SplitProduct

local notation "B" => upperFrameData A P hω

/-- Attachment keeps the two boundary labels in order and carries full
paths and strips. The same integral gauge works for all scalar characters. -/
def Attached (K : Set M)
    (β : BackgroundBrane (TopPair.ofSubset (X := TopCat.of M) K) (ModuleCat.of ℤ C) χ) : Prop :=
  (chordFlow A 0 0 '' L₀, chordFlow A 0 1 '' L₁) = (L₀, K) ∧
  ∃ (e : HamiltonianChord P L₀ L₁ ≃ HamiltonianChord B L₀ K)
    (g : HamiltonianChord P L₀ L₁ → C),
    (∀ x t, (e x).val t = chordFlow A 0 t.val (x.val t)) ∧
    (∀ x y, ∃ d : Strip P x y ≃ₜ Strip B (e x) (e y),
      ∀ u, (d u).energy = u.energy ∧ ∀ z, (d u).map z = chordFlow A 0 z.2.val (u.map z)) ∧
    (∀ x y, ∃ m : StripModuli x y ≃ₜ StripModuli (e x) (e y),
      (∀ u : {u : Strip P x y // u.Nonstationary},
        ∃ v : {v : Strip B (e x) (e y) // v.Nonstationary},
          m (Quotient.mk (stripTranslation x y) u) =
            Quotient.mk (stripTranslation (e x) (e y)) v ∧
          ∀ z, v.val.map z = chordFlow A 0 z.2.val (u.val.map z)) ∧
      ∀ q, nativeBraneModuliEvaluation β₀ β (m q) - nativeBraneModuliEvaluation β₀ β₁ q =
        g x - g y) ∧
    (∀ x y, Nonempty (IsolatedStrip x y ≃ₜ IsolatedStrip (e x) (e y))) ∧
    ∀ x y, ∀ [Fintype (IsolatedStrip x y)] [Fintype (IsolatedStrip (e x) (e y))],
      ∀ {k : Type} [CommRing k] (weight : Multiplicative C →* kˣ),
      nativeBraneIsolatedCount β₀ β (x := e x) (y := e y) weight =
        (weight (Multiplicative.ofAdd (g x - g y)) : k) *
          nativeBraneIsolatedCount β₀ β₁ (x := x) (y := y) weight

theorem attach_image [SimplyConnectedSpace M] (J : M ≃ₜ M)
    (hJ : ContinuousMap.Homotopic (ContinuousMap.id M) (J : C(M,M)))
    (ht : chordTimeOneHomeomorph A hω = J) :
    Attached A P hω β₀ β₁ (J '' L₁) (CoefficientTransport.imageBrane L₁ J hJ β₁) := by
  subst J
  refine ⟨?_, upperChordEquiv A P hω, upperGauge A P hω β₀ β₁,
    upperChordEquiv_apply A P hω, ?_, ?_, ?_, ?_⟩
  · have h : chordFlow A 0 0 = id := funext (chordFlow_self A 0)
    rw [h, Set.image_id]
    rfl
  · intro x y
    exact ⟨upperStripHomeomorph A hω, fun u ↦
      ⟨upperStrip_energy A hω u, fun _ ↦ rfl⟩⟩
  · intro x y
    exact ⟨upperModuliHomeomorph A hω,
      fun u ↦ ⟨upperMovingHomeomorph A hω u, upperModuliHomeomorph_mk A hω u, fun _ ↦ rfl⟩,
      upperModuli_evaluation A P hω β₀ β₁⟩
  · intro x y
    exact ⟨upperIsolatedHomeomorph A hω⟩
  · intro x y _ _ k _ weight
    exact upper_count A P hω β₀ β₁ x y weight

end JainFirst.Floer.V4.UpperTransport
