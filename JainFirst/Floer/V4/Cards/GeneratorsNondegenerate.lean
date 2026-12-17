module

public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import TauCeti.Geometry.Manifold.MFDeriv.LocalInjectivity
public import Mathlib.Topology.DiscreteSubset
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Finiteness from the linearized endpoint equation

For parametrizations `i₀` and `i₁` of the two compact boundary supports, the endpoint
equation is `chordFlow D 0 1 (i₀ a) = i₁ b`. Its linearization in a common target
chart is the usual difference of the transported and terminal tangent maps.
Injectivity of this linearization is an explicit nondegeneracy condition. The existing
manifold local-injectivity theorem isolates every solution; compactness then proves
finiteness of the actual chords, without postulating ODE uniqueness or finite fibres.

Existence of perturbations satisfying this condition, and parametrizations for each
graph brane, remain separate geometric obligations. The theorem applies to the pair
data of any fixed common Floer datum; it makes no private replacement of that datum.
-/

public noncomputable section

open Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (D : StripData form) (hform : form.IsNondegenerate)
  {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
  (i₀ : A → M) (i₁ : B → M)

/-- The actual time-one coincidence equation in boundary parametrizations. -/
def chordEndpointPairs : Set (A × B) :=
  {p | chordFlow D 0 1 (i₀ p.1) = i₁ p.2}

/-- Read the endpoint equation in one common target chart at a proposed solution.
At a solution its derivative is the difference of the two tangent maps. -/
def chordEndpointDifference (p q : A × B) : E :=
  extChartAt I (i₁ p.2) (chordFlow D 0 1 (i₀ q.1)) -
    extChartAt I (i₁ p.2) (i₁ q.2)

variable {E₀ H₀ E₁ H₁ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [FiniteDimensional ℝ E₀] [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [ChartedSpace H₀ A] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [FiniteDimensional ℝ E₁] [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [ChartedSpace H₁ B]

/-- Nondegeneracy is zero kernel of the linearized actual endpoint equation, in the
common chart at each solution. It is a hypothesis, not a stored theorem field. -/
def NondegenerateChordEndpoints : Prop :=
  ∀ p ∈ chordEndpointPairs D i₀ i₁,
    Injective (mfderiv (I₀.prod I₁) 𝓘(ℝ, E) (chordEndpointDifference D i₀ i₁ p) p)

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M] in
/-- A nondegenerate endpoint solution is isolated among the actual endpoint pairs. -/
theorem isDiscrete_chordEndpointPairs
    (hnd : NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) D i₀ i₁) :
    IsDiscrete (chordEndpointPairs D i₀ i₁) := by
  refine IsDiscrete.of_nhdsWithin fun p hp ↦ ?_
  have h := eventually_ne_of_mfderiv_injective (hnd p hp)
  obtain ⟨U, hU, hneq⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp h
  apply le_pure_iff.mpr
  apply mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
  refine ⟨U, hU, fun q hq ↦ ?_⟩
  by_contra hqp
  apply hneq ⟨hq.1, hqp⟩
  have hp' : chordEndpointDifference D i₀ i₁ p p = 0 := by
    change chordFlow D 0 1 (i₀ p.1) = i₁ p.2 at hp
    simp only [chordEndpointDifference, hp, sub_self]
  have hq' : chordEndpointDifference D i₀ i₁ p q = 0 := by
    have heq : chordFlow D 0 1 (i₀ q.1) = i₁ q.2 := hq.2
    simp only [chordEndpointDifference, heq, sub_self]
  exact hq'.trans hp'.symm

include hform

omit [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]
  [ChartedSpace H₀ A] [ChartedSpace H₁ B] in
/-- Continuous compact boundary parametrizations have a compact time-one coincidence set. -/
theorem isCompact_chordEndpointPairs [CompactSpace A] [CompactSpace B]
    (h₀ : Continuous i₀) (h₁ : Continuous i₁) :
    IsCompact (chordEndpointPairs D i₀ i₁) := by
  have hc : Continuous (chordFlow D 0 1) :=
    ((chordFlow_contMDiff D hform).comp
      ((contMDiff_const (c := (0, 1))).prodMk contMDiff_id)).continuous
  exact (isClosed_eq (hc.comp (h₀.comp continuous_fst))
    (h₁.comp continuous_snd)).isCompact

/-- Compactness and nondegeneracy make the actual endpoint coincidence set finite. -/
theorem finite_chordEndpointPairs [CompactSpace A] [CompactSpace B]
    (h₀ : Continuous i₀) (h₁ : Continuous i₁)
    (hnd : NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) D i₀ i₁) :
    (chordEndpointPairs D i₀ i₁).Finite :=
  (isCompact_chordEndpointPairs D hform i₀ i₁ h₀ h₁).finite
    (isDiscrete_chordEndpointPairs D i₀ i₁ hnd)

omit hform [FiniteDimensional ℝ E] [BoundarylessManifold I M] [CompactSpace M]
  [FiniteDimensional ℝ E₀] [FiniteDimensional ℝ E₁]
  [ChartedSpace H₀ A] [ChartedSpace H₁ B] [TopologicalSpace A] [TopologicalSpace B] in
/-- The endpoint set in the ambient manifold is the image of the parametrized
coincidence set. Injectivity of the parametrizations is unnecessary for finiteness. -/
theorem chordInitialPoints_eq_image :
    chordInitialPoints D (range i₀) (range i₁) =
      (fun p : A × B ↦ i₀ p.1) '' chordEndpointPairs D i₀ i₁ := by
  ext p
  constructor
  · rintro ⟨⟨a, rfl⟩, b, hb⟩
    exact ⟨(a, b), hb.symm, rfl⟩
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    exact ⟨⟨a, rfl⟩, b, hab.symm⟩

/-- The actual chord type is finite for compact continuous boundary parametrizations
and nondegenerate linearized time-one endpoint equations. All geometric premises are
explicit and concern this very strip datum. -/
theorem finite_chords_of_nondegenerate_endpoints [CompactSpace A] [CompactSpace B]
    (h₀ : Continuous i₀) (h₁ : Continuous i₁)
    (hnd : NondegenerateChordEndpoints (I₀ := I₀) (I₁ := I₁) D i₀ i₁) :
    Finite (HamiltonianChord D (range i₀) (range i₁)) := by
  have hf := (finite_chordEndpointPairs D hform i₀ i₁ h₀ h₁ hnd).image
    (fun p : A × B ↦ i₀ p.1)
  rw [← chordInitialPoints_eq_image D i₀ i₁] at hf
  let := hf.to_subtype
  exact Finite.of_equiv (chordInitialPoints D (range i₀) (range i₁))
    (chordInitialEquiv D hform).symm

end JainFirst.Floer.V4
