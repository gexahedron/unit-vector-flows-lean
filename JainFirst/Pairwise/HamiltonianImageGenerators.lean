module

public import JainFirst.Floer.V4.Cards.GeneratorsFlow
public import Mathlib.Topology.ContinuousMap.Compact
import all JainFirst.Floer.V4.Cards.GeneratorsFlow

/-!
# Actual generators on a Hamiltonian image

Evaluating a chord at time one gives an intersection of the actual Hamiltonian
image of the lower support with the upper support. The inverse uses the same
Hamiltonian flow, not a separately chosen path. These identifications apply to
every member of a family of upper supports with one fixed lower Hamiltonian.

This module does not choose a Hamiltonian image transverse to those supports.
That simultaneous transversality and the analytic comparison of the strip
complexes remain separate obligations.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  {form : SmoothTwoForm I M} (D : StripData form) (hform : form.IsNondegenerate)
  {L₀ L₁ : Set M}

include hform

/-- The literal time-one Hamiltonian image of the lower boundary support. -/
def chordFinalPoints (L₀ L₁ : Set M) : Set M :=
  (chordFlow D 0 1 '' L₀) ∩ L₁

/-- The two endpoint descriptions are in bijection by the actual time-one flow. -/
def chordEndpointEquiv : chordInitialPoints D L₀ L₁ ≃ chordFinalPoints D L₀ L₁ where
  toFun p := ⟨chordFlow D 0 1 p.val, ⟨p.val, p.property.1, rfl⟩, p.property.2⟩
  invFun q := ⟨chordFlow D 1 0 q.val, by
    obtain ⟨p, hp, hpq⟩ := q.property.1
    rw [← hpq, chordFlow_trans D hform, chordFlow_self]
    exact hp, by
    change chordFlow D 0 1 (chordFlow D 1 0 q.val) ∈ L₁
    rw [chordFlow_trans D hform, chordFlow_self]
    exact q.property.2⟩
  left_inv p := Subtype.ext (by
    change chordFlow D 1 0 (chordFlow D 0 1 p.val) = p.val
    rw [chordFlow_trans D hform, chordFlow_self])
  right_inv q := Subtype.ext (by
    change chordFlow D 0 1 (chordFlow D 1 0 q.val) = q.val
    rw [chordFlow_trans D hform, chordFlow_self])

/-- The actual endpoint correspondence preserves the subspace topologies. -/
def chordEndpointHomeomorph :
    chordInitialPoints D L₀ L₁ ≃ₜ chordFinalPoints D L₀ L₁ where
  toEquiv := chordEndpointEquiv D hform
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact ((chordFlow_contMDiff D hform).continuous.comp
      ((continuous_const (y := ((0 : ℝ), (1 : ℝ)))).prodMk continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact ((chordFlow_contMDiff D hform).continuous.comp
      ((continuous_const (y := ((1 : ℝ), (0 : ℝ)))).prodMk continuous_subtype_val))

/-- Actual Hamiltonian chords are exactly the intersections with the moved lower
support. This is the generator identification used before comparing complexes. -/
def chordFinalEquiv : HamiltonianChord D L₀ L₁ ≃ chordFinalPoints D L₀ L₁ :=
  (chordInitialEquiv D hform).trans (chordEndpointEquiv D hform)

/-- The identification is literally final evaluation of the original chord. -/
theorem chordFinalEquiv_apply (g : HamiltonianChord D L₀ L₁) :
    (chordFinalEquiv D hform g).val = g.val chordFinish := by
  change chordFlow D 0 1 (g.val chordStart) = g.val chordFinish
  exact chord_eq_flow D hform g chordFinish

/-- Chords and moved-support intersection points have their literal native
topologies. The inverse curve depends continuously on the final point. -/
def chordFinalHomeomorph :
    HamiltonianChord D L₀ L₁ ≃ₜ chordFinalPoints D L₀ L₁ where
  toEquiv := chordFinalEquiv D hform
  continuous_toFun := by
    apply Continuous.subtype_mk
    have h : Continuous (fun g : HamiltonianChord D L₀ L₁ ↦ g.val chordFinish) :=
      (continuous_eval_const chordFinish).comp continuous_subtype_val
    exact h.congr (fun g ↦ (chordFinalEquiv_apply D hform g).symm)
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun p : chordFinalPoints D L₀ L₁ × ChordInterval ↦
      chordFlow D 0 p.2.val (chordFlow D 1 0 p.1.val))
    have hp : Continuous (fun p : chordFinalPoints D L₀ L₁ × ChordInterval ↦
        chordFlow D 1 0 p.1.val) :=
      (chordFlow_contMDiff D hform).continuous.comp
        ((continuous_const (y := ((1 : ℝ), (0 : ℝ)))).prodMk
          (continuous_subtype_val.comp continuous_fst))
    exact (chordFlow_contMDiff D hform).continuous.comp
      ((continuous_const.prodMk (continuous_subtype_val.comp continuous_snd)).prodMk hp)

/-- Final evaluation is faithful before any nondegeneracy or regularity choices. -/
theorem chord_final_injective :
    Injective (fun g : HamiltonianChord D L₀ L₁ ↦ g.val chordFinish) := by
  intro g h he
  apply (chordFinalEquiv D hform).injective
  apply Subtype.ext
  simpa only [chordFinalEquiv_apply] using he

/-- Finite intersection sets give finite actual chord carriers in the original
Hamiltonian datum, without identifying generators by a mere cardinality match. -/
theorem finite_chords_of_finite_finalPoints
    (hfinite : (chordFinalPoints D L₀ L₁).Finite) :
    Finite (HamiltonianChord D L₀ L₁) := by
  let := hfinite.to_subtype
  exact Finite.of_equiv (chordFinalPoints D L₀ L₁) (chordFinalEquiv D hform).symm

/-- A single actual time-one image serves an arbitrary family of upper supports
at the generator level; no pair-dependent replacement of the lower support occurs. -/
def familyChordFinalEquiv {ι : Type} (L : ι → Set M) :
    (Σ i, HamiltonianChord D L₀ (L i)) ≃
      (Σ i, ↥(chordFinalPoints D L₀ (L i))) :=
  Equiv.sigmaCongrRight fun _ ↦ chordFinalEquiv D hform

end JainFirst.Floer.V4
