module

public import JainFirst.Floer.V4.PairExistence.ChordFlowFamily
public import JainFirst.Floer.V4.PairExistence.ChordFlowEnergy
import all JainFirst.Floer.Strip

/-!
# Untwisting a native Hamiltonian strip as a native strip with zero Hamiltonian

The actual reversed Hamiltonian time map produces a native strip for a zero
Hamiltonian with the jointly smooth pulled family, and with the actual time-one
preimage of the upper support. Its prescribed chords are the constant maps at
the original initial chord points.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  (P : StripData form) (hform : form.IsSymplectic)

include hform

/-- Zero-Hamiltonian strip datum carrying the exact pulled family. -/
@[expose]
def chordFlowStraightenedData : StripData form where
  hamiltonian := ⟨fun _ ↦ 0, contMDiff_const⟩
  complexStructure := chordFlowPulledFamily P hform.isNondegenerate
  tame t x v hv := by
    rw [chordFlowPulledFamily_apply]
    exact (chordFlowPulledStructure_compatible P hform x t).1 v hv
  invariant t x v w := by
    rw [chordFlowPulledFamily_apply, chordFlowPulledFamily_apply]
    exact (chordFlowPulledStructure_compatible P hform x t).2 v w

variable {L₀ L₁ : Set M}
variable {P}

private theorem chordFlowStraightenedData_timeDerivative
    (v : C(ChordInterval × ChordInterval, M)) (z : ℝ × ℝ) :
    stripTimeDerivative (chordFlowStraightenedData P hform) v z =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap v) z (0, 1) := by
  unfold stripTimeDerivative
  rw [show (fun x ↦ (chordFlowStraightenedData P hform).hamiltonian (z.2, x)) =
        fun _ ↦ 0 from rfl, SmoothTwoForm.hamiltonianVectorField_const]
  exact sub_zero _

/-- A moving-frame chord is the constant native chord at the actual initial point. -/
def chordFlowStraightenedChord (g : HamiltonianChord P L₀ L₁) :
    HamiltonianChord (chordFlowStraightenedData P hform) L₀ (chordFlow P 0 1 ⁻¹' L₁) := by
  have h₁ : chordFlow P 0 1 (g.val chordStart) ∈ L₁ := by
    rw [chord_eq_flow P hform.isNondegenerate g chordFinish]
    exact g.property.2.1
  refine ⟨ContinuousMap.const _ (g.val chordStart), g.property.1, h₁,
    contMDiff_const.contMDiffOn, fun t _ ↦ ?_⟩
  rw [show (fun x ↦ (chordFlowStraightenedData P hform).hamiltonian (t, x)) = fun _ ↦ 0 from rfl,
    SmoothTwoForm.hamiltonianVectorField_const]
  change mfderiv 𝓘(ℝ) I (fun _ : ℝ ↦ g.val chordStart) t (1 : ℝ) = 0
  rw [mfderiv_const]
  rfl

theorem chordFlowStraightenedChord_apply (g : HamiltonianChord P L₀ L₁) (t : ChordInterval) :
    (chordFlowStraightenedChord hform g).val t = g.val chordStart := by
  unfold chordFlowStraightenedChord
  rfl

/-- The full native straightened strip, with the same compatible form and its exact
transported equation, boundary conditions, and chord limits. -/
def chordFlowStraightenedStrip {input output : HamiltonianChord P L₀ L₁}
    (u : Strip P input output) :
    Strip (chordFlowStraightenedData P hform) (chordFlowStraightenedChord hform input)
      (chordFlowStraightenedChord hform output) where
  map := chordFlowStraightenedMap hform.isNondegenerate u
  atOutput t := (chordFlowStraightenedMap_atOutput hform.isNondegenerate u t).trans
    (chordFlowStraightenedChord_apply hform output t).symm
  atInput t := (chordFlowStraightenedMap_atInput hform.isNondegenerate u t).trans
    (chordFlowStraightenedChord_apply hform input t).symm
  atLower := chordFlowStraightenedMap_atLower hform.isNondegenerate u
  atUpper := chordFlowStraightenedMap_atUpper hform.isNondegenerate u
  smooth := chordFlowStraightenedMap_smooth hform.isNondegenerate u
  equation z hz := by
    rw [chordFlowStraightenedData_timeDerivative]
    change Add.add (α := E) _ ((chordFlowPulledFamily P hform.isNondegenerate).tangentEndomorphism
      _ _) = 0
    rw [chordFlowPulledFamily_apply]
    exact chordFlowStraightenedMap_equation hform.isNondegenerate u hz
  finiteEnergy := by
    unfold stripDensity
    simp_rw [chordFlowStraightenedData_timeDerivative]
    exact chordFlowStraightenedMap_finiteEnergy P hform u

/-- The straightened strip is stationary exactly when the original strip is stationary. -/
theorem chordFlowStraightenedStrip_nonstationary_iff {input output : HamiltonianChord P L₀ L₁}
    (u : Strip P input output) :
    (chordFlowStraightenedStrip hform u).Nonstationary ↔ u.Nonstationary := by
  have h (r s : ℝ) (t : ChordInterval) :
      (chordFlowStraightenedStrip hform u).map (stripParameter r, t) =
        (chordFlowStraightenedStrip hform u).map (stripParameter s, t) ↔
      u.map (stripParameter r, t) = u.map (stripParameter s, t) := by
    change chordFlow P t.val 0 (u.map (stripParameter r, t)) =
      chordFlow P t.val 0 (u.map (stripParameter s, t)) ↔ _
    constructor
    · intro heq
      have h' := congrArg (chordFlow P 0 t.val) heq
      simpa only [chordFlow_trans P hform.isNondegenerate, chordFlow_self] using h'
    · exact congrArg (chordFlow P t.val 0)
  unfold Strip.Nonstationary
  exact exists_congr fun r ↦ exists_congr fun s ↦ exists_congr fun t ↦ not_congr (h r s t)

end JainFirst.Floer.V4
