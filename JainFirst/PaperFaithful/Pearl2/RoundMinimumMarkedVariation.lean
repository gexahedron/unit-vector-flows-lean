module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMinimumTopology
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.RegularityMarked
import all JainFirst.NativeInterface.V2.DiscEndpoints

/-!
# Actual moving-mark configurations towards the minimum

At a fixed physical output evaluation, every actual Maslov-two
two-marked orbit with a minimum input ray admits nearby distinct
marked orbits with the same output evaluation and minimum input.
-/

public noncomputable section

open Complex Filter Function Metric Projectivization Set TauCeti Topology
open JainFirst.Floer JainFirst.NativeInterface.V2
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.RoundUnary

open FirstUnaryMorseBoundary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Φ" => trineShearMorseField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

private theorem isOpen_stable_minimum : IsOpen ((Φ).stableSet p₀) := by
  have h : (Φ).stableSet p₀ = trineShearCoordinates ⁻¹' affineOpen 0 := by
    ext q
    rw [FirstUnaryBreaks.stable_iff_projective, rp3SymmetricField_mem_stableSet_iff]
    exact ⟨And.left, fun hq ↦ ⟨hq, fun j hj ↦ (Fin.not_lt_zero j hj).elim⟩⟩
  rw [h]
  exact (isOpen_affineOpen 0).preimage trineShearCoordinates.continuous

abbrev MinimumMarkedFibre (i : Fin 3) (q : TrineLevel) :=
  {u : TriangleTwoMarkedFibre i q // DiscModuli.eval 1 u.val ∈ (Φ).stableSet p₀}

private def allowedPhases (i : Fin 3) (q : TrineLevel) : Set Circle :=
  {w | w ≠ 1 ∧ triangleDiscBoundaryCircleMap (triangleNormalizedDisc i q).map.val w ∈ (Φ).stableSet p₀}

private theorem allowedPhases_open (i : Fin 3) (q : TrineLevel) : IsOpen (allowedPhases i q) :=
  isOpen_compl_singleton.inter (isOpen_stable_minimum.preimage
    (triangleDiscBoundaryCircleMap (triangleNormalizedDisc i q).map.val).hom.continuous)

private theorem triangleOrbit_continuous (i : Fin 3) (q : TrineLevel) :
    Continuous (triangleTwoMarkedOrbit i q) := by
  have hD : Continuous (triangleTwoMarkedDisc i q) := by
    apply continuous_induced_rng.2
    have hM : Continuous (fun _ : TriangleSecondMark ↦ (triangleNormalizedDisc i q).map.val.closedMap) :=
      continuous_const
    have hP : Continuous (fun w : TriangleSecondMark ↦
        (triangleTwoMarkedDisc i q w).mark.toFun) := by
      apply continuous_pi
      intro j
      fin_cases j
      · exact continuous_const
      · exact continuous_subtype_val
    exact hM.prodMk hP
  exact (continuous_quot_mk.comp hD).subtype_mk (fun w ↦ (triangleTwoMarkedOrbit i q w).property)

private theorem phase_not_one (w : TriangleSecondMark) : (w.val : Circle) ≠ 1 := by
  intro h
  apply w.property
  apply Subtype.ext
  exact (congrArg (fun s : Circle ↦ (s : ℂ)) h).trans firstMark_value.symm

private def rotatePhase (w : Circle) (n : ℕ) : Circle := w * Circle.exp (smallAngle n)

private theorem rotatePhase_tendsto (w : Circle) : Tendsto (rotatePhase w) atTop (𝓝 w) := by
  have h := Circle.exp.continuous.continuousAt.tendsto.comp smallAngle_limit
  have ht := (tendsto_const_nhds (x := w)).mul h
  change Tendsto (fun n : ℕ ↦ w * Circle.exp (smallAngle n)) atTop (𝓝 w)
  simpa only [comp_def, Circle.exp_zero, mul_one] using ht

private theorem rotatePhase_ne (w : Circle) (n : ℕ) : rotatePhase w n ≠ w := by
  intro h
  have hEq : Circle.exp (smallAngle n) = 1 := mul_left_cancel (h.trans (mul_one w).symm)
  have hArg := congrArg (fun p : Circle ↦ (p : ℂ).arg) hEq
  have hLt : -Real.pi < smallAngle n := (neg_lt_zero.2 Real.pi_pos).trans (smallAngle_pos n)
  rw [Circle.arg_exp hLt (smallAngle_lt_pi n).le] at hArg
  exact (smallAngle_pos n).ne' (hArg.trans (by simp))

/-- Every actual Maslov-two orbit with minimum input has a sequence of
distinct nearby genuine orbits in the native map-and-mark quotient.
All representatives retain the normalized disc map and its actual output
mark. The nearby second evaluations support actual minimum half-rays. -/
theorem minimumMarkedFibre_has_nearby_orbits (i : Fin 3) (q : TrineLevel)
    (u : MinimumMarkedFibre i q) :
    ∃ v : ℕ → MinimumMarkedFibre i q,
      (∀ n, v n ≠ u) ∧ Tendsto v atTop (𝓝 u) := by
  let w₀ := triangleTwoMarkedFibreEquiv i q u.val
  have hw₀ : (w₀.val : Circle) ∈ allowedPhases i q := by
    refine ⟨phase_not_one w₀, ?_⟩
    rw [← triangleTwoMarked_secondEvaluation_eq_circle i q u.val]
    exact u.property
  have hlim := rotatePhase_tendsto (w₀.val : Circle)
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (hlim.eventually ((allowedPhases_open i q).mem_nhds hw₀))
  let s (n : ℕ) := N + n
  have hs : StrictMono s := fun _ _ h ↦ Nat.add_lt_add_left h N
  have hn (n : ℕ) : rotatePhase (w₀.val : Circle) (s n) ∈ allowedPhases i q :=
    hN _ (Nat.le_add_right N n)
  let w (n : ℕ) := secondMark (rotatePhase (w₀.val : Circle) (s n)) (hn n).1
  have hW : Tendsto w atTop (𝓝 w₀) := by
    rw [tendsto_subtype_rng]
    change Tendsto (rotatePhase (w₀.val : Circle) ∘ s) atTop (𝓝 (w₀.val : Circle))
    exact hlim.comp hs.tendsto_atTop
  let v (n : ℕ) : MinimumMarkedFibre i q := ⟨triangleTwoMarkedOrbit i q (w n), by
    rw [triangleTwoMarked_secondEvaluation, ← triangleDiscBoundaryCircleMap_apply]
    exact (hn n).2⟩
  have h0 : triangleTwoMarkedOrbit i q w₀ = u.val := by
    apply (triangleTwoMarkedFibreEquiv i q).injective
    rw [triangleTwoMarkedFibreEquiv_orbit]
  refine ⟨v, fun n hEq ↦ ?_, ?_⟩
  · have h := (congrArg Subtype.val hEq).trans h0.symm
    have he := congrArg (triangleTwoMarkedFibreEquiv i q) h
    rw [triangleTwoMarkedFibreEquiv_orbit, triangleTwoMarkedFibreEquiv_orbit] at he
    exact rotatePhase_ne (w₀.val : Circle) (s n) (congrArg Subtype.val he)
  · rw [tendsto_subtype_rng]
    change Tendsto (triangleTwoMarkedOrbit i q ∘ w) atTop (𝓝 u.val)
    rw [← h0]
    exact (triangleOrbit_continuous i q).continuousAt.tendsto.comp hW

end JainFirst.PaperFaithful.Pearl2.RoundUnary
