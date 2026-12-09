module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighCorridor
public import JainFirst.PaperFaithful.Pearl2.DiagonalHighIntegralCurves
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMorse
import all JainFirst.PaperFaithful.Pearl2.DiagonalHighMatching

/-! Exact matching and counts for the chosen genuinely adapted complete flow. -/

public noncomputable section

open Function Projectivization Set TauCeti
open scoped Classical ContDiff LinearAlgebra.Projectivization Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

open HighUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

theorem Match.adaptiveFlow_eqOn {i j : Fin 3} (a : Match i j) :
    EqOn (fun t : ℝ ↦ diagonalFlow t (lowerPoint i a.lowerPhase))
      (fun t : ℝ ↦ adaptiveFlow t (lowerPoint i a.lowerPhase)) (Icc 0 a.duration.val) := by
  apply a.diagonalPath_integral.eqOn_of_isPreconnected
    ((adaptiveField_adapted.isMIntegralCurve_flow _).isMIntegralCurveOn _)
    isPreconnected_Icc (left_mem_Icc.2 a.duration.property.le)
    (fun _ _ ↦ BoundarylessManifold.isInteriorPoint)
    (fun _ _ ↦ (adaptiveField_contMDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contMDiffAt)
  simp only [Flow.map_zero_apply]

private theorem AdaptiveMatch.affine_path_formula {i j : Fin 3} (a : AdaptiveMatch i j)
    {t : ℝ} (ht : t ∈ Icc 0 a.duration.val) (k : Fin 3) :
    affineChart (2 : Fin 4) (adaptiveFlow t (lowerPoint i a.lowerPhase)) k =
      affineChart (2 : Fin 4) (diagonalFlow t (lowerPoint i a.lowerPhase)) k := by
  let q := lowerPoint i a.lowerPhase
  let c := weight (2 : Fin 4) - weight ((2 : Fin 4).succAbove k)
  let y (s : ℝ) := affineChart (2 : Fin 4) (adaptiveFlow s q) k
  let g (s : ℝ) := Real.exp (-c * s) * y s
  have hq : q ∈ affineOpen 2 := (lower_pivot_two i _).2 a.axisA_ne_zero
  have hY (s : ℝ) (hs : s ∈ Icc 0 a.duration.val) : HasDerivAt y (c * y s) s := by
    have h := adaptiveFlow_affine_hasDerivAt 2 q hq s k
    have hm := (a.path_corridor hs).mass_small
    rw [projectiveRate_outside _ hm, projectiveRate_outside _ hm] at h
    exact h
  have hG : ∀ s ∈ Ico 0 a.duration.val, HasDerivWithinAt g 0 (Ici s) s := by
    intro s hs
    have hd : HasDerivAt g (Real.exp (-c * s) * (-c * 1) * y s +
        Real.exp (-c * s) * (c * y s)) s :=
      (((hasDerivAt_id s).const_mul (-c)).exp).mul (hY s (mem_Icc_of_Ico hs))
    have hz : Real.exp (-c * s) * (-c * 1) * y s + Real.exp (-c * s) * (c * y s) = 0 := by ring
    exact hz ▸ hd.hasDerivWithinAt
  have hg : ContinuousOn g (Icc 0 a.duration.val) := by
    apply ContinuousOn.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
    exact fun s hs ↦ (hY s hs).continuousAt.continuousWithinAt
  have he := constant_of_has_deriv_right_zero hg hG t ht
  have hval : Real.exp (-c * t) * y t = affineChart (2 : Fin 4) q k := by
    simpa [g, y, Flow.map_zero_apply] using he
  rw [diagonalFlow_chart]
  change y t = Real.exp (c * t) * affineChart (2 : Fin 4) q k
  rw [← hval, ← mul_assoc, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero, one_mul]

/-- Every adapted matching segment has precisely the diagonal trajectory, with its physical time. -/
theorem AdaptiveMatch.diagonalFlow_eqOn {i j : Fin 3} (a : AdaptiveMatch i j) :
    EqOn (fun t : ℝ ↦ adaptiveFlow t (lowerPoint i a.lowerPhase))
      (fun t : ℝ ↦ diagonalFlow t (lowerPoint i a.lowerPhase)) (Icc 0 a.duration.val) := by
  intro t ht
  let q := lowerPoint i a.lowerPhase
  have hq : q ∈ affineOpen 2 := (lower_pivot_two i _).2 a.axisA_ne_zero
  have hA : adaptiveFlow t q ∈ affineOpen 2 := (adaptiveFlow_affineOpen 2 q t).2 hq
  have hD : diagonalFlow t q ∈ affineOpen 2 := (diagonalAction_affineOpen 2 t q).2 hq
  have hEq : affineChart (2 : Fin 4) (adaptiveFlow t q) =
      affineChart (2 : Fin 4) (diagonalFlow t q) := funext (a.affine_path_formula ht)
  have hA' : adaptiveFlow t q ∈ (affineChart (K := ℝ) 2).source := by
    simpa only [affineChart_source] using hA
  have hD' : diagonalFlow t q ∈ (affineChart (K := ℝ) 2).source := by
    simpa only [affineChart_source] using hD
  exact (affineChart (K := ℝ) 2).injOn hA' hD' hEq

/-- The projective carrier is equivalent with every phase and time unchanged. -/
def adaptiveMatchEquiv (i j : Fin 3) : AdaptiveMatch i j ≃ Match i j where
  toFun a := ⟨a.lowerPhase, a.upperPhase, a.duration,
    (a.diagonalFlow_eqOn (right_mem_Icc.2 a.duration.property.le)).symm.trans a.attachment⟩
  invFun a := ⟨a.lowerPhase, a.upperPhase, a.duration,
    (a.adaptiveFlow_eqOn (right_mem_Icc.2 a.duration.property.le)).symm.trans a.attachment⟩
  left_inv a := by cases a; rfl
  right_inv a := by cases a; rfl

theorem adaptiveMatch_card (i j : Fin 3) :
    Nat.card (AdaptiveMatch i j) = if allowedPair i j then 1 else 0 :=
  (Nat.card_congr (adaptiveMatchEquiv i j)).trans (match_card i j)

theorem all_adaptive_matches_card : Nat.card (Σ i : Fin 3, Σ j : Fin 3, AdaptiveMatch i j) = 3 := by
  let e := Equiv.sigmaCongrRight fun i : Fin 3 ↦ Equiv.sigmaCongrRight fun j : Fin 3 ↦ adaptiveMatchEquiv i j
  exact (Nat.card_congr e).trans all_diagonal_matches_card

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
