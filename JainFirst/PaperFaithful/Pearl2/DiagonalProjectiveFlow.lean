module

public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveCells

/-!
# The explicit diagonal projective flow

The complete action and its affine-coordinate transition formula occur
on the actual real projective manifold used by the trine.
-/

public noncomputable section

open Function Matrix Projectivization Set TauCeti Topology
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

abbrev ProjectiveTrine := ℙ ℝ (Fin 4 → ℝ)

@[expose] def weight (k : Fin 4) : ℝ := k.val

@[expose] def diagonalMap (t : ℝ) : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ where
  toFun v k := Real.exp (-weight k * t) * v k
  map_add' v w := by
    ext k
    simp [mul_add]
  map_smul' a v := by
    ext k
    simp
    ring

theorem diagonalMap_injective (t : ℝ) : Injective (diagonalMap t) := by
  intro v w h
  ext k
  exact mul_left_cancel₀ (Real.exp_ne_zero _) (congrFun h k)

def diagonalAction (t : ℝ) : ProjectiveTrine → ProjectiveTrine :=
  Projectivization.map (diagonalMap t) (diagonalMap_injective t)

theorem diagonalAction_mk (t : ℝ) (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    diagonalAction t (Projectivization.mk ℝ v hv) =
      Projectivization.mk ℝ (diagonalMap t v) (by
        intro h
        exact hv ((diagonalMap_injective t) (h.trans (map_zero _).symm))) := by
  apply Projectivization.map_mk

theorem diagonalAction_affineOpen (k : Fin 4) (t : ℝ) (q : ProjectiveTrine) :
    diagonalAction t q ∈ affineOpen k ↔ q ∈ affineOpen k := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [diagonalAction_mk, mk_mem_affineOpen_iff, mk_mem_affineOpen_iff]
    change Real.exp (-weight k * t) * v k ≠ 0 ↔ v k ≠ 0
    exact ⟨fun h hz ↦ h (by simp [hz]), fun h ↦ mul_ne_zero (Real.exp_ne_zero _) h⟩

theorem diagonalAction_chart (k : Fin 4) (t : ℝ) (q : ProjectiveTrine) (j : Fin 3) :
    affineChart k (diagonalAction t q) j =
      Real.exp ((weight k - weight (k.succAbove j)) * t) * affineChart k q j := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [diagonalAction_mk, affineChart_mk, affineChart_mk]
    change (Real.exp (-weight (k.succAbove j) * t) * v (k.succAbove j)) /
      (Real.exp (-weight k * t) * v k) =
        Real.exp ((weight k - weight (k.succAbove j)) * t) * (v (k.succAbove j) / v k)
    rw [mul_div_mul_comm, ← Real.exp_sub]
    congr 2
    ring

private theorem diagonalAction_zero (q : ProjectiveTrine) : diagonalAction 0 q = q := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [diagonalAction_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext k
    simp [diagonalMap]

private theorem diagonalAction_add (t u : ℝ) (q : ProjectiveTrine) :
    diagonalAction (t + u) q = diagonalAction t (diagonalAction u q) := by
  induction q using Projectivization.ind with
  | h v hv =>
    rw [diagonalAction_mk, diagonalAction_mk, diagonalAction_mk, mk_eq_mk_iff']
    refine ⟨1, ?_⟩
    ext k
    simp [diagonalMap, mul_add, Real.exp_add, mul_assoc]

theorem diagonalAction_continuous : Continuous (uncurry diagonalAction) := by
  apply continuous_iff_continuousAt.2
  intro a
  obtain ⟨k, hk⟩ := exists_mem_affineOpen a.2
  have hchart : ContinuousAt (affineChart (K := ℝ) k) a.2 :=
    (continuousOn_affineChart k).continuousAt ((isOpen_affineOpen k).mem_nhds hk)
  let χ (p : ℝ × ProjectiveTrine) : Fin 3 → ℝ :=
    fun j ↦ Real.exp ((weight k - weight (k.succAbove j)) * p.1) * affineChart k p.2 j
  have hχ : ContinuousAt χ a := by
    apply continuousAt_pi.2
    intro j
    have he : Continuous (fun p : ℝ × ProjectiveTrine ↦
        Real.exp ((weight k - weight (k.succAbove j)) * p.1)) := by fun_prop
    have hv := (continuous_apply j).continuousAt.comp (hchart.comp continuous_snd.continuousAt)
    exact he.continuousAt.mul hv
  apply ((continuous_affineChart_symm k).continuousAt.comp hχ).congr_of_eventuallyEq
  filter_upwards [continuous_snd.continuousAt.eventually ((isOpen_affineOpen k).mem_nhds hk)] with p hp
  have hQ : diagonalAction p.1 p.2 ∈ affineOpen k := (diagonalAction_affineOpen k p.1 p.2).2 hp
  change diagonalAction p.1 p.2 = (affineChart k).symm (χ p)
  have hc : χ p = affineChart k (diagonalAction p.1 p.2) :=
    funext fun j ↦ (diagonalAction_chart k p.1 p.2 j).symm
  rw [hc, (affineChart k).left_inv (by rwa [affineChart_source])]

/-- The actual globally specified complete projective action. -/
def diagonalFlow : Flow ℝ ProjectiveTrine where
  toFun := diagonalAction
  cont' := diagonalAction_continuous
  map_add' := diagonalAction_add
  map_zero' := diagonalAction_zero

theorem diagonalFlow_chart (k : Fin 4) (t : ℝ) (q : ProjectiveTrine) (j : Fin 3) :
    affineChart k (diagonalFlow t q) j =
      Real.exp ((weight k - weight (k.succAbove j)) * t) * affineChart k q j :=
  diagonalAction_chart k t q j

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse
