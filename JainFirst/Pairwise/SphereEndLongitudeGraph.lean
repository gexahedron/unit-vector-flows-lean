module

public import JainFirst.Pairwise.SphereEndHeightShear
public import Mathlib.Topology.Order.MonotoneContinuity
public import Mathlib.Order.Hom.Set
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# The globally smooth longitude graph and its rotation Hamiltonian primitive

A shear choice exists for the actual outgoing arc. Its height is a smooth
increasing diffeomorphism of the real line. Reparametrizing by that height
gives a smooth angle function, constant on both vertical tails, and a smooth
primitive for the opposite-rotation Hamiltonian.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace JainFirst.Pairwise.GraphTrace

/-- Actual positive-height shear data, whose existence is proved below. -/
structure SphereEndShearData (R : ℝ) where
  angularParameter : ℝ
  scale : ℝ
  parameter_gt_one : 1 < angularParameter
  scale_pos : 0 < scale
  height_deriv_pos : ∀ d, 0 < deriv (sphereEndShearedHeight R angularParameter scale) d
  lower_tail : ∀ d, d ≤ -1 → sphereEndShearedHeight R angularParameter scale d = d
  upper_tail : ∀ d, Real.pi + 1 ≤ d →
    sphereEndShearedHeight R angularParameter scale d = d - Real.pi

theorem exists_sphereEndShearData {R : ℝ} (hR : 0 < R) (hsmall : 4 * R < 1 / 2) :
    Nonempty (SphereEndShearData R) := by
  obtain ⟨a, ha, ε₀, hε₀, hshear⟩ := exists_sphereEndHeightShear hR hsmall
  obtain ⟨hpos, _, hlower, hupper⟩ := hshear (ε₀ / 2) (by linarith) (by linarith)
  exact ⟨⟨a, ε₀ / 2, ha, by linarith, hpos, hlower, hupper⟩⟩

namespace SphereEndShearData

variable {R : ℝ} (D : SphereEndShearData R)

def height : ℝ → ℝ := sphereEndShearedHeight R D.angularParameter D.scale

theorem contDiff_height : ContDiff ℝ ∞ D.height :=
  contDiff_sphereEndShearedHeight D.parameter_gt_one R D.scale

theorem strictMono_height : StrictMono D.height := strictMono_of_deriv_pos D.height_deriv_pos

/-- Fixed linear tails give surjectivity, not merely a local inverse. -/
theorem height_surjective : Function.Surjective D.height := by
  intro H
  let lo := min (-2 : ℝ) H
  let hi := max (Real.pi + 2) (H + Real.pi)
  have hlo : lo ≤ -1 := by
    dsimp [lo]
    linarith [min_le_left (-2 : ℝ) H]
  have hhi : Real.pi + 1 ≤ hi := by
    dsimp [hi]
    linarith [le_max_left (Real.pi + 2) (H + Real.pi)]
  have horder : lo ≤ hi := by
    dsimp [lo, hi]
    linarith [min_le_left (-2 : ℝ) H,
      le_max_left (Real.pi + 2) (H + Real.pi), Real.pi_pos]
  have hH : H ∈ Icc (D.height lo) (D.height hi) := by
    change D.height lo ≤ H ∧ H ≤ D.height hi
    rw [show D.height lo = lo from D.lower_tail lo hlo,
      show D.height hi = hi - Real.pi from D.upper_tail hi hhi]
    constructor
    · exact min_le_right _ _
    · dsimp [hi]
      linarith [le_max_right (Real.pi + 2) (H + Real.pi)]
  obtain ⟨d, _, he⟩ := intermediate_value_Icc horder D.contDiff_height.continuous.continuousOn hH
  exact ⟨d, he⟩

/-- The actual height reparametrization, with its globally defined inverse. -/
def heightHomeomorph : ℝ ≃ₜ ℝ :=
  (D.strictMono_height.orderIsoOfSurjective D.height D.height_surjective).toHomeomorph

@[simp] theorem heightHomeomorph_apply (d : ℝ) : D.heightHomeomorph d = D.height d := rfl

theorem contDiff_heightHomeomorph_symm : ContDiff ℝ ∞ (D.heightHomeomorph.symm : ℝ → ℝ) := by
  apply D.heightHomeomorph.contDiff_symm_deriv
    (f' := deriv D.height) (fun d ↦ (D.height_deriv_pos d).ne')
  · intro d
    exact (D.contDiff_height.differentiable (by simp)).differentiableAt.hasDerivAt
  · exact D.contDiff_height

/-- The smoothed longitude written as a globally smooth function of the new height. -/
def longitudeGraph (H : ℝ) : ℝ :=
  sphereEndLongitude R (D.heightHomeomorph.symm H)

theorem contDiff_longitudeGraph : ContDiff ℝ ∞ D.longitudeGraph :=
  (contDiff_sphereEndLongitude R).comp D.contDiff_heightHomeomorph_symm

@[simp] theorem longitudeGraph_height (d : ℝ) :
    D.longitudeGraph (D.height d) = sphereEndLongitude R d := by
  exact congrArg (sphereEndLongitude R) (D.heightHomeomorph.symm_apply_apply d)

theorem longitudeGraph_lower {H : ℝ} (hH : H ≤ -1) (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) : D.longitudeGraph H = 0 := by
  have hminus : D.height (-1) = -1 := D.lower_tail _ le_rfl
  have hinv : D.heightHomeomorph.symm H ≤ -1 := by
    apply D.strictMono_height.le_iff_le.mp
    change D.heightHomeomorph (D.heightHomeomorph.symm H) ≤ D.height (-1)
    rw [D.heightHomeomorph.apply_symm_apply, hminus]
    exact hH
  exact sphereEndLongitude_lower hR hsmall hinv

theorem longitudeGraph_upper {H : ℝ} (hH : 1 ≤ H) (hR : 0 < R)
    (hsmall : 4 * R < 1 / 2) : D.longitudeGraph H = Real.pi := by
  have hplus : D.height (Real.pi + 1) = 1 := by
    rw [show D.height (Real.pi + 1) = (Real.pi + 1) - Real.pi from D.upper_tail _ le_rfl]
    ring
  have hinv : Real.pi + 1 ≤ D.heightHomeomorph.symm H := by
    apply D.strictMono_height.le_iff_le.mp
    change D.height (Real.pi + 1) ≤ D.heightHomeomorph (D.heightHomeomorph.symm H)
    rw [D.heightHomeomorph.apply_symm_apply, hplus]
    exact hH
  exact sphereEndLongitude_upper hR hsmall hinv

/-- A globally smooth primitive for the Hamiltonian rotating the sphere
factors in opposite directions. -/
def rotationPrimitive (H : ℝ) : ℝ := ∫ t in (0 : ℝ)..H, D.longitudeGraph t

theorem hasDerivAt_rotationPrimitive (H : ℝ) :
    HasDerivAt D.rotationPrimitive (D.longitudeGraph H) H :=
  intervalIntegral.integral_hasDerivAt_right
    (D.contDiff_longitudeGraph.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 H)
    D.contDiff_longitudeGraph.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    D.contDiff_longitudeGraph.continuous.continuousAt

theorem contDiff_rotationPrimitive : ContDiff ℝ ∞ D.rotationPrimitive := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun H ↦ (D.hasDerivAt_rotationPrimitive H).differentiableAt, ?_⟩
  have he : deriv D.rotationPrimitive = D.longitudeGraph :=
    funext fun H ↦ (D.hasDerivAt_rotationPrimitive H).deriv
  rw [he]
  exact D.contDiff_longitudeGraph

end SphereEndShearData

end JainFirst.Pairwise.GraphTrace
