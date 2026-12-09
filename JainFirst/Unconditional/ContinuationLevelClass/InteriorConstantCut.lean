module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.Piecewise

/-!
# The two genuine maps obtained by cutting a constant interior seam

No analytic map is substituted for either piece. The original inside is
literally retained on its whole ball and is exactly constant near
infinity. The original outside is retained and the deleted inside is
filled by the same mark. These are the maps to compare to the two
actual smooth limits using their native (unreparametrized) windows.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem frontier_preimage_Iic_radius {X : Type*} [TopologicalSpace X]
    (r : C(X,ℝ)) (c : ℝ) :
    frontier (r ⁻¹' Iic c) ⊆ r ⁻¹' {c} := by
  have hC : IsClosed (r ⁻¹' Iic c) := isClosed_Iic.preimage r.continuous
  have hO : IsOpen (r ⁻¹' Iio c) := isOpen_Iio.preimage r.continuous
  intro x hx
  have hx₀ : r x ≤ c := by
    simpa only [hC.closure_eq, mem_preimage, mem_Iic] using hx.1
  have hx₁ : ¬ r x < c := fun h ↦ hx.2
    ((interior_maximal (preimage_mono Iio_subset_Iic_self) hO) h)
  exact le_antisymm hx₀ (le_of_not_gt hx₁)

/-- Cap each side of a constant seam with the same physical attaching
value. Every point of the kept piece, including its boundary, is left
literally equal to the original cut map. -/
theorem exists_interior_pinch_complementary_fills {X M : Type*}
    [TopologicalSpace X] [TopologicalSpace M]
    (g : C(X,M)) (r : C(X,ℝ)) (c : ℝ) (p : M)
    (hSeam : ∀ x, r x = c → g x = p) :
    ∃ inside outside : C(X,M),
      (∀ x, r x ≤ c → inside x = g x ∧ outside x = p) ∧
      ∀ x, c ≤ r x → inside x = p ∧ outside x = g x := by
  classical
  let B := r ⁻¹' Iic c
  have hB : ∀ x ∈ frontier B, g x = p :=
    fun x hx ↦ hSeam x (frontier_preimage_Iic_radius r c hx)
  let inside : C(X,M) :=
    ⟨B.piecewise g (fun _ ↦ p),
      g.continuous.piecewise hB continuous_const⟩
  let outside : C(X,M) :=
    ⟨B.piecewise (fun _ ↦ p) g,
      continuous_const.piecewise (fun x hx ↦ (hB x hx).symm) g.continuous⟩
  refine ⟨inside,outside,?_,?_⟩
  · intro x hx
    change B.piecewise g (fun _ ↦ p) x = g x ∧ B.piecewise (fun _ ↦ p) g x = p
    rw [piecewise_eq_of_mem B _ _ hx,piecewise_eq_of_mem B _ _ hx]
    exact ⟨rfl,rfl⟩
  · intro x hx
    change B.piecewise g (fun _ ↦ p) x = p ∧ B.piecewise (fun _ ↦ p) g x = g x
    by_cases h : x ∈ B
    · have he := hSeam x (h.antisymm hx)
      rw [piecewise_eq_of_mem B _ _ h,piecewise_eq_of_mem B _ _ h]
      exact ⟨he,he.symm⟩
    · rw [piecewise_eq_of_notMem B _ _ h,piecewise_eq_of_notMem B _ _ h]
      exact ⟨rfl,rfl⟩

/-- In the *literal* complex source, the compactly supported inside
piece extends continuously to the actual one-point compactification,
with the expected physical value at infinity. No reflection or
orientation-changing coordinate change takes place. -/
theorem exists_interior_pinch_filled_sphere {M : Type*} [TopologicalSpace M]
    (g : C(ℂ,M)) (z₀ : ℂ) (c : ℝ) (p : M)
    (hSeam : ∀ z, ‖z-z₀‖ = c → g z = p) :
    ∃ sphere : C(OnePoint ℂ,M), ∃ outside : C(ℂ,M),
      sphere OnePoint.infty = p ∧
      (∀ z : ℂ, ‖z-z₀‖ ≤ c → sphere z = g z ∧ outside z = p) ∧
      ∀ z : ℂ, c ≤ ‖z-z₀‖ → sphere z = p ∧ outside z = g z := by
  let r : C(ℂ,ℝ) := ⟨fun z ↦ ‖z-z₀‖, (continuous_id.sub continuous_const).norm⟩
  obtain ⟨inside,outside,hIn,hOut⟩ := exists_interior_pinch_complementary_fills g r c p hSeam
  have hev : ∀ᶠ z : ℂ in coclosedCompact ℂ, inside z = p := by
    refine Filter.mem_of_superset ((isCompact_closedBall z₀ c).compl_mem_coclosedCompact_of_isClosed
      isClosed_closedBall) ?_
    intro z hz
    have hz' : c < ‖z-z₀‖ := by simpa only [mem_compl_iff,mem_closedBall,dist_eq_norm,not_le] using hz
    exact (hOut z hz'.le).1
  let sphere := OnePoint.continuousMapMk inside p (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  exact ⟨sphere,outside,rfl,hIn,hOut⟩

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_interior_pinch_complementary_fills' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_interior_pinch_complementary_fills

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_interior_pinch_filled_sphere' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_interior_pinch_filled_sphere
