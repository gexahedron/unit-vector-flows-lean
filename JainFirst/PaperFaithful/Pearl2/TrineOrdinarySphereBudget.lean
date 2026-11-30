module

public import JainFirst.Floer.StableDiscs
public import JainFirst.PaperFaithful.Pearl2.TrineMaslovTwoTameBounds
import all JainFirst.Floer.StableDiscs
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.LagrangianBoundaryEnergy

/-! An actual nonconstant sphere exhausts a Maslov-four trine budget. All
actual disk components then have a common value along each connected tree,
including at each of its boundary attachment marks. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped BigOperators ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.OrdinaryMorse

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {J : SmoothAlmostComplexStructure triangleModel TrineProduct}

private theorem sphere_area_zero_of_constant (u : HolomorphicSphere J)
    (h : ∀ x y, u.val x = u.val y) : u.area trineProductForm = 0 := by
  have hconst : (fun w : ℂ ↦ u.val (w : OnePoint ℂ)) = fun _ ↦ u.val OnePoint.infty :=
    funext fun w ↦ h _ _
  rw [HolomorphicSphere.area, hconst]
  calc
    _ = ∫ _ : ℂ, (0 : ℝ) := by
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      simp only [boundaryAreaDensity, mfderivWithin_const]
      exact SmoothBundleForm.eval₂_zero_left trineProductForm (u.val OnePoint.infty) 0
    _ = 0 := by simp

private theorem component_area_nonneg (hJ : trineProductForm.Tames J)
    (c : StableDiscComponent triangle J) : 0 ≤ c.area trineProductForm := by
  cases c with
  | disc d => exact d.area_nonneg hJ
  | sphere u =>
    change 0 ≤ u.area trineProductForm
    by_cases h : ∃ x y, u.val x ≠ u.val y
    · exact (by positivity : (0 : ℝ) ≤ 4 * Real.pi).trans
        (triangleTame_four_pi_le_sphere_area hJ u h)
    · push Not at h
      rw [sphere_area_zero_of_constant u h]

/-- A nonconstant sphere has area at least `4π` and every other actual
component has nonnegative area. At the Maslov-four budget, the sphere has
area exactly `4π` and every other component has area zero. -/
theorem sphere_consumes_fourPi_budget {ι : Type*} [Fintype ι]
    (hJ : trineProductForm.Tames J) (c : ι → StableDiscComponent triangle J)
    (hbudget : (∑ i, (c i).area trineProductForm) ≤ 4 * Real.pi)
    {v : ι} {u : HolomorphicSphere J} (hv : c v = .sphere u)
    (hu : ∃ x y, u.val x ≠ u.val y) :
    u.area trineProductForm = 4 * Real.pi ∧
      ∀ w, w ≠ v → (c w).area trineProductForm = 0 := by
  classical
  let a := fun w ↦ (c w).area trineProductForm
  have hnv : ∀ w, 0 ≤ a w := fun w ↦ component_area_nonneg hJ (c w)
  have hveq : a v = u.area trineProductForm := by simp [a, hv, StableDiscComponent.area]
  have hmin : 4 * Real.pi ≤ a v := hveq.symm ▸ triangleTame_four_pi_le_sphere_area hJ u hu
  have hsplit := Finset.sum_erase_add Finset.univ a (Finset.mem_univ v)
  have hnonneg : 0 ≤ ∑ w ∈ Finset.univ.erase v, a w :=
    Finset.sum_nonneg fun w _ ↦ hnv w
  have hsumle : (∑ w, a w) ≤ 4 * Real.pi := hbudget
  refine ⟨hveq.symm.trans (by linarith only [hmin, hsplit, hnonneg, hsumle]), ?_⟩
  intro w hw
  have hle : a w ≤ ∑ j ∈ Finset.univ.erase v, a j :=
    Finset.single_le_sum (fun j _ ↦ hnv j) (Finset.mem_erase.2 ⟨hw, Finset.mem_univ _⟩)
  exact le_antisymm (by linarith only [hle, hmin, hsumle, hsplit]) (hnv w)

/-- The four-π budget applies across all the actual disk and sphere trees
of a pearl configuration. The sphere may occur in any of those trees. -/
theorem discTrees_constantDiscs_of_nonconstantSphere {ι : Type*} [Fintype ι]
    (hJ : trineProductForm.Tames J) (T : ι → MarkedDiscTree triangle J)
    (hbudget : (∑ i, (T i).energy trineProductForm) ≤ 4 * Real.pi)
    {i : ι} {v : Fin ((T i).nodes + 1)} {s : HolomorphicSphere J}
    (hv : (T i).component v = .sphere s) (hs : ∃ x y, s.val x ≠ s.val y) :
    ∀ j w (d : HolomorphicDisc triangleModel triangle J),
      (T j).component w = .disc d → ¬ d.val.Nonconstant := by
  let c : (Σ j : ι, Fin ((T j).nodes + 1)) → StableDiscComponent triangle J :=
    fun x ↦ (T x.1).component x.2
  have hb : (∑ x, (c x).area trineProductForm) ≤ 4 * Real.pi := by
    simpa only [Fintype.sum_sigma, c, MarkedDiscTree.energy] using hbudget
  obtain ⟨_, hzero⟩ := sphere_consumes_fourPi_budget hJ c hb (v := ⟨i, v⟩) hv hs
  intro j w d hd hnc
  have hne : (⟨j, w⟩ : Σ j : ι, Fin ((T j).nodes + 1)) ≠ ⟨i, v⟩ := by
    intro he
    have hc := congrArg c he
    change (T j).component w = (T i).component v at hc
    rw [hd, hv] at hc
    cases hc
  have hz := hzero ⟨j, w⟩ hne
  change ((T j).component w).area trineProductForm = 0 at hz
  rw [hd, StableDiscComponent.area] at hz
  have hpos := triangleTame_two_pi_le_disc_area hJ d hnc
  linarith only [hpos, hz, Real.pi_pos]

private theorem boundary_value_eq_of_discsConstant (T : MarkedDiscTree triangle J)
    (hT : ∀ v (d : HolomorphicDisc triangleModel triangle J),
      T.component v = .disc d → ¬ d.val.Nonconstant)
    (v : Fin (T.nodes + 1)) {z w : OnePoint ℂ}
    (hz : z ∈ (T.component v).boundary) (hw : w ∈ (T.component v).boundary) :
    (T.component v).toFun z = (T.component v).toFun w := by
  cases hc : T.component v with
  | sphere s =>
    rw [hc, StableDiscComponent.boundary] at hz
    exact hz.elim
  | disc d =>
    rw [hc, StableDiscComponent.boundary] at hz hw
    obtain ⟨x, hx, rfl⟩ := hz
    obtain ⟨y, hy, rfl⟩ := hw
    change d.val x = d.val y
    by_contra he
    exact hT v d hc ⟨⟨x, sphere_subset_closedBall hx⟩, ⟨y, sphere_subset_closedBall hy⟩, he⟩

/-- All boundary values of a connected tree with only constant disk maps
are equal to its actual marked value. A sphere subtree cannot separate the
boundary marks because every disk child attaches at a boundary node. -/
theorem discTree_all_boundaryValues_eq_eval (T : MarkedDiscTree triangle J)
    (hT : ∀ v (d : HolomorphicDisc triangleModel triangle J),
      T.component v = .disc d → ¬ d.val.Nonconstant)
    (v : Fin (T.nodes + 1)) (z : (T.component v).boundary) :
    (T.component v).toFun z = T.eval.val := by
  obtain ⟨x, hx⟩ := T.root_disc
  have hroot (w : Fin (T.nodes + 1)) : ∀ y ∈ (T.component w).boundary,
      (T.component w).toFun y = (T.component 0).toFun x := by
    refine Fin.strong_induction_on (motive := fun j ↦ ∀ y ∈ (T.component j).boundary,
      (T.component j).toFun y = (T.component 0).toFun x) ?_ w
    intro j ih y hy
    rcases eq_or_ne j 0 with rfl | hj
    · exact boundary_value_eq_of_discsConstant T hT 0 hy hx
    obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hj
    have hChild := T.disc_attaches_at_boundary k ⟨y, hy⟩
    have hParent := (T.boundary_iff k).2 hChild
    calc
      (T.component k.succ).toFun y = (T.component k.succ).toFun (T.flag (.inr k)) :=
        boundary_value_eq_of_discsConstant T hT k.succ hy hChild
      _ = (T.component (T.parent k)).toFun (T.flag (.inl k)) := (T.node_eq k).symm
      _ = (T.component 0).toFun x := ih _ (T.parent_lt k) _ hParent
  exact (hroot v z z.property).trans (hroot T.markedVertex T.mark T.mark.property).symm

end JainFirst.PaperFaithful.Pearl2.OrdinaryMorse
