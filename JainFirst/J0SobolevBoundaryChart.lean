module

public import JainFirst.DiscSobolevBoundaryChart
import all JainFirst.DiscLinearization
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Sobolev boundary charts at arbitrary regular defining-map loops

A smooth family of surjective linear maps has smooth local right inverses, by
inverting its composition with one fixed right inverse. A smooth partition of unity
glues these on any closed parameter set, since the right-inverse equations are affine.
Thus the defining-map Sobolev chart theorem does not require a supplied family of
right inverses, and does not require the special rotational form of an explicit disc.

The theorem is in a fixed complex target chart. Constructing compatible target-bundle
charts along a disc whose image crosses the sphere charts remains a separate step.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- On a closed parameter set, a smooth surjective family has a globally smooth family
which is a right inverse on that set. Values away from the closed set are unrestricted. -/
theorem exists_smooth_rightInverse_on_isClosed (T : ℂ → E →L[ℝ] G)
    (hT : ContDiff ℝ ∞ T) {C : Set ℂ} (hC : IsClosed C)
    (hsurj : ∀ z ∈ C, Function.Surjective (T z)) :
    ∃ R : ℂ → G →L[ℝ] E, ContDiff ℝ ∞ R ∧
      ∀ z ∈ C, (T z).comp (R z) = ContinuousLinearMap.id ℝ G := by
  classical
  let t (z : ℂ) : Set (G →L[ℝ] E) :=
    if z ∈ C then {R | (T z).comp R = ContinuousLinearMap.id ℝ G} else univ
  have ht : ∀ z, Convex ℝ (t z) := by
    intro z
    by_cases hz : z ∈ C
    · simp only [t, ite_eq_left hz]
      intro A hA B hB a b _ _ hab
      apply ContinuousLinearMap.ext
      intro v
      change T z (a • A v + b • B v) = v
      have ha := DFunLike.congr_fun hA v
      have hb := DFunLike.congr_fun hB v
      change T z (A v) = v at ha
      change T z (B v) = v at hb
      rw [map_add, map_smul, map_smul, ha, hb, ← add_smul, hab, one_smul]
    · simpa only [t, ite_eq_right hz] using (convex_univ : Convex ℝ (univ : Set (G →L[ℝ] E)))
  have hloc : ∀ z : ℂ, ∃ U ∈ 𝓝 z, ∃ g : ℂ → G →L[ℝ] E,
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, G →L[ℝ] E) ∞ g U ∧ ∀ y ∈ U, g y ∈ t y := by
    intro z
    by_cases hz : z ∈ C
    · obtain ⟨A, hA⟩ := (T z).exists_rightInverse_of_surjective
        (LinearMap.range_eq_top.2 (hsurj z hz))
      let F (y : ℂ) := (T y).comp A
      have hF : ContDiff ℝ ∞ F := hT.clm_comp contDiff_const
      let U := {y | (F y).IsInvertible}
      have hU : IsOpen U :=
        ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage hF.continuous
      have hzU : z ∈ U := by
        change ((T z).comp A).IsInvertible
        rw [hA]
        exact ⟨ContinuousLinearEquiv.refl ℝ G, rfl⟩
      refine ⟨U, hU.mem_nhds hzU, fun y ↦ A.comp (F y).inverse, ?_, ?_⟩
      · apply contMDiffOn_iff_contDiffOn.2
        apply contDiffOn_const.clm_comp
        intro y hy
        exact ((hy : (F y).IsInvertible).contDiffAt_map_inverse.comp y
          hF.contDiffAt).contDiffWithinAt
      · intro y hy
        by_cases hyC : y ∈ C
        · simp only [t, ite_eq_left hyC, mem_ofPred_eq]
          rw [← ContinuousLinearMap.comp_assoc]
          exact (hy : (F y).IsInvertible).self_comp_inverse
        · simp only [t, ite_eq_right hyC, mem_univ]
    · refine ⟨Cᶜ, hC.isOpen_compl.mem_nhds hz, fun _ ↦ 0, contMDiffOn_const, ?_⟩
      intro y hy
      simp only [t, ite_eq_right hy, mem_univ]
  obtain ⟨R, hR⟩ := exists_contMDiffMap_forall_mem_convex_of_local 𝓘(ℝ, ℂ) ht hloc
  refine ⟨R, contMDiff_iff_contDiff.1 R.contMDiff, fun z hz ↦ ?_⟩
  simpa only [t, ite_eq_left hz, mem_ofPred_eq] using hR z

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [FiniteDimensional ℝ V]
  {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Any smooth loop of regular points of a smooth defining map has a normalized `C¹`
Sobolev boundary chart. The loop need not be a rotation of a preferred disc. -/
theorem exists_boundaryChart_of_regular_definingMap (hp : 2 < p) (m : V → G)
    (hm : ContDiff ℝ ∞ m) (b : ℂ → V) (hb : ContDiff ℝ ∞ b)
    (a : boundaryMapSet hp {x | m x = 0})
    (ha : ∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = b z)
    (hsurj : ∀ w : Circle, Function.Surjective (fderiv ℝ m (b w))) :
    ∃ e : OpenPartialHomeomorph
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker))
        (boundaryMapSet hp {x | m x = 0}),
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker)).subtypeL 0 := by
  have hT : ContDiff ℝ ∞ (fun z ↦ fderiv ℝ m (b z)) :=
    (hm.fderiv_right (by simp)).comp hb
  obtain ⟨R, hR, hRI⟩ := exists_smooth_rightInverse_on_isClosed _ hT isClosed_sphere
    (fun z hz ↦ hsurj ⟨z, hz⟩)
  exact exists_boundaryChart_of_definingMap hp m hm b (hb.of_le (by simp)) a ha
    R (hR.of_le (by simp)) (fun w ↦ hRI w w.2)

/-- A smooth disc with regular defining-map boundary automatically supplies both its
Sobolev base map and its normalized boundary chart. No Sobolev representative or
right-inverse family is an additional premise. -/
theorem exists_boundaryChart_at_regular_definingMap (hp : 2 < p) (m : V → G)
    (hm : ContDiff ℝ ∞ m) (b : ℂ → V) (hb : ContDiff ℝ ∞ b)
    (hboundary : ∀ w : Circle, m (b w) = 0)
    (hsurj : ∀ w : Circle, Function.Surjective (fderiv ℝ m (b w))) :
    ∃ (a : boundaryMapSet hp {x | m x = 0})
      (e : OpenPartialHomeomorph
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker))
        (boundaryMapSet hp {x | m x = 0})),
      (∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = b z) ∧
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source ∧
      HasFDerivAt (fun ξ ↦ (e ξ).1)
        (boundaryModel hp (fun w ↦ (fderiv ℝ m (b w)).ker)).subtypeL 0 := by
  obtain ⟨u, hu, -⟩ := exists_of_contDiff (p := (p : ℝ≥0∞)) (hb.of_le (by simp))
  have hrep (z : closedBall (0 : ℂ) 1) : representativeL hp u z = b z :=
    representativeL_eq_of_ae_eq hp u hb.continuous.continuousOn hu z
  let a : boundaryMapSet hp {x | m x = 0} := ⟨u, fun w ↦ by
    change m (representativeL hp u (circleInclusion w)) = 0
    rw [hrep]
    exact hboundary w⟩
  obtain ⟨e, h0, hbase, hC, hlin⟩ :=
    exists_boundaryChart_of_regular_definingMap hp m hm b hb a hrep hsurj
  exact ⟨a, e, hrep, h0, hbase, hC, hlin⟩

end JainFirst.DiscSobolev
