module

public import JainFirst.DiscFrameTransport
public import JainFirst.DiscSplit
public import JainFirst.DiscLinearization
public import JainFirst.DiscRiemannRoch
import all JainFirst.DiscSplit
import all JainFirst.DiscRotatingLine

/-!
# Boundary generation and regularity of a holomorphically split disc problem

This is the analytic implication in Evans--Lekili, Lemma 2.3.3: if holomorphic
sections generate one boundary fibre, all partial indices are nonnegative.
The splitting here is explicitly a `HolomorphicDiscFrame`, rather than a smooth
gauge. Existence of that frame for an arbitrary homogeneous disc is not asserted.
The conclusion gives surjectivity as well as Fredholmness and the full index.
-/

public noncomputable section

open Complex MeasureTheory Metric Module Set TauCeti
open scoped BigOperators ComplexConjugate ENNReal NNReal unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))] {n : ℕ}

private theorem exists_ne_zero_mem_rotatingLine (k : ℤ) (w : Circle) :
    ∃ c ∈ rotatingLine k w, c ≠ 0 := by
  obtain ⟨t, rfl⟩ := expLoop_surjective w
  let c := Complex.exp ((Real.pi * k * t : ℝ) * Complex.I)
  refine ⟨c, ?_, Complex.exp_ne_zero _⟩
  rw [rotatingLine_expLoop_eq_map]
  exact ⟨1, Submodule.subset_span (by simp), by simp [c]⟩

/-- If the kernel of a split disc operator generates one boundary fibre, each partial
index is nonnegative. No Fredholm or dimension assumption is needed as a premise. -/
theorem split_partialIndices_nonneg_of_boundaryGenerated (hp : 2 < p)
    (k : Fin n → ℤ) (w : Circle)
    (hgen : ∀ v ∈ splitRotatingPlanes k w,
      ∃ u : boundarySubmodule hp id (splitRotatingPlanes k),
        splitBoundaryDbarL hp k u = 0 ∧
          representativeL hp u.1 (circleInclusion w) = v) :
    ∀ i, 0 ≤ k i := by
  classical
  intro i
  by_contra hi
  have hneg : k i < 0 := lt_of_not_ge hi
  obtain ⟨c, hc, hcn⟩ := exists_ne_zero_mem_rotatingLine (k i) w
  have hv : Pi.single i c ∈ splitRotatingPlanes k w := by
    apply Submodule.mem_pi.2
    intro j _
    by_cases hj : j = i
    · subst j
      simpa using hc
    · simp [hj]
  obtain ⟨u, hu, he⟩ := hgen (Pi.single i c) hv
  let v := domainCoordinatesEquiv hp k u
  have hz : rotatingDbarL hp (k i) (v i) = 0 := by
    have h := DFunLike.congr_fun (splitCoordinates_commute hp k) u
    simp only [ContinuousLinearMap.comp_apply, hu, map_zero] at h
    exact (congrFun h i).symm
  let ξ : (rotatingDbarL hp (k i)).ker := ⟨v i, hz⟩
  have hfin := finiteDimensional_rotatingDbarKernel hp (k i)
  let := hfin
  have hdim : finrank ℝ (rotatingDbarL hp (k i)).ker = 0 := by
    rw [finrank_rotatingDbarKernel]
    omega
  have hsub : Subsingleton (rotatingDbarL hp (k i)).ker :=
    (Module.finrank_zero_iff).1 hdim
  have hξ : ξ = 0 := hsub.elim _ _
  have hv0 : v i = 0 := congrArg Subtype.val hξ
  have heval : representativeL hp (v i).1 (circleInclusion w) = c := by
    change representativeL hp
      (postcomposeW1pL ((coord i).restrictScalars ℝ) u.1) (circleInclusion w) = c
    rw [representative_postcomposeW1pL, he]
    simp [coord]
  rw [hv0] at heval
  exact hcn (by simpa using heval.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

/-- Holomorphic action fields whose real coefficients span the boundary condition
produce genuine Sobolev kernel sections generating the chosen boundary fibre.
The multiplier may be singular in the interior. -/
theorem boundaryGenerated_of_holomorphicMultiplier (hp : 2 < p) {m : ℕ}
    (Λ : Circle → Submodule ℝ E) (S : HolomorphicDiscMultiplier (Fin m → ℂ) E)
    (hboundary : ∀ (t : Circle) (a : Fin m → ℝ),
      S.toFun t (fun j ↦ (a j : ℂ)) ∈ Λ t) (w : Circle)
    (hspan : ∀ v ∈ Λ w, ∃ a : Fin m → ℝ, S.toFun w (fun j ↦ (a j : ℂ)) = v) :
    ∀ v ∈ Λ w, ∃ u : boundarySubmodule hp id Λ,
      boundaryDbarL hp id Λ u = 0 ∧ representativeL hp u.1 (circleInclusion w) = v := by
  intro v hv
  obtain ⟨a, ha⟩ := hspan v hv
  let c : Fin m → ℂ := fun j ↦ a j
  obtain ⟨u, hu, -⟩ := exists_of_contDiff (p := (p : ℝ≥0∞))
    (f := fun _ : ℂ ↦ c) contDiff_const
  have hrep (z : closedBall (0 : ℂ) 1) : representativeL hp u z = c :=
    representativeL_eq_of_ae_eq hp u continuousOn_const hu z
  have hb : S.w1pL hp u ∈ boundarySubmodule hp id Λ := by
    apply (mem_boundarySubmodule hp id Λ).2
    intro t
    rw [S.representativeL_w1pL, hrep]
    exact hboundary t a
  refine ⟨⟨S.w1pL hp u, hb⟩, ?_, ?_⟩
  · change dbarL (S.w1pL hp u) = 0
    rw [S.dbarL_w1pL, dbarL_eq_zero_of_holomorphic (differentiableOn_const c) hu, map_zero]
  · rw [S.representativeL_w1pL, hrep]
    exact ha

/-- Boundary generation transfers backwards through a holomorphic splitting frame. -/
theorem boundaryGenerated_of_holomorphicFrame (hp : 2 < p) (k : Fin n → ℤ)
    (Λ : Circle → Submodule ℝ E) (Φ : HolomorphicDiscFrame (Fin n → ℂ) E)
    (hΛ : ∀ t, (splitRotatingPlanes k t).map
      ((Φ.frame.toFun t).toLinearMap.restrictScalars ℝ) = Λ t) (w : Circle)
    (hgen : ∀ v ∈ Λ w, ∃ u : boundarySubmodule hp id Λ,
      boundaryDbarL hp id Λ u = 0 ∧ representativeL hp u.1 (circleInclusion w) = v) :
    ∀ v ∈ splitRotatingPlanes k w,
      ∃ u : boundarySubmodule hp id (splitRotatingPlanes k),
        splitBoundaryDbarL hp k u = 0 ∧
          representativeL hp u.1 (circleInclusion w) = v := by
  intro v hv
  have hfv : Φ.frame.toFun w v ∈ Λ w := by
    rw [← hΛ w]
    exact ⟨v, hv, rfl⟩
  obtain ⟨u, hu, he⟩ := hgen _ hfv
  let e := Φ.boundaryEquiv hp id (splitRotatingPlanes k) Λ hΛ
  refine ⟨e.symm u, ?_, ?_⟩
  · apply (Φ.lpEquiv (p := p)).injective
    have h := DFunLike.congr_fun
      (Φ.lpEquiv_comp_boundaryDbarL hp id (splitRotatingPlanes k) Λ hΛ) (e.symm u)
    change Φ.lpEquiv (splitBoundaryDbarL hp k (e.symm u)) = Φ.lpEquiv 0
    simpa only [splitBoundaryDbarL, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      e, ContinuousLinearEquiv.apply_symm_apply, hu, map_zero] using h
  · have h := congrArg (fun f : C(closedBall (0 : ℂ) 1, E) ↦ f (circleInclusion w))
      (congrArg (representativeL hp) (congrArg Subtype.val (e.apply_symm_apply u)))
    change representativeL hp (Φ.frame.w1pL hp (e.symm u).1) (circleInclusion w) =
      representativeL hp u.1 (circleInclusion w) at h
    rw [Φ.frame.representativeL_w1pL, he] at h
    have h' := congrArg (Φ.inv.toFun w) h
    simpa only [circleInclusion, Φ.inv_apply_frame (sphere_subset_closedBall w.2)] using h'

/-- Evans--Lekili's boundary-generation criterion, with the holomorphic splitting
displayed as an explicit input. It applies to all Maslov indices. In applications the
generating sections are the holomorphic infinitesimal action fields. -/
theorem boundaryDbarL_regular_of_boundaryGenerated_of_holomorphicFrame (hp : 2 < p)
    (k : Fin n → ℤ) (Λ : Circle → Submodule ℝ E)
    (Φ : HolomorphicDiscFrame (Fin n → ℂ) E)
    (hΛ : ∀ t, (splitRotatingPlanes k t).map
      ((Φ.frame.toFun t).toLinearMap.restrictScalars ℝ) = Λ t) (w : Circle)
    (hgen : ∀ v ∈ Λ w, ∃ u : boundarySubmodule hp id Λ,
      boundaryDbarL hp id Λ u = 0 ∧ representativeL hp u.1 (circleInclusion w) = v) :
    (∀ i, 0 ≤ k i) ∧ Function.Surjective (boundaryDbarL hp id Λ) ∧
      (boundaryDbarL hp id Λ).IsFredholm ∧
        (boundaryDbarL hp id Λ).index = (n : ℤ) + ∑ i, k i := by
  have hk := split_partialIndices_nonneg_of_boundaryGenerated hp k w
    (boundaryGenerated_of_holomorphicFrame hp k Λ Φ hΛ w hgen)
  obtain ⟨hS, hF⟩ := Φ.boundaryDbarL_transport hp id (splitRotatingPlanes k) Λ hΛ
  obtain ⟨hFred, hindex⟩ := splitBoundaryDbarL_isFredholm_index hp k
  obtain ⟨hFred', hindex'⟩ := hF hFred
  refine ⟨hk, hS (splitBoundaryDbarL_surjective hp k (fun i ↦ by linarith [hk i])),
    hFred', ?_⟩
  simpa only [hindex', hindex, Fintype.card_fin] using hindex'.trans hindex

/-- A holomorphic family of action fields spanning the real boundary gives regularity
in every Maslov index, provided a holomorphic splitting frame has been constructed.
There is no assumption of simplicity, injectivity, or regularity in the premises. -/
theorem boundaryDbarL_regular_of_holomorphic_generators (hp : 2 < p) {m : ℕ}
    (k : Fin n → ℤ) (Λ : Circle → Submodule ℝ E)
    (Φ : HolomorphicDiscFrame (Fin n → ℂ) E)
    (hΛ : ∀ t, (splitRotatingPlanes k t).map
      ((Φ.frame.toFun t).toLinearMap.restrictScalars ℝ) = Λ t)
    (S : HolomorphicDiscMultiplier (Fin m → ℂ) E)
    (hboundary : ∀ (t : Circle) (a : Fin m → ℝ),
      S.toFun t (fun j ↦ (a j : ℂ)) ∈ Λ t) (w : Circle)
    (hspan : ∀ v ∈ Λ w, ∃ a : Fin m → ℝ, S.toFun w (fun j ↦ (a j : ℂ)) = v) :
    (∀ i, 0 ≤ k i) ∧ Function.Surjective (boundaryDbarL hp id Λ) ∧
      (boundaryDbarL hp id Λ).IsFredholm ∧
        (boundaryDbarL hp id Λ).index = (n : ℤ) + ∑ i, k i :=
  boundaryDbarL_regular_of_boundaryGenerated_of_holomorphicFrame hp k Λ Φ hΛ w
    (boundaryGenerated_of_holomorphicMultiplier hp Λ S hboundary w hspan)

/-- The direct Maslov-two alternative needs only the reflection kernel bound.
Riemann--Roch supplies Fredholmness and index five for the arbitrary `C¹` totally real
loop, and that index together with the kernel bound forces the cokernel to vanish. -/
theorem maslovTwo_boundaryDbarL_regular_of_kernel_bound (hp : 2 < p)
    (Λ : TotallyRealLoop (Fin 3 → ℂ)) (hΛ : IsC1TotallyRealBoundary (circlePlanes Λ))
    (hμ : Λ.maslovIndex = 2)
    (hker : finrank ℝ (boundaryDbarL hp id (circlePlanes Λ)).ker ≤ 5) :
    Function.Surjective (boundaryDbarL hp id (circlePlanes Λ)) ∧
      (boundaryDbarL hp id (circlePlanes Λ)).IsFredholm ∧
      (boundaryDbarL hp id (circlePlanes Λ)).index = 5 := by
  obtain ⟨hF, hi⟩ := boundaryDbarL_isFredholm_index_maslov hp Λ hΛ
  have hi' : (boundaryDbarL hp id (circlePlanes Λ)).index = 5 := by simpa [hμ] using hi
  refine ⟨?_, hF, hi'⟩
  rw [ContinuousLinearMap.index_eq_finrank_sub] at hi'
  have := hF.finite_coker
  have hzero : finrank ℝ (DiscLp (Fin 3 → ℂ) p ⧸
      LinearMap.range (boundaryDbarL hp id (circlePlanes Λ)).toLinearMap) = 0 := by
    omega
  rw [Module.finrank_zero_iff, Submodule.Quotient.subsingleton_iff] at hzero
  exact LinearMap.range_eq_top.1 hzero

end JainFirst.DiscSobolev
