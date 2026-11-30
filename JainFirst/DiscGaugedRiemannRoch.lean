module

public import JainFirst.DiscBoundaryGauge
public import JainFirst.DiscGaugeSmoothing
public import JainFirst.DiscSplitMaslov
import all JainFirst.DiscSplit
import all JainFirst.DiscSobolev
import TauCeti.Topology.Circle.Loop
import Mathlib.Analysis.Calculus.Deriv.ZPow
import TauCeti.LinearAlgebra.TotallyReal.Maslov.Disc

/-!
# Disc Riemann–Roch from an extending gauge

An extending continuous gauge from a split loop to a C¹ totally real loop gives a
smooth gauge with the same boundary subspaces. Sobolev gauge transport then computes
the real index from the split operator and the Maslov index of the boundary.
-/

public noncomputable section

open Complex Matrix Metric Set TauCeti
open scoped ComplexConjugate ENNReal NNReal unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private theorem expLoop_eq_unitToCircle (t : I) : Circle.expLoop t = unitToCircle t := by
  rw [Circle.expLoop_apply, unitToCircle_apply]

/-- Read a totally real loop as a family of planes on the unit circle. -/
def circlePlanes (Λ : TotallyRealLoop E) (z : Circle) : Submodule ℝ E :=
  Λ (unitToCircle_surjective z).choose

/-- The family on the circle recovers the original interval-parametrized loop. -/
@[simp]
theorem circlePlanes_expLoop (Λ : TotallyRealLoop E) (t : I) :
    circlePlanes Λ (Circle.expLoop t) = Λ t := by
  unfold circlePlanes
  have he : unitToCircle (unitToCircle_surjective (Circle.expLoop t)).choose = unitToCircle t :=
    (unitToCircle_surjective (Circle.expLoop t)).choose_spec.trans (expLoop_eq_unitToCircle t)
  rcases eq_or_of_unitToCircle_eq he with h | ⟨h, ht⟩ | ⟨h, ht⟩
  · rw [h]
  · rw [h, ht, Λ.toFun_zero_eq_toFun_one]
  · rw [h, ht, Λ.toFun_zero_eq_toFun_one]

section Split

variable {ι : Type*} [Fintype ι]

private def conjCoordinate [DecidableEq ι] (i : ι) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  (ContinuousLinearMap.single ℝ (fun _ ↦ ℂ) i).comp
    (Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i))

private def splitProjection [DecidableEq ι] (k : ι → ℤ) (z : ℂ) :
    (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  (1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ _ +
    ∑ i, z ^ k i • conjCoordinate i)

private theorem splitProjection_apply [DecidableEq ι] (k : ι → ℤ) (z : ℂ)
    (v : ι → ℂ) (i : ι) :
    splitProjection k z v i = (1 / 2 : ℝ) • (v i + z ^ k i * conj (v i)) := by
  classical
  simp only [splitProjection, smul_apply, add_apply, ContinuousLinearMap.id_apply,
    Pi.smul_apply, Pi.add_apply, sum_apply, Finset.sum_apply,
    conjCoordinate, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Pi.single_apply, smul_eq_mul, mul_ite, mul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

private theorem splitProjection_contDiffOn [DecidableEq ι] (k : ι → ℤ) :
    ContDiffOn ℝ 1 (splitProjection k) (sphere 0 1) := by
  unfold splitProjection
  apply (contDiffOn_const.add ?_).const_smul
  refine ContDiffOn.sum fun i _ ↦ ?_
  have h (w : ℂ) (hw : w ∈ sphere 0 1) : w ≠ 0 := fun h ↦ by
    simp [h] at hw
  have hd : DifferentiableOn ℂ (fun w : ℂ ↦ w ^ k i) ({0}ᶜ : Set ℂ) :=
    fun _ hw ↦ (differentiableAt_zpow.2 (Or.inl hw)).differentiableWithinAt
  have hk : ContDiffOn ℂ 1 (fun w : ℂ ↦ w ^ k i) ({0}ᶜ : Set ℂ) :=
    hd.contDiffOn isOpen_compl_singleton
  exact ((hk.restrict_scalars ℝ).mono h).smul contDiffOn_const

/-- Every split rotating family is a C¹ loop of maximal totally real planes. -/
theorem splitRotatingPlanes_isC1 (k : ι → ℤ) :
    IsC1TotallyRealBoundary (splitRotatingPlanes k) := by
  classical
  refine ⟨splitProjection k, splitProjection_contDiffOn k, fun z ↦ ?_⟩
  let L := splitRotatingPlanes k z
  let J := (LinearMap.lsmul ℂ (ι → ℂ) Complex.I).restrictScalars ℝ
  have hL : IsMaximalTotallyReal J L := by
    obtain ⟨t, ht⟩ := unitToCircle_surjective z
    have ht' : Circle.expLoop t = z := (expLoop_eq_unitToCircle t).trans ht
    rw [show L = splitRotatingLoop k t by rw [splitRotatingLoop_apply, ht']]
    exact (splitRotatingLoop k).isMaximalTotallyReal t
  refine ⟨hL, ?_⟩
  have hfix (v : ι → ℂ) (hv : v ∈ L) : splitProjection k z v = v := by
    funext i
    have h := mem_rotatingLine.1 (Submodule.mem_pi.1 hv i (mem_univ i))
    rw [splitProjection_apply, ← h]
    module
  have hzero (v : ι → ℂ) (hv : v ∈ L) : splitProjection k z (J v) = 0 := by
    funext i
    have h := mem_rotatingLine.1 (Submodule.mem_pi.1 hv i (mem_univ i))
    rw [splitProjection_apply]
    change (1 / 2 : ℝ) •
      (Complex.I * v i + (z : ℂ) ^ k i * conj (Complex.I * v i)) = 0
    rw [map_mul, conj_I, mul_left_comm ((z : ℂ) ^ k i) _, ← h, neg_mul,
      add_neg_cancel, smul_zero]
  apply LinearMap.ext
  intro v
  obtain ⟨⟨a, b⟩, hab, -⟩ := hL.existsUnique_add v
  obtain ⟨w, hw, he⟩ := Submodule.mem_map.1 b.2
  rw [← hab, map_add, map_add, Submodule.projection_apply_of_mem_left hL.isCompl a.2,
    Submodule.projection_apply_of_mem_right hL.isCompl b.2, add_zero, ← he]
  change splitProjection k z a + splitProjection k z (J w) = a.1
  rw [hfix _ a.2, hzero _ hw, add_zero]

end Split

private theorem maslovIndex_eq_of_split_gauge {n : ℕ} (Λ : TotallyRealLoop (Fin n → ℂ))
    (k : Fin n → ℤ) {G : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)}
    (hG : ContinuousOn G (closedBall 0 1))
    (hInv : ∀ z ∈ closedBall 0 1, (G z).IsInvertible)
    (hmap : ∀ z : Circle, circlePlanes Λ z =
      (splitRotatingPlanes k z).map ((G z.val).restrictScalars ℝ).toLinearMap) :
    Λ.maslovIndex = (splitRotatingLoop k).maslovIndex := by
  classical
  let A (z : ℂ) : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
    if hz : z ∈ closedBall (0 : ℂ) 1 then
      (hInv z hz).choose else ContinuousLinearEquiv.refl ℂ _
  have hA (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) 1) :
      (A z : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)) = G z := by
    simpa only [A, dite_eq_left hz] using (hInv z hz).choose_spec
  have hc := hG.congr (fun z hz ↦ hA z hz)
  let b (t : I) := A (Circle.expLoop t).val
  have hb : Continuous (fun t ↦ (b t : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ))) :=
    hc.comp_continuous (continuous_subtype_val.comp Circle.expLoop.continuous)
      (fun t ↦ sphere_subset_closedBall (Circle.expLoop t).2)
  have hbb : b 0 = b 1 := by simp [b]
  have he : (splitRotatingLoop k).map b hb hbb = Λ := TotallyRealLoop.ext fun t ↦ by
    rw [TotallyRealLoop.map_apply, ← circlePlanes_expLoop Λ t, hmap, splitRotatingLoop_apply]
    exact congrArg (fun f : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) ↦
      (splitRotatingPlanes k (Circle.expLoop t)).map (f.restrictScalars ℝ).toLinearMap)
      (hA _ (sphere_subset_closedBall (Circle.expLoop t).2))
  rw [← he]
  exact (splitRotatingLoop k).maslovIndex_map_of_continuousOn_closedBall A hc b hb hbb fun _ ↦ rfl

variable {n : ℕ} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Disc Riemann–Roch for a C¹ loop at finite exponent `p > 2`, given a continuous
invertible gauge on the closed disc taking a split rotating loop to the boundary. -/
theorem boundaryDbarL_isFredholm_index_maslov_of_split_gauge (hp : 2 < p)
    (Λ : TotallyRealLoop (Fin n → ℂ)) (hΛ : IsC1TotallyRealBoundary (circlePlanes Λ))
    (hExt : ∃ (k : Fin n → ℤ) (G : ℂ → (Fin n → ℂ) →L[ℂ] (Fin n → ℂ)),
      ContinuousOn G (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, (G z).IsInvertible) ∧
      ∀ z : Circle, circlePlanes Λ z =
        (splitRotatingPlanes k z).map ((G z.val).restrictScalars ℝ).toLinearMap) :
    (boundaryDbarL hp id (circlePlanes Λ)).IsFredholm ∧
      (boundaryDbarL hp id (circlePlanes Λ)).index = (n : ℤ) + Λ.maslovIndex := by
  obtain ⟨k, G, hG, hInv, hmap⟩ := hExt
  obtain ⟨A, hA, hAInv, hAmap⟩ := exists_contDiff_gauge_of_continuous
    (splitRotatingPlanes_isC1 k) hΛ hG hInv hmap
  have hμ := maslovIndex_eq_of_split_gauge Λ k hG hInv hmap
  obtain ⟨hS, hi⟩ := splitBoundaryDbarL_isFredholm_index_maslov hp k
  obtain ⟨hT, hiT⟩ := isFredholm_index_boundaryDbarL_of_gauge
    (b := id) hp hA.contDiffOn hAInv hAmap hS
  refine ⟨hT, ?_⟩
  rw [hiT]
  unfold splitBoundaryDbarL at hi
  simpa only [← hμ, Fintype.card_fin] using hi

end JainFirst.DiscSobolev
