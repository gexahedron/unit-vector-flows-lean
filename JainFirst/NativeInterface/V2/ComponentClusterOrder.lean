module

public import JainFirst.NativeInterface.V2.TriangleRecovery
import all JainFirst.NativeInterface.V2.TriangleRecovery
import all JainFirst.StableExtraction3Automorphisms
import Mathlib.Order.Preorder.Finite

/-!
Normalize any three distinct source and target marks. The reflected-triangle
obstruction excludes the three reversed permutations of the limit marks.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

private theorem normalizedTriangle_puncture_square_one :
    normalizedTriangle.puncture 1 * normalizedTriangle.puncture 1 = normalizedTriangle.puncture 2 := by
  change Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) *
    Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * I) =
      Complex.exp (((4 * Real.pi / 3 : ℝ) : ℂ) * I)
  rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
    show 2 * Real.pi / 3 + 2 * Real.pi / 3 = 4 * Real.pi / 3 by ring]

private theorem normalizedTriangle_puncture_add (i j : Fin 3) :
    normalizedTriangle.puncture i * normalizedTriangle.puncture j =
      normalizedTriangle.puncture (i + j) := by
  let p := normalizedTriangle.puncture
  have h0 : p 0 = 1 := normTriangle_puncture_zero
  have h11 : p 1 * p 1 = p 2 := normalizedTriangle_puncture_square_one
  have h12 : p 1 * p 2 = 1 := normTriangle_puncture_mul
  have h22 : p 2 * p 2 = p 1 := calc
    p 2 * p 2 = (p 1 * p 1) * p 2 := congrArg (· * p 2) h11.symm
    _ = p 1 * (p 1 * p 2) := mul_assoc _ _ _
    _ = p 1 := by rw [h12, mul_one]
  fin_cases i <;> fin_cases j
  · change p 0 * p 0 = p 0
    rw [h0, mul_one]
  · change p 0 * p 1 = p 1
    rw [h0, one_mul]
  · change p 0 * p 2 = p 2
    rw [h0, one_mul]
  · change p 1 * p 0 = p 1
    rw [h0, mul_one]
  · exact h11
  · change p 1 * p 2 = p 0
    rw [h0, h12]
  · change p 2 * p 0 = p 2
    rw [h0, mul_one]
  · change p 2 * p 1 = p 0
    rw [h0, mul_comm, h12]
  · exact h22

private theorem not_tendsto_reflected_cyclic_shift (f : ℕ → DiscAutomorphism) (u : Fin 3)
    (h₀ : Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture 0)) atTop
      (𝓝 (normalizedTriangle.puncture u)))
    (h₁ : Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture 1)) atTop
      (𝓝 (normalizedTriangle.puncture (u + 2))))
    (h₂ : Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture 2)) atTop
      (𝓝 (normalizedTriangle.puncture (u + 1)))) : False := by
  let p := normalizedTriangle.puncture
  have hnorm : ‖p u‖ = 1 := mem_sphere_zero_iff_norm.1
    (normalizedTriangle.puncture_mem_discBoundary u)
  have hne : p u ≠ 0 := norm_pos_iff.mp (hnorm ▸ one_pos)
  let g (k : ℕ) := (f k).trans (StableExtraction.rotationDisc (p u) hnorm).symm
  have hmove (i j : Fin 3) (h : Tendsto (fun k ↦ (f k).toFun (p i)) atTop (𝓝 (p (u + j)))) :
      Tendsto (fun k ↦ (g k).toFun (p i)) atTop (𝓝 (p j)) := by
    have hlim := (tendsto_const_nhds (x := (p u)⁻¹)).mul h
    have heq : (p u)⁻¹ * p (u + j) = p j := by
      have hadd : p u * p j = p (u + j) := normalizedTriangle_puncture_add u j
      rw [← hadd, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    simpa only [g, DiscAutomorphism.trans, DiscAutomorphism.symm,
      StableExtraction.rotationDisc, Function.comp_apply, heq] using hlim
  exact not_tendsto_reflected_normalizedTriangle g
    (hmove 0 0 (by simpa only [add_zero] using h₀)) (hmove 1 2 h₁) (hmove 2 1 h₂)

private def threeIndices {n : ℕ} (i j l : Fin n) : Fin 3 → Fin n := ![i, j, l]

private theorem threeIndices_strictMono {n : ℕ} {i j l : Fin n} (hij : i < j) (hjl : j < l) :
    StrictMono (threeIndices i j l) := by
  have hil := hij.trans hjl
  intro a b hab
  fin_cases a <;> fin_cases b <;> simp_all [threeIndices]

private def selectedTriangle {n : ℕ} (d : PolygonDomain n) (indices : Fin 3 → Fin (n + 1))
    (hindices : StrictMono indices) : PolygonDomain 2 where
  angle i := d.angle (indices i)
  angle_nonneg i := d.angle_nonneg (indices i)
  angle_lt i := d.angle_lt (indices i)
  ordered := d.ordered.comp hindices

private theorem no_reflected_component_triple {O : Type} {n m : ℕ}
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hφ : Floer.V4.ComponentLimit X Y ds d φ π)
    (source : Fin 3 → Fin (n + 2)) (hs : StrictMono source)
    (target : Fin 3 → Fin (m + 2)) (ht : StrictMono target) (u : Fin 3)
    (h₀ : π (source 0) = target u) (h₁ : π (source 1) = target (u + 2))
    (h₂ : π (source 2) = target (u + 1)) : False := by
  let a (k : ℕ) := selectedTriangle (ds k) source hs
  let b := selectedTriangle d target ht
  let f (k : ℕ) := ((triangleNormalizer (a k)).symm.trans (φ k).symm).trans (triangleNormalizer b)
  have hlim (i j : Fin 3) (hij : π (source i) = target j) :
      Tendsto (fun k ↦ (f k).toFun (normalizedTriangle.puncture i)) atTop
        (𝓝 (normalizedTriangle.puncture j)) := by
    have hpre := hφ.2.2.1 (source i)
    rw [hij] at hpre
    have hc (k : ℕ) : (φ k).invFun ((ds k).puncture (source i)) ∈ closedDisc :=
      (φ k).mapsTo_closed_inv (sphere_subset_closedBall ((ds k).puncture_mem_discBoundary _))
    have hwithin := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpre
      (Eventually.of_forall hc)
    have hcont : ContinuousWithinAt (triangleNormalizer b).toFun closedDisc (b.puncture j) :=
      (triangleNormalizer b).continuous _ (sphere_subset_closedBall (b.puncture_mem_discBoundary j))
    have h := hcont.tendsto.comp hwithin
    change Tendsto (fun k ↦ (triangleNormalizer b).toFun
      ((φ k).invFun ((a k).puncture i))) atTop
      (𝓝 ((triangleNormalizer b).toFun (b.puncture j))) at h
    simpa only [f, DiscAutomorphism.trans, DiscAutomorphism.symm, Function.comp_apply,
      triangleNormalizer_puncture, triangleNormalizer_inv_puncture] using h
  exact not_tendsto_reflected_cyclic_shift f u (hlim 0 _ h₀) (hlim 1 _ h₁) (hlim 2 _ h₂)

/-- A component limit preserves the cyclic order of any three source marks
whose limiting clusters are distinct. -/
theorem componentLimit_cluster_cyclic {O : Type} {n m : ℕ}
    (X : Fin (n + 2) → O) (Y : Fin (m + 2) → O)
    (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (m + 2))
    (hφ : Floer.V4.ComponentLimit X Y ds d φ π)
    {i j l : Fin (n + 2)} (hij : i < j) (hjl : j < l)
    (hij' : π i ≠ π j) (hjl' : π j ≠ π l) (hil' : π i ≠ π l) :
    (π i < π j ∧ π j < π l) ∨ (π j < π l ∧ π l < π i) ∨ (π l < π i ∧ π i < π j) := by
  by_contra h
  have hrev : (π i < π l ∧ π l < π j) ∨ (π j < π i ∧ π i < π l) ∨
      (π l < π j ∧ π j < π i) := by
    simp only [Fin.lt_def] at hij' hjl' hil' h ⊢
    omega
  let source := threeIndices i j l
  have hs := threeIndices_strictMono hij hjl
  rcases hrev with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact no_reflected_component_triple X Y ds d φ π hφ source hs
      (threeIndices (π i) (π l) (π j)) (threeIndices_strictMono h₁ h₂) 0 rfl rfl rfl
  · exact no_reflected_component_triple X Y ds d φ π hφ source hs
      (threeIndices (π j) (π i) (π l)) (threeIndices_strictMono h₁ h₂) 1 rfl rfl rfl
  · exact no_reflected_component_triple X Y ds d φ π hφ source hs
      (threeIndices (π l) (π j) (π i)) (threeIndices_strictMono h₁ h₂) 2 rfl rfl rfl

/-- Equal source and target arity forces every component-limit cluster to
contain its corresponding source mark alone. -/
theorem componentLimit_same_arity_cluster_eq_id {O : Type} {n : ℕ}
    (X Y : Fin (n + 2) → O) (ds : ℕ → PolygonDomain (n + 1)) (d : PolygonDomain (n + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin (n + 2) → Fin (n + 2))
    (hφ : Floer.V4.ComponentLimit X Y ds d φ π) : π = id := by
  have hinj := Finite.injective_iff_surjective.mpr hφ.1
  have hzero := hφ.2.1
  apply StrictMono.eq_id
  intro i j hij
  by_cases hi : i = 0
  · rw [hi, hzero]
    exact Fin.pos_iff_ne_zero.mpr (hzero ▸ hinj.ne (ne_of_gt (hi ▸ hij)))
  · have h0i := Fin.pos_iff_ne_zero.mpr hi
    rcases componentLimit_cluster_cyclic X Y ds d φ π hφ h0i hij
      (hinj.ne h0i.ne) (hinj.ne hij.ne) (hinj.ne (h0i.trans hij).ne) with h | h | h
    · exact h.2
    · exact (not_lt_of_ge (Fin.zero_le _) (hzero ▸ h.2)).elim
    · exact (not_lt_of_ge (Fin.zero_le _) (hzero ▸ h.1)).elim


end JainFirst.NativeInterface.V2
