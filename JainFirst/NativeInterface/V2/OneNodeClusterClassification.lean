module

public import JainFirst.NativeInterface.V2.OneNodeInheritedEnds
public import JainFirst.NativeInterface.V2.ComponentClusterOrder
import all JainFirst.NativeInterface.V2.OneNodeInheritedEndConvergence
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence

/-! Classify arbitrary component limits of the first-input one-node sewing. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

private def crossNumerator (x : Fin 4 → ℂ) : ℂ := (x 0 - x 1) * (x 2 - x 3)

private def crossDenominator (x : Fin 4 → ℂ) : ℂ := (x 0 - x 2) * (x 1 - x 3)

private theorem DiscAutomorphism.cross_mul (f : Floer.DiscAutomorphism) (x : Fin 4 → ℂ)
    (hx : ∀ i, x i ∈ closedDisc) :
    crossNumerator (f.toFun ∘ x) * crossDenominator x =
      crossNumerator x * crossDenominator (f.toFun ∘ x) := by
  obtain ⟨c, a, ha, h⟩ := Floer.V4.exists_fractionalLinear f
  let b := (starRingEnd ℂ) a
  let d (i : Fin 4) := 1 - b * x i
  have hden (i : Fin 4) : d i ≠ 0 :=
    one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one (mem_closedBall_zero_iff.mp (hx i)) ha
  have hdiff (i j : Fin 4) : f.toFun (x i) - f.toFun (x j) =
      c * (1 - a * b) * (x i - x j) / (d i * d j) := by
    rw [h (hx i), h (hx j)]
    change c * ((x i - a) / d i) - c * ((x j - a) / d j) = _
    rw [← mul_sub, div_sub_div _ _ (hden i) (hden j), ← mul_div_assoc]
    congr 1
    dsimp only [d]
    ring
  simp only [crossNumerator, crossDenominator, Function.comp_apply, hdiff]
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div, ← mul_div_assoc]
  congr 1 <;> ring

theorem oneNodeComponentLimit_cluster_collision {O : Type} {m : ℕ}
    (X Y : Fin 3 → O) (Z : Fin (m + 2) → O)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (hφ : V4.ComponentLimit (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) d φ π) :
    π 2 = π 1 ∨ π 3 = π 0 := by
  let x (k : ℕ) := (oneNodeParentDomain (seq k)).puncture
  let y (k : ℕ) := (φ k).invFun ∘ x k
  let x₀ := normalizedTriangle.puncture ∘ rootCluster
  let y₀ := d.puncture ∘ π
  have hx (i : Fin 4) : Tendsto (fun k ↦ x k i) atTop (𝓝 (x₀ i)) := by
    have h := (root_componentLimit X Y (fun k ↦ scaleAt (seq k))
      (fun k ↦ scaleAt_pos (hseq k)) (fun k ↦ scaleAt_lt_one (seq k))
      (scaleAt_tendsto_zero seq hzero)).2.2.1 i
    simpa only [x, x₀, oneNodeParentDomain_pos _ (hseq _), DiscAutomorphism.refl,
      Function.comp_apply, id_eq] using h
  have hy (i : Fin 4) : Tendsto (fun k ↦ y k i) atTop (𝓝 (y₀ i)) := hφ.2.2.1 i
  have hmult (k : ℕ) : crossNumerator (y k) * crossDenominator (x k) =
      crossNumerator (x k) * crossDenominator (y k) :=
    DiscAutomorphism.cross_mul (φ k).symm (x k) (fun i ↦
      sphere_subset_closedBall ((oneNodeParentDomain (seq k)).puncture_mem_discBoundary i))
  have hNX : Tendsto (fun k ↦ crossNumerator (x k)) atTop (𝓝 (crossNumerator x₀)) :=
    ((hx 0).sub (hx 1)).mul ((hx 2).sub (hx 3))
  have hDX : Tendsto (fun k ↦ crossDenominator (x k)) atTop (𝓝 (crossDenominator x₀)) :=
    ((hx 0).sub (hx 2)).mul ((hx 1).sub (hx 3))
  have hNY : Tendsto (fun k ↦ crossNumerator (y k)) atTop (𝓝 (crossNumerator y₀)) :=
    ((hy 0).sub (hy 1)).mul ((hy 2).sub (hy 3))
  have hDY : Tendsto (fun k ↦ crossDenominator (y k)) atTop (𝓝 (crossDenominator y₀)) :=
    ((hy 0).sub (hy 2)).mul ((hy 1).sub (hy 3))
  have heq := tendsto_nhds_unique ((hNY.mul hDX).congr hmult) (hNX.mul hDY)
  have hx₀ : crossNumerator x₀ = crossDenominator x₀ := by rfl
  rw [hx₀, mul_comm (crossDenominator x₀)] at heq
  have hx₀ne : crossDenominator x₀ ≠ 0 := by
    change (normalizedTriangle.puncture 0 - normalizedTriangle.puncture 1) *
      (normalizedTriangle.puncture 1 - normalizedTriangle.puncture 2) ≠ 0
    have h := V4.polygonDomain_puncture_injective normalizedTriangle
    exact mul_ne_zero (sub_ne_zero.mpr (h.ne (by decide))) (sub_ne_zero.mpr (h.ne (by decide)))
  have hy₀ := mul_right_cancel₀ hx₀ne heq
  have hprod : (y₀ 0 - y₀ 3) * (y₀ 2 - y₀ 1) = 0 := by
    dsimp only [crossNumerator, crossDenominator] at hy₀
    linear_combination hy₀
  have hinj := V4.polygonDomain_puncture_injective d
  rcases mul_eq_zero.mp hprod with h | h
  · exact Or.inr (hinj (sub_eq_zero.mp h)).symm
  · exact Or.inl (hinj (sub_eq_zero.mp h))

/-- A stable component limit of this degenerating family has three marks. -/
theorem oneNodeComponentLimit_arity_eq_triangle {O : Type} {m : ℕ} (hm : 1 ≤ m)
    (X Y : Fin 3 → O) (Z : Fin (m + 2) → O)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (d : PolygonDomain (m + 1))
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin (m + 2))
    (hφ : V4.ComponentLimit (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) d φ π) :
    m = 1 := by
  have hcard : m + 2 ≤ 4 := by
    simpa using Fintype.card_le_of_surjective π hφ.1
  have hcollision := oneNodeComponentLimit_cluster_collision X Y Z seq hseq hzero d φ π hφ
  have hne : m ≠ 2 := by
    intro h
    subst m
    have hinj : Injective π := Finite.injective_iff_surjective.mpr hφ.1
    rcases hcollision with h | h
    · exact (by decide : (2 : Fin 4) ≠ 1) (hinj h)
    · exact (by decide : (3 : Fin 4) ≠ 0) (hinj h)
  omega

private abbrev cyclicTriple (a b c : Fin 3) : Prop :=
  (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)

private theorem triangle_cluster_patterns (π : Fin 4 → Fin 3)
    (hπ : ∀ j : Fin 3, ∃ i : Fin 4, π i = j) (hzero : π 0 = 0)
    (hcollision : π 2 = π 1 ∨ π 3 = π 0)
    (hroot : π 0 ≠ π 1 → π 1 ≠ π 3 → π 0 ≠ π 3 → cyclicTriple (π 0) (π 1) (π 3))
    (hchild : π 0 ≠ π 1 → π 1 ≠ π 2 → π 0 ≠ π 2 → cyclicTriple (π 0) (π 1) (π 2)) :
    π = ![0, 1, 1, 2] ∨ π = ![0, 1, 2, 0] := by
  have hentries (t : Fin 3) : π 0 = t ∨ π 1 = t ∨ π 2 = t ∨ π 3 = t := by
    obtain ⟨i, hi⟩ := hπ t
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr (Or.inl hi))
    · exact Or.inr (Or.inr (Or.inr hi))
  have hc1 := hentries 1
  have hc2 := hentries 2
  rcases hcollision with h | h
  · have h01 : π 0 ≠ π 1 := by omega
    have h13 : π 1 ≠ π 3 := by omega
    have h03 : π 0 ≠ π 3 := by omega
    have horder := hroot h01 h13 h03
    simp only [cyclicTriple, Fin.lt_def] at horder
    have h₁ : π 1 = 1 := by omega
    have h₃ : π 3 = 2 := by omega
    left
    funext i
    fin_cases i
    · exact hzero
    · exact h₁
    · exact h.trans h₁
    · exact h₃
  · have h01 : π 0 ≠ π 1 := by omega
    have h12 : π 1 ≠ π 2 := by omega
    have h02 : π 0 ≠ π 2 := by omega
    have horder := hchild h01 h12 h02
    simp only [cyclicTriple, Fin.lt_def] at horder
    have h₁ : π 1 = 1 := by omega
    have h₂ : π 2 = 2 := by omega
    right
    funext i
    fin_cases i
    · exact hzero
    · exact h₁
    · exact h₂
    · exact h.trans hzero

/-- Every actual triangle component limit is the root or child cluster of
the prescribed sewing, independently of the supplied rescaling. -/
theorem oneNodeComponentLimit_cluster_eq_root_or_child {O : Type}
    (X Y Z : Fin 3 → O) (seq : ℕ → SewingParameters 1 0)
    (hseq : ∀ k, SewingPositive (seq k)) (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0)))
    (d : PolygonDomain 2) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (hφ : V4.ComponentLimit (oneNodeParentLabels X Y) Z
      (fun k ↦ oneNodeParentDomain (seq k)) d φ π) :
    ∃ v : Fin 2, π = oneNodeCluster v := by
  let ds (k : ℕ) := oneNodeParentDomain (seq k)
  have hroot := componentLimit_cluster_cyclic (oneNodeParentLabels X Y) Z ds d φ π hφ
    (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 3)
  have hchild := componentLimit_cluster_cyclic (oneNodeParentLabels X Y) Z ds d φ π hφ
    (by decide : (0 : Fin 4) < 1) (by decide : (1 : Fin 4) < 2)
  have hcollision := oneNodeComponentLimit_cluster_collision X Y Z seq hseq hzero d φ π hφ
  rcases triangle_cluster_patterns π hφ.1 hφ.2.1 hcollision hroot hchild with h | h
  · exact ⟨0, h⟩
  · exact ⟨1, h⟩

end JainFirst.NativeInterface.V2
