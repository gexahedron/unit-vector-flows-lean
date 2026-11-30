module

public import JainFirst.NativeInterface.V2.OneNodeClusterClassification
public import JainFirst.NativeInterface.V2.ComponentLabels
import all JainFirst.NativeInterface.V2.CommonOutputSewingLimits
import all JainFirst.NativeInterface.V2.OneNodeClusterClassification
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.Floer.V4.Coherence

/-! A single triangular component limit determines a boundary of the four-marked interval. -/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- The cross-ratio with the moving input between zero and one, using the
three fixed normalized marks. -/
def quadrilateralCrossRatio (d : NormalizedDomain 3) : ℝ :=
  (boundaryCayleyCoordinate (d.val.angle 2) - boundaryCayleyCoordinate (2 * Real.pi / 3)) /
    (boundaryCayleyCoordinate (4 * Real.pi / 3) - boundaryCayleyCoordinate (2 * Real.pi / 3))

theorem quadrilateralCrossRatio_pos (d : NormalizedDomain 3) : 0 < quadrilateralCrossRatio d :=
  recoverScale_pos d

theorem quadrilateralCrossRatio_lt_one (d : NormalizedDomain 3) : quadrilateralCrossRatio d < 1 := by
  have hlt : boundaryCayleyCoordinate (d.val.angle 2) < b :=
    strictMonoOn_boundaryCayleyCoordinate (normalized_angle_two_mem d) β_mem
      (normalizedQuadrilateral_angle_two d).2
  change (boundaryCayleyCoordinate (d.val.angle 2) - a) / (b - a) < 1
  rw [div_lt_iff₀ (sub_pos.mpr a_lt_b), one_mul]
  exact sub_lt_sub_right hlt a

private theorem normalizedQuad_puncture_zero (d : NormalizedDomain 3) : d.val.puncture 0 = 1 := by
  change phase (d.val.angle 0) = 1
  rw [d.property.1]
  simp [phase]

private theorem normalizedQuad_puncture_one (d : NormalizedDomain 3) : d.val.puncture 1 = realCayley a := by
  change phase (d.val.angle 1) = _
  rw [d.property.2.2 1 rfl]
  exact phase_eq_cayley α_mem

private theorem normalizedQuad_puncture_two (d : NormalizedDomain 3) :
    d.val.puncture 2 = realCayley (boundaryCayleyCoordinate (d.val.angle 2)) :=
  phase_eq_cayley (normalized_angle_two_mem d)

private theorem normalizedQuad_puncture_three (d : NormalizedDomain 3) : d.val.puncture 3 = realCayley b := by
  change phase (d.val.angle (Fin.last 3)) = _
  rw [d.property.2.1]
  exact phase_eq_cayley β_mem

private theorem realCayley_den_ne_zero (x : ℝ) : (x : ℂ) + I ≠ 0 :=
  add_I_ne_zero_of_im_nonneg (by simp)

private theorem one_sub_realCayley (x : ℝ) : 1 - realCayley x = 2 * I / ((x : ℂ) + I) := by
  unfold realCayley cayley
  field_simp [realCayley_den_ne_zero x]
  ring

private theorem realCayley_sub (x y : ℝ) : realCayley x - realCayley y =
    2 * I * ((x : ℂ) - (y : ℂ)) / (((x : ℂ) + I) * ((y : ℂ) + I)) := by
  unfold realCayley cayley
  field_simp [realCayley_den_ne_zero x, realCayley_den_ne_zero y]
  ring

private theorem normalizedQuad_crossRatio (d : NormalizedDomain 3) :
    crossNumerator d.val.puncture = (↑(1 - quadrilateralCrossRatio d) : ℂ) * crossDenominator d.val.puncture := by
  let c := boundaryCayleyCoordinate (d.val.angle 2)
  unfold crossNumerator crossDenominator
  rw [normalizedQuad_puncture_zero, normalizedQuad_puncture_one, normalizedQuad_puncture_two,
    normalizedQuad_puncture_three, one_sub_realCayley, realCayley_sub, one_sub_realCayley, realCayley_sub]
  change (2 * I / ((a : ℂ) + I)) * (2 * I * ((c : ℂ) - b) / (((c : ℂ) + I) * ((b : ℂ) + I))) =
    (↑(1 - (c - a) / (b - a)) : ℂ) *
      ((2 * I / ((c : ℂ) + I)) * (2 * I * ((a : ℂ) - b) / (((a : ℂ) + I) * ((b : ℂ) + I))))
  push_cast
  have hba : (b : ℂ) - (a : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr a_lt_b.ne'
  field_simp [realCayley_den_ne_zero a, realCayley_den_ne_zero b, realCayley_den_ne_zero c, hba]
  ring

private theorem duplicatePairs (π : Fin 4 → Fin 3) (hπ : Surjective π) :
    ((π 0 = π 1 ∨ π 2 = π 3) ∧ π 0 ≠ π 2 ∧ π 1 ≠ π 3) ∨
    ((π 0 = π 2 ∨ π 1 = π 3) ∧ π 0 ≠ π 1 ∧ π 2 ≠ π 3) ∨
    ((π 0 = π 3 ∨ π 2 = π 1) ∧ π 0 ≠ π 2 ∧ π 1 ≠ π 3) := by
  have hentry (i : Fin 3) : π 0 = i ∨ π 1 = i ∨ π 2 = i ∨ π 3 = i := by
    obtain ⟨j, hj⟩ := hπ i
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr (Or.inl hj))
    · exact Or.inr (Or.inr (Or.inr hj))
  have h₀ := hentry 0
  have h₁ := hentry 1
  have h₂ := hentry 2
  omega

private theorem crossRatio_limit_of_nonzero_denominator
    (ds : ℕ → NormalizedDomain 3) (y : ℕ → Fin 4 → ℂ) (a₀ b₀ : ℂ) (hb₀ : b₀ ≠ 0)
    (hyN : Tendsto (fun k ↦ crossNumerator (y k)) atTop (𝓝 a₀))
    (hyD : Tendsto (fun k ↦ crossDenominator (y k)) atTop (𝓝 b₀))
    (hD : ∀ k, crossDenominator (y k) ≠ 0)
    (hEq : ∀ k, crossNumerator (y k) = ↑(1 - quadrilateralCrossRatio (ds k)) * crossDenominator (y k)) :
    Tendsto (fun k ↦ (↑(1 - quadrilateralCrossRatio (ds k)) : ℂ)) atTop (𝓝 (a₀ / b₀)) := by
  refine (hyN.div hyD hb₀).congr fun k ↦ ?_
  exact (div_eq_iff (hD k)).2 (hEq k)

private theorem denominator_limit_nonzero (ds : ℕ → NormalizedDomain 3)
    (y : ℕ → Fin 4 → ℂ) (a₀ : ℂ) (ha₀ : a₀ ≠ 0)
    (hyN : Tendsto (fun k ↦ crossNumerator (y k)) atTop (𝓝 a₀))
    (hyD : Tendsto (fun k ↦ crossDenominator (y k)) atTop (𝓝 0))
    (hEq : ∀ k, crossNumerator (y k) = ↑(1 - quadrilateralCrossRatio (ds k)) * crossDenominator (y k)) : False := by
  have hND (k : ℕ) : ‖crossNumerator (y k)‖ ≤ ‖crossDenominator (y k)‖ := by
    have hq := quadrilateralCrossRatio_pos (ds k)
    have hq' := quadrilateralCrossRatio_lt_one (ds k)
    rw [hEq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hq')]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith)
  have htD : Tendsto (fun k ↦ ‖crossDenominator (y k)‖) atTop (𝓝 0) := by
    simpa only [norm_zero, Function.comp_def] using (continuous_norm.tendsto (0 : ℂ)).comp hyD
  have htN : Tendsto (fun k ↦ ‖crossNumerator (y k)‖) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ norm_nonneg _) hND htD
  have hz := tendsto_nhds_unique ((continuous_norm.tendsto a₀).comp hyN) htN
  exact ha₀ (norm_eq_zero.mp hz)

/-- A triangle-component limit of any sequence of normalized quadrilaterals
forces its actual cross-ratio to approach one of the two endpoints. -/
theorem quadrilateralCrossRatio_tendsto_endpoint {O : Type} (X : Fin 4 → O) (Y : Fin 3 → O)
    (ds : ℕ → NormalizedDomain 3) (d : Domain 2) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (h : V4.ComponentLimit X Y (fun k ↦ (ds k).val) d φ π) :
    Tendsto (fun k ↦ quadrilateralCrossRatio (ds k)) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ quadrilateralCrossRatio (ds k)) atTop (𝓝 1) := by
  let x (k : ℕ) := (ds k).val.puncture
  let y (k : ℕ) := (φ k).invFun ∘ x k
  let y₀ := d.puncture ∘ π
  have hx (k : ℕ) (i : Fin 4) : x k i ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).val.puncture_mem_discBoundary i)
  have hPU (k : ℕ) := V4.polygonDomain_puncture_injective (ds k).val
  have hyU (k : ℕ) : Injective (y k) := fun i j hij ↦
    hPU k ((φ k).inverse.2.injOn (hx k i) (hx k j) hij)
  have hDx (k : ℕ) : crossDenominator (x k) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ((hPU k).ne (by decide))) (sub_ne_zero.mpr ((hPU k).ne (by decide)))
  have hDy (k : ℕ) : crossDenominator (y k) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr ((hyU k).ne (by decide))) (sub_ne_zero.mpr ((hyU k).ne (by decide)))
  have hEq (k : ℕ) : crossNumerator (y k) =
      (↑(1 - quadrilateralCrossRatio (ds k)) : ℂ) * crossDenominator (y k) := by
    have hh := DiscAutomorphism.cross_mul (φ k).symm (x k) (hx k)
    change crossNumerator (y k) * crossDenominator (x k) =
      crossNumerator (x k) * crossDenominator (y k) at hh
    rw [show crossNumerator (x k) = _ from normalizedQuad_crossRatio (ds k),
      mul_right_comm] at hh
    exact mul_right_cancel₀ (hDx k) hh
  have hy (i : Fin 4) : Tendsto (fun k ↦ y k i) atTop (𝓝 (y₀ i)) := h.2.2.1 i
  have hyN : Tendsto (fun k ↦ crossNumerator (y k)) atTop (𝓝 (crossNumerator y₀)) :=
    ((hy 0).sub (hy 1)).mul ((hy 2).sub (hy 3))
  have hyD : Tendsto (fun k ↦ crossDenominator (y k)) atTop (𝓝 (crossDenominator y₀)) :=
    ((hy 0).sub (hy 2)).mul ((hy 1).sub (hy 3))
  have hneq {i j : Fin 4} (hne : π i ≠ π j) : y₀ i - y₀ j ≠ 0 :=
    sub_ne_zero.mpr ((V4.polygonDomain_puncture_injective d).ne hne)
  have heq {i j : Fin 4} (he : π i = π j) : y₀ i = y₀ j := congrArg d.puncture he
  rcases duplicatePairs π h.1 with ⟨hN, h02, h13⟩ | ⟨hD, h01, h23⟩ | ⟨hND, h02, h13⟩
  · have hN₀ : crossNumerator y₀ = 0 := by
      rcases hN with hEq' | hEq' <;> simp only [crossNumerator, heq hEq', sub_self, zero_mul, mul_zero]
    have hb : crossDenominator y₀ ≠ 0 := mul_ne_zero (hneq h02) (hneq h13)
    rw [hN₀] at hyN
    have ht := crossRatio_limit_of_nonzero_denominator ds y 0 _ hb hyN hyD hDy hEq
    rw [zero_div, ← Complex.ofReal_zero] at ht
    have hR := Filter.tendsto_ofReal_iff.1 ht
    have hR' := (tendsto_const_nhds (x := (1 : ℝ))).sub hR
    rw [sub_zero] at hR'
    exact Or.inr (hR'.congr fun k ↦ sub_sub_cancel 1 (quadrilateralCrossRatio (ds k)))
  · have hD₀ : crossDenominator y₀ = 0 := by
      rcases hD with hEq' | hEq' <;> simp only [crossDenominator, heq hEq', sub_self, zero_mul, mul_zero]
    have ha : crossNumerator y₀ ≠ 0 := mul_ne_zero (hneq h01) (hneq h23)
    rw [hD₀] at hyD
    exact (denominator_limit_nonzero ds y _ ha hyN hyD hEq).elim
  · have hN₀ : crossNumerator y₀ = crossDenominator y₀ := by
      rcases hND with hEq' | hEq'
      · simp only [crossNumerator, crossDenominator, heq hEq']
        ring
      · simp only [crossNumerator, crossDenominator, heq hEq']
    have hb : crossDenominator y₀ ≠ 0 := mul_ne_zero (hneq h02) (hneq h13)
    rw [hN₀] at hyN
    have ht := crossRatio_limit_of_nonzero_denominator ds y _ _ hb hyN hyD hDy hEq
    rw [div_self hb, ← Complex.ofReal_one] at ht
    have hR := Filter.tendsto_ofReal_iff.1 ht
    have hR' := (tendsto_const_nhds (x := (1 : ℝ))).sub hR
    rw [sub_self] at hR'
    exact Or.inl (hR'.congr fun k ↦ sub_sub_cancel 1 (quadrilateralCrossRatio (ds k)))

/-- The same endpoint constraint on a sequence of actual parent
representatives, using their marked normalized cross-ratio. -/
theorem stableCrossRatio_tendsto_endpoint {O : Type} (X : Fin 4 → O) (Y : Fin 3 → O)
    (ds : ℕ → Domain 3) (d : Domain 2) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (h : V4.ComponentLimit X Y ds d φ π) :
    Tendsto (fun k ↦ quadrilateralCrossRatio (stableNormalizedDomain (by decide) (ds k))) atTop (𝓝 0) ∨
      Tendsto (fun k ↦ quadrilateralCrossRatio (stableNormalizedDomain (by decide) (ds k))) atTop (𝓝 1) :=
  quadrilateralCrossRatio_tendsto_endpoint X Y
    (fun k ↦ stableNormalizedDomain (by decide) (ds k)) d _ π
    (CommonOutputSewing.normalize_componentParents h)

end JainFirst.NativeInterface.V2
