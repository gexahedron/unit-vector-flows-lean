module

public import JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Topology.Instances.Matrix

/-!
# The sign of the pairing determinant does not depend on the tamed form (node `cap-degree`, package C, C7)

The chord degree of the selected geometry is the sign of `det [ω(e_i, f_j)]` for oriented bases `e`, `f` of two
transverse Lagrangian planes, with `ω` the symplectic form at the chord point transported by the chart; the index side
(Floer's strip theorem in a unitary normal form) computes the same sign with the form of the constant end model. Both
forms are tamed by the same complex structure and make the second plane isotropic, so the convex combinations never
make the pairing degenerate and the sign is the same.

* **`pairingDet_pos_iff_of_tames`**: for two symplectic forms tamed by the same `J`, frames `A`, `B` with
  `range A ⊔ range B = ⊤`, `B` injective and `range B` isotropic for both forms,
  `0 < det P(Ω₁) ↔ 0 < det P(Ω₂)` (`P = symplecticBoundaryPairingMatrix`).
-/

public noncomputable section

open Function Matrix Set TauCeti

set_option autoImplicit false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Native.StripAnalysis

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

theorem linearMap_apply_eq_sum (A : (ι → ℝ) →ₗ[ℝ] V) (x : ι → ℝ) :
    A x = ∑ j, x j • A (Pi.single j 1) := by
  conv_lhs => rw [show x = ∑ j, x j • Pi.single j (1 : ℝ) from by
    funext i; simp [Finset.sum_apply, Pi.single_apply]]
  rw [map_sum]
  simp only [map_smul]

/-- The pairing matrix of the segment `(1 - t) Ω₁ + t Ω₂`. -/
def segmentPairing (Ω₁ Ω₂ : SymplecticForm V) (A B : (ι → ℝ) →ₗ[ℝ] V) (t : ℝ) : Matrix ι ι ℝ :=
  fun i j ↦ (1 - t) * Ω₁ (A (Pi.single i 1)) (B (Pi.single j 1)) +
    t * Ω₂ (A (Pi.single i 1)) (B (Pi.single j 1))

omit [Fintype ι] in
theorem segmentPairing_zero (Ω₁ Ω₂ : SymplecticForm V) (A B : (ι → ℝ) →ₗ[ℝ] V) :
    segmentPairing Ω₁ Ω₂ A B 0 = symplecticBoundaryPairingMatrix Ω₁ A B := by
  ext i j
  simp [segmentPairing, symplecticBoundaryPairingMatrix]

omit [Fintype ι] in
theorem segmentPairing_one (Ω₁ Ω₂ : SymplecticForm V) (A B : (ι → ℝ) →ₗ[ℝ] V) :
    segmentPairing Ω₁ Ω₂ A B 1 = symplecticBoundaryPairingMatrix Ω₂ A B := by
  ext i j
  simp [segmentPairing, symplecticBoundaryPairingMatrix]

theorem continuous_det_segmentPairing (Ω₁ Ω₂ : SymplecticForm V) (A B : (ι → ℝ) →ₗ[ℝ] V) :
    Continuous fun t ↦ (segmentPairing Ω₁ Ω₂ A B t).det := by
  refine Continuous.matrix_det (continuous_matrix fun i j ↦ ?_)
  unfold segmentPairing
  fun_prop

variable {Ω₁ Ω₂ : SymplecticForm V} {J : AlmostComplexStructure V}

theorem symplectic_apply_add (Ω : SymplecticForm V) (x y z : V) : Ω (x + y) z = Ω x z + Ω y z := by
  change Ω.toBilinForm (x + y) z = Ω.toBilinForm x z + Ω.toBilinForm y z
  rw [map_add, LinearMap.add_apply]

theorem symplectic_apply_smul (Ω : SymplecticForm V) (c : ℝ) (x z : V) : Ω (c • x) z = c * Ω x z := by
  change Ω.toBilinForm (c • x) z = c * Ω.toBilinForm x z
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem symplectic_apply_sum (Ω : SymplecticForm V) (x : ι → ℝ) (A : (ι → ℝ) →ₗ[ℝ] V) (z : V) :
    Ω (∑ j, x j • A (Pi.single j 1)) z = ∑ j, x j * Ω (A (Pi.single j 1)) z := by
  change Ω.toBilinForm (∑ j, x j • A (Pi.single j 1)) z = _
  rw [map_sum, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]

theorem symplectic_apply_right_sum (Ω : SymplecticForm V) (y : ι → ℝ) (B : (ι → ℝ) →ₗ[ℝ] V) (v : V) :
    Ω v (B y) = ∑ j, y j * Ω v (B (Pi.single j 1)) := by
  rw [linearMap_apply_eq_sum B y]
  change Ω.toBilinForm v (∑ j, y j • B (Pi.single j 1)) = _
  rw [map_sum]
  simp only [map_smul, smul_eq_mul]

theorem symplectic_swap (Ω : SymplecticForm V) (x y : V) : Ω x y = -Ω y x := by
  have h := Ω.isAlt.neg_eq y x
  change Ω.toBilinForm x y = -Ω.toBilinForm y x
  linarith

/-- Along the segment of two tamed forms the pairing never degenerates. -/
theorem det_segmentPairing_ne_zero (h₁ : Ω₁.Tames J) (h₂ : Ω₂.Tames J) (A B : (ι → ℝ) →ₗ[ℝ] V)
    (hB : Injective B) (hsup : LinearMap.range A ⊔ LinearMap.range B = ⊤)
    (hiso₁ : ∀ x ∈ LinearMap.range B, ∀ y ∈ LinearMap.range B, Ω₁ x y = 0)
    (hiso₂ : ∀ x ∈ LinearMap.range B, ∀ y ∈ LinearMap.range B, Ω₂ x y = 0)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (segmentPairing Ω₁ Ω₂ A B t).det ≠ 0 := by
  let M := segmentPairing Ω₁ Ω₂ A B t
  change M.det ≠ 0
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Injective (Matrix.toLin' M)
  rw [← LinearMap.ker_eq_bot]
  apply (Submodule.eq_bot_iff _).mpr
  intro y hy
  have hMy : M *ᵥ y = 0 := LinearMap.mem_ker.mp hy
  let w := B y
  let f : V → ℝ := fun v ↦ (1 - t) * Ω₁ v w + t * Ω₂ v w
  have hrow (i : ι) : f (A (Pi.single i 1)) = 0 := by
    have hi := congrFun hMy i
    change ∑ j, M i j * y j = (0 : ℝ) at hi
    change (1 - t) * Ω₁ (A (Pi.single i 1)) (B y) + t * Ω₂ (A (Pi.single i 1)) (B y) = 0
    rw [symplectic_apply_right_sum Ω₁ y B, symplectic_apply_right_sum Ω₂ y B, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    rw [← hi]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [M, segmentPairing]
    ring
  have hA (c : ι → ℝ) : f (A c) = 0 := by
    rw [linearMap_apply_eq_sum A c]
    simp only [f, symplectic_apply_sum]
    have hz : ∀ j, (1 - t) * (c j * Ω₁ (A (Pi.single j 1)) w) + t * (c j * Ω₂ (A (Pi.single j 1)) w) =
        c j * f (A (Pi.single j 1)) := fun j ↦ by simp only [f]; ring
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    simp only [hz, hrow, mul_zero, Finset.sum_const_zero]
  have hBf (b : V) (hb : b ∈ LinearMap.range B) : f b = 0 := by
    simp only [f, hiso₁ b hb w ⟨y, rfl⟩, hiso₂ b hb w ⟨y, rfl⟩, mul_zero, add_zero]
  have hall (v : V) : f v = 0 := by
    have hv : v ∈ LinearMap.range A ⊔ LinearMap.range B := hsup ▸ Submodule.mem_top
    obtain ⟨l, ⟨c, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.mp hv
    have := hA c
    have := hBf r hr
    simp only [f, symplectic_apply_add] at *
    linarith
  have hw : w = 0 := by
    by_contra hw0
    have hJw : (1 - t) * Ω₁ (J w) w + t * Ω₂ (J w) w = 0 := hall (J w)
    rw [symplectic_swap Ω₁ (J w) w, symplectic_swap Ω₂ (J w) w] at hJw
    have p₁ : 0 < Ω₁ w (J w) := h₁ w hw0
    have p₂ : 0 < Ω₂ w (J w) := h₂ w hw0
    obtain ⟨ht0, ht1⟩ := ht
    rcases eq_or_lt_of_le ht1 with h | h
    · subst h
      linarith
    · have := mul_pos (sub_pos.mpr h) p₁
      have := mul_nonneg ht0 p₂.le
      linarith
  exact hB (hw.trans B.map_zero.symm)

/-- **The sign of the pairing determinant is the same for any two forms tamed by the same complex structure**, when
`range B` is isotropic for both and `range A ⊔ range B = ⊤`. -/
theorem pairingDet_pos_iff_of_tames (h₁ : Ω₁.Tames J) (h₂ : Ω₂.Tames J) (A B : (ι → ℝ) →ₗ[ℝ] V)
    (hB : Injective B) (hsup : LinearMap.range A ⊔ LinearMap.range B = ⊤)
    (hiso₁ : ∀ x ∈ LinearMap.range B, ∀ y ∈ LinearMap.range B, Ω₁ x y = 0)
    (hiso₂ : ∀ x ∈ LinearMap.range B, ∀ y ∈ LinearMap.range B, Ω₂ x y = 0) :
    0 < (symplecticBoundaryPairingMatrix Ω₁ A B).det ↔
      0 < (symplecticBoundaryPairingMatrix Ω₂ A B).det := by
  have hne := fun t (ht : t ∈ Icc (0 : ℝ) 1) ↦
    det_segmentPairing_ne_zero h₁ h₂ A B hB hsup hiso₁ hiso₂ ht
  have hc := (continuous_det_segmentPairing Ω₁ Ω₂ A B).continuousOn (s := Icc (0 : ℝ) 1)
  rw [← segmentPairing_zero Ω₁ Ω₂ A B, ← segmentPairing_one Ω₁ Ω₂ A B]
  have h0 := hne 0 ⟨le_rfl, zero_le_one⟩
  have h1 := hne 1 ⟨zero_le_one, le_rfl⟩
  constructor
  · intro hpos
    by_contra hneg
    have hlt : (segmentPairing Ω₁ Ω₂ A B 1).det < 0 := lt_of_le_of_ne (not_lt.mp hneg) h1
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc' zero_le_one hc ⟨hlt.le, hpos.le⟩
    exact hne t ht hzero
  · intro hpos
    by_contra hneg
    have hlt : (segmentPairing Ω₁ Ω₂ A B 0).det < 0 := lt_of_le_of_ne (not_lt.mp hneg) h0
    obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc zero_le_one hc ⟨hlt.le, hpos.le⟩
    exact hne t ht hzero

end JainFirst.Unconditional.Polygon.Caps.Degree
