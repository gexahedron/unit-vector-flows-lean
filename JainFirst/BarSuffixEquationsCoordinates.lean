module

public import JainFirst.ParityBarFactorization
import all JainFirst.ParityBarSuffix
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Coordinate identities for the finite suffix module

Taking a coordinate in the suffix factor turns the checked coalgebra identities into
finite matrix identities. The results hold for every finite basis; neither ordering
nor homogeneity of that basis is assumed here.
-/

public noncomputable section

open scoped BigOperators TensorProduct

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.AInfinityCategory.TwoSidedBar

universe u v w

section Coordinates

variable {K : Type w} [Field K] {M V : Type*}
  [AddCommMonoid M] [Module K M] [AddCommMonoid V] [Module K V]
  {ι : Type*} [Fintype ι] (b : Module.Basis ι K V)

/-- Read one coordinate in the right factor of a tensor product. -/
def rightCoordinate (j : ι) : M ⊗[K] V →ₗ[K] M :=
  (TensorProduct.rid K M).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (b.coord j)

omit [Fintype ι] in
/-- On a pure tensor, a right coordinate is scalar multiplication by the basis coordinate. -/
@[simp]
theorem rightCoordinate_tmul (j : ι) (x : M) (y : V) :
    rightCoordinate b j (x ⊗ₜ[K] y) = b.repr y j • x := by
  simp [rightCoordinate]

/-- A tensor is the sum of its right coordinates tensored with the basis vectors. -/
theorem sum_rightCoordinate (z : M ⊗[K] V) :
    ∑ j, rightCoordinate b j z ⊗ₜ[K] b j = z := by
  classical
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    simp only [rightCoordinate_tmul, TensorProduct.smul_tmul]
    rw [← TensorProduct.tmul_sum, b.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

/-- Applying a linear map to the right factor is matrix multiplication in the chosen basis. -/
theorem rightCoordinate_lTensor (d : Module.End K V) (j : ι) (z : M ⊗[K] V) :
    rightCoordinate b j (d.lTensor M z) =
      ∑ i, b.repr (d (b i)) j • rightCoordinate b i z := by
  classical
  conv_lhs => rw [← sum_rightCoordinate b z]
  simp only [map_sum, LinearMap.lTensor_tmul, rightCoordinate_tmul]

/-- Coordinates of a linear image are obtained by expanding the source in its basis. -/
theorem rightCoordinate_apply (r : V →ₗ[K] M ⊗[K] V) (j : ι) (x : V) :
    rightCoordinate b j (r x) =
      ∑ i, b.repr x i • rightCoordinate b j (r (b i)) := by
  classical
  conv_lhs => rw [← b.sum_repr x]
  simp only [map_sum, map_smul]

omit [Fintype ι] in
/-- Tensors whose right factor lies in a prescribed submodule. -/
def tensorRight (S : Submodule K V) : Submodule K (M ⊗[K] V) :=
  Submodule.map₂ (TensorProduct.mk K M V) ⊤ S

omit [Fintype ι] in
/-- Enlarging the allowed right factor enlarges its tensor submodule. -/
theorem tensorRight_mono {S T : Submodule K V} (hST : S ≤ T) :
    tensorRight (M := M) S ≤ tensorRight T := by
  apply Submodule.map₂_le.mpr
  intro x hx y hy
  exact Submodule.apply_mem_map₂ (TensorProduct.mk K M V) hx (hST hy)

omit [Fintype ι] in
/-- A coordinate vanishing on the allowed right factors vanishes on their tensor submodule. -/
theorem rightCoordinate_eq_zero_of_tensorRight (S : Submodule K V) (j : ι)
    (hj : ∀ y ∈ S, b.repr y j = 0) {z : M ⊗[K] V}
    (hz : z ∈ tensorRight S) : rightCoordinate b j z = 0 := by
  have hle : tensorRight (M := M) S ≤ LinearMap.ker (rightCoordinate b j) := by
    apply Submodule.map₂_le.mpr
    intro x _ y hy
    change rightCoordinate b j (x ⊗ₜ[K] y) = 0
    rw [rightCoordinate_tmul, hj y hy, zero_smul]
  exact hle hz

/-- A coaction lowering a finite weighted filtration has strictly triangular coefficients. -/
theorem coaction_triangular_of_lowers_filtration {l : ℕ}
    (c : Module.Basis (Fin l) K V) (F : ℕ → Submodule K V) (weight : Fin l → ℕ)
    (hweight : Monotone weight) (hpos : ∀ i, 0 < weight i)
    (hmem : ∀ n x, x ∈ F n ↔ ∀ i, weight i ≤ n → c.repr x i = 0)
    (r : V →ₗ[K] M ⊗[K] V)
    (hr : ∀ n x, x ∈ F n → r x ∈ tensorRight (F (n + 1)))
    (i j : Fin l) (hji : j ≤ i) : rightCoordinate c j (r (c i)) = 0 := by
  classical
  have hc : c i ∈ F (weight i - 1) := by
    apply (hmem _ _).mpr
    intro k hk
    have hki : k ≠ i := by intro h; subst k; have := hpos i; omega
    simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne hki]
  apply rightCoordinate_eq_zero_of_tensorRight c _ j ?_ (hr _ _ hc)
  intro y hy
  exact (hmem _ _).mp hy j (by have := hpos i; have := hweight hji; omega)

end Coordinates

section Suffix

variable {K : Type w} [Field K] [CharP K 2] {O : Type u}
  {Q : ParityLinearQuiver.{u, v, w} K O} (C : AInfinityCategory Q) (X A Y : O)
  {N l : ℕ} (b : Module.Basis (Fin l) K (suffixes (Q := Q) X A Y N))

/-- The scalar matrix of the suffix differential, with source index first. -/
def suffixScalar (i j : Fin l) : K :=
  b.repr (suffixDifferential X A Y C N (b i)) j

/-- The first-letter deletion matrix in a finite suffix basis. -/
def suffixDeletion (i j : Fin l) : Q.hom A A :=
  rightCoordinate b j (stripSuffix X A Y N (b i))

/-- The differential of a suffix basis vector is its scalar matrix expansion. -/
theorem suffixDifferential_basis (i : Fin l) :
    suffixDifferential X A Y C N (b i) = ∑ j, suffixScalar C X A Y b i j • b j :=
  (b.sum_repr _).symm

omit [CharP K 2] in
/-- The deletion coaction of a suffix basis vector is its matrix expansion. -/
theorem stripSuffix_basis (i : Fin l) :
    stripSuffix X A Y N (b i) = ∑ j, suffixDeletion X A Y b i j ⊗ₜ[K] b j :=
  (sum_rightCoordinate b _).symm

omit [CharP K 2] in
/-- The incoming row reconstructs the first-arrow cut in the finite suffix basis. -/
theorem firstCut_basis (z : Chains (Q := Q) X A Y) :
    firstCut X A Y N z = ∑ j, suffixInput X A Y b z j ⊗ₜ[K] b j :=
  (sum_rightCoordinate b _).symm

/-- The proposed twisting matrix is the sum of its scalar and deletion matrices. -/
theorem suffixTwisting_eq (unit : Q.hom A A) (i j : Fin l) :
    suffixTwisting X A Y C b unit i j =
      suffixScalar C X A Y b i j • unit + suffixDeletion X A Y b i j := by
  rfl

/-- The scalar suffix matrix squares to zero. -/
theorem suffixScalar_square (i j : Fin l) :
    ∑ k, suffixScalar C X A Y b i k * suffixScalar C X A Y b k j = 0 := by
  have h := congrArg (b.coord j)
    (LinearMap.congr_fun (suffixDifferential_square X A Y C N) (b i))
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at h
  change (b.coord j) (suffixDifferential X A Y C N
    (suffixDifferential X A Y C N (b i))) = 0 at h
  rw [suffixDifferential_basis C X A Y b i] at h
  simpa only [map_sum, map_smul, smul_eq_mul, suffixScalar, Module.Basis.coord_apply] using h

/-- The matrix coefficient of the checked deletion identity. -/
theorem suffixDeletion_differential (i j : Fin l) :
    (∑ k, suffixScalar C X A Y b i k • suffixDeletion X A Y b k j) +
        (∑ k, suffixScalar C X A Y b k j • suffixDeletion X A Y b i k) =
      rightCoordinate b j (evaluateSuffixPrefixes X A Y C N (b i)) := by
  have h := congrArg (rightCoordinate b j) (stripSuffix_differential X A Y C N (b i))
  rw [map_add, rightCoordinate_apply, rightCoordinate_lTensor] at h
  exact h

/-- The outgoing column applied after the scalar matrix evaluates the whole suffix. -/
theorem suffixOutput_scalar (i : Fin l) :
    (∑ j, suffixScalar C X A Y b i j • suffixOutput X A Y N (b j)) =
      (BarPaths.taylor C (label X A Y) (b i).val) (1, 2) := by
  have h := suffixOutput_differential X A Y C N (b i)
  rw [suffixDifferential_basis C X A Y b i, map_sum] at h
  simpa only [map_smul] using h

/-- The incoming-row coefficient of the checked first-cut identity. -/
theorem suffixInput_differential (z : Chains (Q := Q) X A Y)
    (hz : z ∈ lengthFiltration X A Y N) (j : Fin l) :
    suffixInput X A Y b (differential C X A Y z) j =
      rightCoordinate b j (evaluateBarPrefixes X A Y C N z) +
        ∑ i, suffixScalar C X A Y b i j • suffixInput X A Y b z i := by
  have h := congrArg (rightCoordinate b j) (firstCut_differential X A Y C N z hz)
  rw [map_add, rightCoordinate_lTensor] at h
  exact h

/-- On a finite bar cycle the two incoming-row differential terms cancel. -/
theorem suffixInput_cycle (z : cyclesZero C X A Y)
    (hz : z.val ∈ lengthFiltration X A Y N) (j : Fin l) :
    rightCoordinate b j (evaluateBarPrefixes X A Y C N z.val) +
        ∑ i, suffixScalar C X A Y b i j • suffixInput X A Y b z.val i = 0 := by
  rw [← suffixInput_differential C X A Y b z.val hz,
    LinearMap.mem_ker.mp z.property.2]
  change rightCoordinate b j (firstCut X A Y N 0) = 0
  rw [map_zero, map_zero]

end Suffix

end JainFirst.AInfinityCategory.TwoSidedBar
