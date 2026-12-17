module

public import TauCeti.Geometry.Symplectic.Lagrangian.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! The actual symplectic pairing of two transverse real boundary frames is nonsingular. -/

public noncomputable section

open Function Matrix Set TauCeti

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

/-- The ordinary coordinate matrix of the pairing of the two ordered frames. -/
@[expose] def symplecticBoundaryPairingMatrix (ω : SymplecticForm V)
    (A B : (ι → ℝ) →ₗ[ℝ] V) : Matrix ι ι ℝ :=
  fun i j ↦ ω (A (Pi.single i 1)) (B (Pi.single j 1))

private theorem sum_smul_coordinate_apply (A : (ι → ℝ) →ₗ[ℝ] V) (x : ι → ℝ) :
    A x = ∑ j, x j • A (Pi.single j 1) := by
  have h : ∑ j, x j • Pi.single j (1 : ℝ) = x := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite, Pi.smul_apply, smul_eq_mul]
  rw [← h, map_sum]
  simp only [map_smul]
  congr 1
  funext i
  simp [Finset.sum_apply, Pi.single_apply, mul_ite, Pi.smul_apply, smul_eq_mul]

/-- Transverse tangent images make the symplectic pairing of the two physical
boundary bases invertible. -/
theorem det_symplecticBoundaryPairingMatrix_ne_zero
    (ω : SymplecticForm V) (A B : (ι → ℝ) →ₗ[ℝ] V)
    (hB : Injective B) (hIso : ω.IsIsotropic B.range) (hAB : IsCompl A.range B.range) :
    (symplecticBoundaryPairingMatrix ω A B).det ≠ 0 := by
  let M := symplecticBoundaryPairingMatrix ω A B
  change M.det ≠ 0
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  change Injective (Matrix.toLin' M)
  rw [← LinearMap.ker_eq_bot]
  apply (Submodule.eq_bot_iff _).mpr
  intro y hy
  have hMy : M *ᵥ y = 0 := LinearMap.mem_ker.mp hy
  have hRows (i : ι) : ω (A (Pi.single i 1)) (B y) = 0 := by
    have hi := congrFun hMy i
    change ∑ j, ω (A (Pi.single i 1)) (B (Pi.single j 1)) * y j = (0 : ℝ) at hi
    change ω.toBilinForm (A (Pi.single i 1)) (B y) = 0
    rw [sum_smul_coordinate_apply B y, map_sum]
    simp only [map_smul, smul_eq_mul, mul_comm] at ⊢ hi
    exact hi
  have hAll (x : V) : ω x (B y) = 0 := by
    have hMem : x ∈ A.range ⊔ B.range := hAB.sup_eq_top.symm ▸ Submodule.mem_top
    obtain ⟨l, ⟨c, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.mp hMem
    have hBR := SymplecticForm.isIsotropic_iff.mp hIso r hr (B y) ⟨y, rfl⟩
    change ω.toBilinForm (A c + r) (B y) = 0
    rw [map_add, LinearMap.add_apply]
    change ω.toBilinForm (A c) (B y) + ω r (B y) = 0
    rw [hBR, add_zero, sum_smul_coordinate_apply A c, map_sum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    rw [map_smul, LinearMap.smul_apply]
    change c j • ω (A (Pi.single j 1)) (B y) = 0
    rw [hRows j, smul_zero]
  exact hB ((ω.nondegenerate.2 (B y) hAll).trans B.map_zero.symm)

end JainFirst.Native.StripAnalysis

