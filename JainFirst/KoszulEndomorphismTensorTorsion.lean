module

public import JainFirst.KoszulEndomorphismTensorCritical
import all JainFirst.MatrixFactorization
import all JainFirst.KoszulEndomorphism
import all JainFirst.KoszulEndomorphismTensor
import all JainFirst.KoszulEndomorphismTensorClifford
import all JainFirst.KoszulEndomorphismTensorKoszul
import all JainFirst.KoszulEndomorphismTensorOdd
import all JainFirst.KoszulEndomorphismTensorCritical
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Basic
import all TauCeti.CommutativeAlgebra.MatrixFactorization.Tensor.Basic
import all TauCeti.Algebra.Homology.Curved.Duplex
import all TauCeti.Algebra.Homology.Curved.HomComplex
import all TauCeti.Algebra.Homology.Curved.Tensor

/-!
# Each `aᵢ` kills the unit class

For the `N`-variable Koszul factorization, `aᵢ · id` is null-homotopic: it is the boundary of
`ηᵢ = 1 ⊗ ⋯ ⊗ (0, 1) ⊗ ⋯ ⊗ 1`. Hence `aᵢ • [id] = 0` in `H⁰(End K)`. At the critical point
`aᵢ = tᵢ`, so `[id]` spans a copy of `K = R ⧸ (t₀, …, tₙ)` inside `H⁰(End K)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory TauCeti
open TauCeti.CurvedDuplex

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.KoszulEndomorphismTensor

universe u

variable {R : Type u} [CommRing R]

/-- The contracting cochain `η = (0, 1)` of the rank-one factorization: `D η = a · id`. -/
def baseEta (q : R × R) :
    OddCochain (KoszulEndomorphism.koszul q.1 q.2 rfl).obj
      (KoszulEndomorphism.koszul q.1 q.2 rfl).obj :=
  (0, 𝟙 (FGModuleCat.of R R))

theorem oddDifferential_baseEta (q : R × R) :
    oddDifferential _ _ (baseEta q) =
      q.1 • ((𝟙 _, 𝟙 _) : EvenCochain (KoszulEndomorphism.koszul q.1 q.2 rfl).obj
        (KoszulEndomorphism.koszul q.1 q.2 rfl).obj) := by
  rw [oddDifferential_apply]
  ext <;> simp [baseEta, KoszulEndomorphism.koszul]

/-- `ηᵢ`, the null-homotopy of `aᵢ · id`. -/
def eta : (n : ℕ) → (p : Fin (n + 1) → R × R) → Fin (n + 1) →
    OddCochain (koszulTensor n p).obj (koszulTensor n p).obj
  | 0, p, _ => baseEta (p 0)
  | n + 1, p, i => Fin.cases (oddLeft _ (baseEta (p 0)))
      (fun j ↦ oddRight _ (eta n (fun i ↦ p i.succ) j)) i

theorem oddDifferential_eta :
    ∀ (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)),
      oddDifferential _ _ (eta n p i) =
        (p i).1 • ((𝟙 _, 𝟙 _) : EvenCochain (koszulTensor n p).obj (koszulTensor n p).obj)
  | 0, p, i => by
    rw [Fin.fin_one_eq_zero i]
    exact oddDifferential_baseEta (p 0)
  | n + 1, p, i => by
    cases i using Fin.cases with
    | zero =>
      exact (oddDifferential_oddLeft (baseEta (p 0))).trans
        (by rw [oddDifferential_baseEta, map_smul, evenLeft_id]; rfl)
    | succ j =>
      exact (oddDifferential_oddRight (eta n (fun i ↦ p i.succ) j)).trans
        (by rw [oddDifferential_eta n, map_smul, evenRight_id]; rfl)

theorem evenClass_smul {w : R} (Y : TauCeti.MatrixFactorization R w) (r : R)
    (z : LinearMap.ker (evenShort Y).g.hom) : evenClass Y (r • z) = r • evenClass Y z := by
  simp only [evenClass, Submodule.Quotient.mk_smul, map_smul]

/-- **`aᵢ • [id] = 0`** in `H⁰(End K)`. -/
theorem smul_unitClass_koszulTensor (n : ℕ) (p : Fin (n + 1) → R × R) (i : Fin (n + 1)) :
    (p i).1 • unitClass (koszulTensor n p) = 0 := by
  rw [unitClass, ← evenClass_smul, evenClass_eq_zero_iff]
  refine ⟨toModOdd _ (eta n p i), ?_⟩
  rw [oddDifferential_toModOdd, oddDifferential_eta]
  rfl

namespace Critical

variable {K : Type u} [Field K] {n : ℕ}

/-- At the critical point, `tᵢ • [id] = 0` while `[id] ≠ 0`. -/
theorem X_smul_unitClass (μ : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (MvPowerSeries.X i : MvPowerSeries (Fin (n + 1)) K) • unitClass (koszulData μ) = 0 :=
  smul_unitClass_koszulTensor n (criticalData μ) i

end Critical

end JainFirst.KoszulEndomorphismTensor
