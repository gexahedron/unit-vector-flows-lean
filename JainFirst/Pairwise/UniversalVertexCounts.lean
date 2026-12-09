module

public import JainFirst.Pairwise.UniversalTrineCoefficients
public import JainFirst.Pairwise.VertexCounts
public import JainFirst.Pairwise.SemilinearVertexCancellation

/-!
# Specialization of the same finite vertex counts

A complete finite strip carrier and its integer exponents define a count
over the universal localization. Evaluation commutes with every weight and
finite sum. Universal vanishing therefore gives the original weighted count
for every nonzero characteristic-two trine, including algebraically dependent
weights.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Pairwise.UniversalVertexCounts

open UniversalTrineCoefficients

set_option backward.isDefEq.respectTransparency false

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The actual unit monomial of an integer exponent vector. -/
def monomial (f : Fin 3 → Rˣ) (n : Fin 3 → ℤ) : R :=
  ((∏ i, f i ^ n i : Rˣ) : R)

theorem map_monomial (φ : R →+* S) (f : Fin 3 → Rˣ) (n : Fin 3 → ℤ) :
    φ (monomial f n) = monomial (fun i ↦ Units.map φ.toMonoidHom (f i)) n := by
  have h := map_prod (Units.map φ.toMonoidHom) (fun i : Fin 3 ↦ f i ^ n i) Finset.univ
  simp only [map_zpow] at h
  exact congrArg (fun u : Sˣ ↦ (u : S)) h

/-- Coefficient evaluation specializes every individual strip weight. -/
theorem specialize_monomial {K : Type*} [CommRing K] [CharP K 2]
    (f : Fin 3 → Kˣ) (hf : (f 0 : K) + f 1 + f 2 = 0) (n : Fin 3 → ℤ) :
    specialize f hf (monomial trine n) = monomial f n := by
  rw [map_monomial]
  congr 1
  funext i
  apply Units.ext
  exact specialize_trine f hf i

/-- The coefficient automorphism is the actual permutation of trine units. -/
theorem swap_monomial (n : Fin 3 → ℤ) :
    swap (monomial trine n) = monomial (fun i ↦ trine (swapIndex i)) n := by
  change swap.toRingHom (monomial trine n) = _
  rw [map_monomial]
  congr 1
  funext i
  apply Units.ext
  exact swap_trine i

variable {ι : Type*} [Fintype ι]

/-- The universal finite count on the supplied geometric carrier. -/
def universalCount (n : ι → Fin 3 → ℤ) : Coeff := ∑ u, monomial trine (n u)

/-- Evaluation preserves the finite carrier and specializes its exact sum. -/
theorem specialize_universalCount {K : Type*} [CommRing K] [CharP K 2]
    (f : Fin 3 → Kˣ) (hf : (f 0 : K) + f 1 + f 2 = 0) (n : ι → Fin 3 → ℤ) :
    specialize f hf (universalCount n) = ∑ u, monomial f (n u) := by
  simp only [universalCount, map_sum, specialize_monomial]

theorem count_zero_of_universalCount_zero {K : Type*} [CommRing K] [CharP K 2]
    (f : Fin 3 → Kˣ) (hf : (f 0 : K) + f 1 + f 2 = 0) (n : ι → Fin 3 → ℤ)
    (h : universalCount n = 0) : ∑ u, monomial f (n u) = 0 := by
  rw [← specialize_universalCount f hf n, h, map_zero]

variable {K : Type} [Field K] [CharP K 2] {f : Fin 3 → Kˣ}

/-- Reuse the repository's complete finite vertex carrier and exponent map. -/
def universalMatrix (V : VertexStrips f) : Matrix (Fin 4) (Fin 4) Coeff :=
  fun y x ↦ universalCount (fun u : V.Strip x y ↦ V.exponent u)

/-- The original native-exponent count is the term-by-term specialization
of the universal matrix on that very same carrier. -/
theorem specialize_universalMatrix (V : VertexStrips f)
    (hf : (f 0 : K) + f 1 + f 2 = 0) :
    (universalMatrix V).map (specialize f hf) = V.count := by
  ext y x
  change specialize f hf (universalCount (fun u : V.Strip x y ↦ V.exponent u)) = _
  rw [specialize_universalCount]
  rfl

theorem count_zero_of_universalMatrix_zero (V : VertexStrips f)
    (hf : (f 0 : K) + f 1 + f 2 = 0) (h : universalMatrix V = 0) : V.count = 0 := by
  rw [← specialize_universalMatrix V hf, h]
  ext i j
  exact map_zero (specialize f hf)

/-- The ordinary square and semilinear gauge over the universal domain
imply vanishing for the original coefficient field. The carrier, exponents
and all choices of endpoint references are unchanged. -/
theorem count_zero_of_universal_symmetry (V : VertexStrips f)
    (hf : (f 0 : K) + f 1 + f 2 = 0)
    (s₁ s₂ s₃ s₄ : Coeff) (g : Fin 4 → Coeffˣ)
    (hshape : universalMatrix V = ReversalCancellation.differential 0 0 s₁ s₂ s₃ s₄)
    (hSquare : universalMatrix V * universalMatrix V = 0)
    (hGauge : universalMatrix V * Matrix.diagonal (fun i ↦ (g i : Coeff)) =
      Matrix.diagonal (fun i ↦ (g i : Coeff)) *
        SemilinearVertexCancellation.swapMatrix swap (universalMatrix V)) :
    V.count = 0 := by
  apply count_zero_of_universalMatrix_zero V hf
  rw [hshape] at hSquare hGauge ⊢
  exact SemilinearVertexCancellation.zero_of_square_and_diagonal_gauge
    swap s₁ s₂ s₃ s₄ g hSquare hGauge

end JainFirst.Pairwise.UniversalVertexCounts
