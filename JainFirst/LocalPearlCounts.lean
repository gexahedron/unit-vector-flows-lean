module

public import JainFirst.LaurentPearl
public import JainFirst.RelativeMonotonicity
public import JainFirst.TrineCupCube
public import JainFirst.TrineFloerWeights

/-!
# Applying the Laurent calculation to the trine and antidiagonal

The Laurent exponent is the Maslov index divided by the corresponding minimal Maslov
number. The weights in the Laurent specialization are evaluations of the relative brane
class. The trine computation uses the one-marked evaluation degrees, the two-marked
evaluation cycles, and the classical Morse differential and cup product. The antidiagonal
uses only the integral index bounds.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory MonoidalCategory TauCeti
open scoped BigOperators LaurentPolynomial

set_option backward.isDefEq.respectTransparency false

namespace JainFirst

open FloerCountData

local notation "Lₜ" => TopCat.of TrineLevel

/-- Integral relative disc classes for the antidiagonal pair. -/
abbrev AntidiagonalDiscClass := ↥(antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2)

/-- The positive exponent of a trine Maslov-two disc is one. -/
def trineMaslovExponent : IntegralTrineRelativeSecondHomology →+ ℤ where
  toFun B := ∑ i, trineIntersection B i
  map_zero' := by simp
  map_add' B C := by simp [Finset.sum_add_distrib]

/-- The trine exponent is half the Maslov index. -/
theorem trineRelativeMaslov_eq_exponent (B : IntegralTrineRelativeSecondHomology) :
    trineRelativeMaslov B = 2 * trineMaslovExponent B :=
  trineRelativeMaslov_eq_intersection_sum B

private theorem trineMaslovExponent_basis (i : Fin 3) :
    trineMaslovExponent (trineDiagonalBasis i) = 1 := by
  have h := trineRelativeMaslov_eq_exponent (trineDiagonalBasis i)
  rw [trineRelativeMaslov_diagonalBasis] at h
  change (2 : ℤ) = 2 * trineMaslovExponent (trineDiagonalBasis i) at h
  omega

/-- The normalized degree on the antidiagonal relative disc group is the Laurent exponent. -/
def antidiagonalMaslovExponent : AntidiagonalDiscClass →+ ℤ :=
  antidiagonalSecondHomologyIso.hom.hom.toAddMonoidHom

/-- The antidiagonal exponent is one quarter of the Maslov index. -/
theorem antidiagonalRelativeMaslov_eq_exponent (B : AntidiagonalDiscClass) :
    antidiagonalRelativeMaslov B = 4 * antidiagonalMaslovExponent B :=
  antidiagonalRelativeMaslov_eq_degree_mul B

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]

/-- Class-refined trine counts on the four perfect-Morse generators. -/
abbrev TrinePearlCounts :=
  SingleObject (AddMonoidAlgebra (ZMod 2) IntegralTrineRelativeSecondHomology) (Fin 4)

/-- Class-refined antidiagonal counts on the two perfect-Morse generators. -/
abbrev AntidiagonalPearlCounts :=
  SingleObject (AddMonoidAlgebra (ZMod 2) AntidiagonalDiscClass) (Fin 2)

/-- Weight a trine count by the chosen ambient background lift and retain its Maslov exponent. -/
abbrev trinePearlLaurentCounts {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (counts : TrinePearlCounts) : SingleObject K[T;T⁻¹] (Fin 4) :=
  counts.map (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent)

/-- Weight the antidiagonal counts by a lift of the equal sphere weights and retain their
Maslov exponents. -/
abbrev antidiagonalPearlLaurentCounts {q : Kˣ}
    (β : BackgroundBrane antidiagonalPair (ModuleCat.of ℤ (Additive Kˣ))
      (antidiagonalSphereBackground q))
    (counts : AntidiagonalPearlCounts) : SingleObject K[T;T⁻¹] (Fin 2) :=
  counts.map (weightedLaurentSpecialization β.evaluate.toAddMonoidHom antidiagonalMaslovExponent)

/-- Identification of curvature counts with the one-marked evaluation degrees. The
degree-zero output represents the dual of the fundamental class. -/
@[expose]
def TrineCurvatureCount (counts : TrinePearlCounts) (n : Fin 3 → ZMod 2) : Prop :=
  ∀ z, counts.singleCoeff ![] z = if z = 0 then
    ∑ i, AddMonoidAlgebra.single (trineDiagonalBasis i) (n i) else 0

/-- Identification of each unary count from index one to index zero with the pairing of
the mod-two class represented by the index-one generator and the two-marked evaluation cycle. -/
@[expose]
def TrineFirstDifferentialCount (counts : TrinePearlCounts)
    (a : SingularCohomologyOver (ZMod 2) Lₜ 1) (ev : Fin 3 → TrineModTwoH₁) : Prop :=
  counts.singleCoeff ![1] 0 = ∑ i, AddMonoidAlgebra.single (trineDiagonalBasis i)
    ((Lₜ).singularKronecker (ZMod 2) 1 a (ev i))

private theorem trineLaurent_map_sum_basis {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (n : Fin 3 → ZMod 2) :
    weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent
        (∑ i, AddMonoidAlgebra.single (trineDiagonalBasis i) (n i)) =
      AddMonoidAlgebra.single (1 : ℤ)
        (∑ i, ZMod.castHom (dvd_refl 2) K (n i) * trineDiscWeight β i) := by
  simp only [map_sum, weightedLaurentSpecialization_single, trineMaslovExponent_basis,
    trineDiscWeight, LinearMap.toAddMonoidHom_coe]
  exact (map_sum (AddMonoidAlgebra.singleAddHom (R := K) (1 : ℤ))
    (fun i : Fin 3 ↦ ZMod.castHom (dvd_refl 2) K (n i) * trineDiscWeight β i) Finset.univ).symm

/-- The weighted curvature is the one-marked weighted sum at exponent one, on the
degree-zero generator. -/
theorem trinePearlLaurent_curvatureFormula {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (counts : TrinePearlCounts) (n : Fin 3 → ZMod 2)
    (hcurv : TrineCurvatureCount counts n) (z : Fin 4) :
    (trinePearlLaurentCounts β counts).singleCoeff ![] z =
      if z = 0 then AddMonoidAlgebra.single (1 : ℤ)
        (∑ i, ZMod.castHom (dvd_refl 2) K (n i) * trineDiscWeight β i) else 0 := by
  rw [trinePearlLaurentCounts, singleCoeff_map, hcurv z]
  by_cases h : z = 0
  · simp only [ite_eq_left h]
    exact trineLaurent_map_sum_basis β n
  · simp only [ite_eq_right h, map_zero]

/-- Every weighted trine curvature matrix entry vanishes, retaining the Laurent variable. -/
theorem trinePearlLaurent_curvature_eq_zero {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : K)⁻¹) = 0) (counts : TrinePearlCounts) (n : Fin 3 → ZMod 2)
    (hn : ∀ i, n i = n 0) (hcurv : TrineCurvatureCount counts n) :
    ∀ z, (trinePearlLaurentCounts β counts).singleCoeff ![] z = 0 := by
  intro z
  rw [trinePearlLaurent_curvatureFormula β counts n hcurv]
  split
  · rw [sum_weightedTrineCounts_eq_zero _ (trineDiscWeight_sum_eq_zero hq β) n hn,
      AddMonoidAlgebra.single_zero]
  · rfl

/-- The first differential entry is the two-marked weighted pairing sum at exponent one. -/
theorem trinePearlLaurent_firstFormula {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (counts : TrinePearlCounts) (a : SingularCohomologyOver (ZMod 2) Lₜ 1)
    (ev : Fin 3 → TrineModTwoH₁) (hfirst : TrineFirstDifferentialCount counts a ev) :
    (trinePearlLaurentCounts β counts).singleCoeff ![1] 0 =
      AddMonoidAlgebra.single (1 : ℤ)
        (∑ i, ZMod.castHom (dvd_refl 2) K ((Lₜ).singularKronecker (ZMod 2) 1 a (ev i)) *
          trineDiscWeight β i) := by
  rw [trinePearlLaurentCounts, singleCoeff_map, hfirst, trineLaurent_map_sum_basis]

/-- The whole matrix entry from degree one to degree zero vanishes. This entry contains
the first differential on the degree-one generator. -/
theorem trinePearlLaurent_first_eq_zero {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : K)⁻¹) = 0) (counts : TrinePearlCounts) (n : Fin 3 → ZMod 2)
    (hn : ∀ i, n i = n 0) (a : SingularCohomologyOver (ZMod 2) Lₜ 1) (ha : a ≠ 0)
    (ev : Fin 3 → TrineModTwoH₁) (hev : ∀ i, ev i = n i • trineDiscBoundaryModTwo i)
    (hfirst : TrineFirstDifferentialCount counts a ev) :
    (trinePearlLaurentCounts β counts).singleCoeff ![1] 0 = 0 := by
  rw [trinePearlLaurent_firstFormula β counts a ev hfirst,
    trine_weightedFirstDifferentialCoefficient_eq_zero _ (trineDiscWeight_sum_eq_zero hq β)
      n hn a ha ev hev, AddMonoidAlgebra.single_zero]

/-- The constant product in the perfect Morse basis agrees with the ordinary singular
cup product under degreewise Morse-to-singular cohomology identifications. -/
@[expose]
def TrineClassicalProduct (c : SingleObject K[T;T⁻¹] (Fin 4))
    (u : ∀ i : Fin 4, K ≃ₗ[K] SingularCohomologyOver K Lₜ i.val) : Prop :=
  ∀ (i j z : Fin 4) (h : i.val + j.val = z.val),
    u z ((c.singleCoeff ![i, j] z).coeff 0) =
      (Lₜ).singularCup K (λ_ _).inv (λ_ _).hom i.val j.val z.val h (u i 1) (u j 1)

omit [IsAlgClosed K] in
private theorem trineClassicalProduct_square_cube
    (c : SingleObject K[T;T⁻¹] (Fin 4))
    (u : ∀ i : Fin 4, K ≃ₗ[K] SingularCohomologyOver K Lₜ i.val)
    (hCup : TrineClassicalProduct c u) :
    (c.singleCoeff ![1, 1] 2).coeff 0 ≠ 0 ∧ (c.singleCoeff ![1, 2] 3).coeff 0 ≠ 0 := by
  obtain ⟨a, h₁, h₂, h₃⟩ := trine_singularCohomology_generated_in_positive_degrees K
  let sq := (Lₜ).singularCup K (λ_ _).inv (λ_ _).hom 1 1 2 rfl a a
  let cb := (Lₜ).singularCup K (λ_ _).inv (λ_ _).hom 1 2 3 rfl a sq
  have hne (i : Fin 4) : u i 1 ≠ 0 := (u i).map_ne_zero_iff.mpr one_ne_zero
  have hs : sq ≠ 0 := by
    obtain ⟨s, hs⟩ := h₂ (u 2 1)
    change s • sq = u 2 1 at hs
    exact fun h ↦ hne 2 (hs.symm.trans (by rw [h, smul_zero]))
  have hc : cb ≠ 0 := by
    obtain ⟨s, hs⟩ := h₃ (u 3 1)
    change s • cb = u 3 1 at hs
    exact fun h ↦ hne 3 (hs.symm.trans (by rw [h, smul_zero]))
  obtain ⟨s, hsa⟩ := h₁ (u 1 1)
  obtain ⟨t, hts⟩ := h₂ (u 2 1)
  change t • sq = u 2 1 at hts
  have hsn : s ≠ 0 := fun h ↦ hne 1 (hsa.symm.trans (by rw [h, zero_smul]))
  have htn : t ≠ 0 := fun h ↦ hne 2 (hts.symm.trans (by rw [h, zero_smul]))
  constructor
  · intro h
    have h' := hCup 1 1 2 rfl
    rw [h, map_zero, ← hsa, map_smul, map_smul, LinearMap.smul_apply] at h'
    exact (smul_ne_zero hsn (smul_ne_zero hsn hs)) h'.symm
  · intro h
    have h' := hCup 1 2 3 rfl
    rw [h, map_zero, ← hsa, ← hts, map_smul, map_smul, LinearMap.smul_apply] at h'
    exact (smul_ne_zero htn (smul_ne_zero hsn hc)) h'.symm

/-- The trine unary and nullary operations vanish over the finite Laurent coefficients,
given the class-refined counts and their geometric comparison identities. -/
theorem trinePearlLaurent_counts_eq_zero {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (hq : ∑ i, ((q i : K)⁻¹) = 0) (counts : TrinePearlCounts)
    (hindex : counts.ClassIndex trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (hboundary : counts.BoundaryIdentity) (n : Fin 3 → ZMod 2) (hn : ∀ i, n i = n 0)
    (hcurv : TrineCurvatureCount counts n)
    (a : SingularCohomologyOver (ZMod 2) Lₜ 1) (ha : a ≠ 0)
    (ev : Fin 3 → TrineModTwoH₁) (hev : ∀ i, ev i = n i • trineDiscBoundaryModTwo i)
    (hfirst : TrineFirstDifferentialCount counts a ev)
    (hMorse : ∀ i z, ((trinePearlLaurentCounts β counts).singleCoeff ![i] z).coeff 0 = 0)
    (u : ∀ i : Fin 4, K ≃ₗ[K] SingularCohomologyOver K Lₜ i.val)
    (hCup : TrineClassicalProduct (trinePearlLaurentCounts β counts) u) :
    (∀ z, (trinePearlLaurentCounts β counts).singleCoeff ![] z = 0) ∧
      ∀ i z, (trinePearlLaurentCounts β counts).singleCoeff ![i] z = 0 := by
  have h₀ := trinePearlLaurent_curvature_eq_zero β hq counts n hn hcurv
  have h₁ := trinePearlLaurent_first_eq_zero β hq counts n hn a ha ev hev hfirst
  have hi := hindex.laurentIndex β.evaluate.toAddMonoidHom trineMaslovExponent (by decide)
    trineRelativeMaslov_eq_exponent
  obtain ⟨hs, hc⟩ := trineClassicalProduct_square_cube _ u hCup
  exact ⟨h₀, trineLaurentUnary_eq_zero _ hi (counts.boundaryIdentity_map _ hboundary)
    h₀ hMorse (by rw [h₁]; simp) hs hc⟩

/-- The antidiagonal has no positive-index nullary counts, because its Maslov indices
are multiples of four and the nullary expected dimension requires index at most two. -/
theorem antidiagonalPearl_classCurvature_eq_zero (counts : AntidiagonalPearlCounts)
    (hindex : counts.ClassIndex antidiagonalPearlDegree
      antidiagonalRelativeMaslov.hom.toAddMonoidHom) :
    ∀ z, counts.singleCoeff ![] z = 0 := by
  intro z
  ext B
  by_contra hb
  obtain ⟨_, h, hp⟩ := hindex 0 ![] z B (by simpa using hb)
  let μ : ℤ := antidiagonalRelativeMaslov B
  obtain ⟨m, hm⟩ : (4 : ℤ) ∣ μ := four_dvd_antidiagonalRelativeMaslov B
  have hp' : 0 < μ := hp rfl
  have hz : 0 ≤ antidiagonalPearlDegree z := by simp [antidiagonalPearlDegree]
  have hdeg : antidiagonalPearlDegree z + μ = 2 := by simpa using h
  omega

/-- The antidiagonal Laurent nullary and unary operations vanish for the equal-weight
background. The differential is excluded by the degrees zero and two. -/
theorem antidiagonalPearlLaurent_counts_eq_zero {q : Kˣ}
    (β : BackgroundBrane antidiagonalPair (ModuleCat.of ℤ (Additive Kˣ))
      (antidiagonalSphereBackground q)) (counts : AntidiagonalPearlCounts)
    (hindex : counts.ClassIndex antidiagonalPearlDegree
      antidiagonalRelativeMaslov.hom.toAddMonoidHom) :
    (∀ z, (antidiagonalPearlLaurentCounts β counts).singleCoeff ![] z = 0) ∧
      ∀ i z, (antidiagonalPearlLaurentCounts β counts).singleCoeff ![i] z = 0 := by
  refine ⟨fun z ↦ ?_, ?_⟩
  · rw [antidiagonalPearlLaurentCounts, singleCoeff_map,
      antidiagonalPearl_classCurvature_eq_zero counts hindex, map_zero]
  · apply antidiagonalLaurentUnary_eq_zero
    exact hindex.laurentIndex β.evaluate.toAddMonoidHom antidiagonalMaslovExponent (by decide)
      antidiagonalRelativeMaslov_eq_exponent

end JainFirst
