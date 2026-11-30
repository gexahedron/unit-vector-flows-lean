module

public import JainFirst.LocalPearlCounts
public import TauCeti.AlgebraicTopology.Cohomology.Sphere.Basic
import TauCeti.AlgebraicTopology.Cohomology.DegreeZero
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Local pearl cohomology and periodic specialization

The Laurent and specialized complexes are the two-periodic Hom complexes of the
one-object count categories. The computed vanishing makes their cohomology the free
module on the generators, in each parity. After setting the Laurent variable to one,
these generators give the singular cohomology of real projective three-space and the
two-sphere with degrees folded modulo two. The even cohomology witnesses are suitable
for `FloerTensor.nontrivial_homology_tensor`.
-/

public noncomputable section

open CategoryTheory AlgebraicTopology TauCeti
open scoped BigOperators LaurentPolynomial DirectSum

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.FloerCountData

variable {K I : Type} [Field K] [CharP K 2] [Fintype I]
  (c : SingleObject K[T;T⁻¹] I) {degree : I → ℤ} {N : ℤ}
  (hi : c.LaurentIndex degree N) (heven : (N : ZMod 2) = 0)
  (hb : c.BoundaryIdentity) (h₀ : ∀ z, c.singleCoeff ![] z = 0)

local notation "parity" => (fun i ↦ (degree i : ZMod 2))
local notation "evalOne" => LaurentPolynomial.eval₂ (RingHom.id K) 1

/-- The Laurent pearl complex folded modulo two. -/
abbrev singleLaurentComplex : CochainComplex (ModuleCat.{0} K[T;T⁻¹]) (ZMod 2) :=
  (c.singleCategory parity (hi.respectsParity heven) hb h₀).homComplex () ()

/-- Specialization at `T = 1` changes the counts by the Laurent evaluation homomorphism. -/
abbrev singlePeriodicComplex : FloerTensor.PeriodicComplex K :=
  AInfinityCategory.homComplex ((c.map evalOne).singleCategory parity
    (c.respectsParity_map evalOne (hi.respectsParity heven))
    (c.boundaryIdentity_map evalOne hb) (fun z ↦ by simp only [singleCoeff_map, h₀, map_zero]))
    () ()

/-- The Laurent cohomology is free on the generators in the indicated parity. -/
def singleLaurentHomologyEquiv (h₁ : ∀ i z, c.singleCoeff ![i] z = 0) (p : ZMod 2) :
    (c.singleLaurentComplex hi heven hb h₀).homology p ≃ₗ[K[T;T⁻¹]]
      ({i : I // parity i = p} →₀ K[T;T⁻¹]) :=
  singleHomologyEquiv _ (c.singleDifferential_eq_zero parity h₁) p

/-- Evaluation at one preserves the vanishing differential, so the periodic cohomology
is the free vector space on the generators in its parity. -/
def singlePeriodicHomologyEquiv (h₁ : ∀ i z, c.singleCoeff ![i] z = 0) (p : ZMod 2) :
    (c.singlePeriodicComplex hi heven hb h₀).homology p ≃ₗ[K]
      ({i : I // parity i = p} →₀ K) :=
  singleHomologyEquiv _ ((c.map evalOne).singleDifferential_eq_zero parity
    (fun i z ↦ by simp only [singleCoeff_map, h₁, map_zero])) p

/-- Any generator of parity `p` witnesses nonzero specialized cohomology in parity `p`. -/
theorem singlePeriodicHomology_nontrivial (h₁ : ∀ i z, c.singleCoeff ![i] z = 0)
    (i : I) :
    Nontrivial ((c.singlePeriodicComplex hi heven hb h₀).homology (parity i)) := by
  let e := c.singlePeriodicHomologyEquiv hi heven hb h₀ h₁ (parity i)
  have h : Finsupp.single (⟨i, rfl⟩ : {j // parity j = parity i}) (1 : K) ≠ 0 := by simp
  exact nontrivial_of_ne _ _ (fun hz ↦ h (e.symm.injective hz))

end JainFirst.FloerCountData

namespace JainFirst

open FloerCountData

/-- Ordinary singular cohomology, with the nonnegative degrees in parity `p` collected
in a direct sum. -/
abbrev SingularCohomologyInParity (K : Type) [Field K] (X : TopCat.{0}) (p : ZMod 2) :=
  ⨁ n : {n : ℕ // (n : ZMod 2) = p}, SingularCohomologyOver K X n.val

private def parityBasisEquiv {K I : Type} [Field K] {X : TopCat.{0}} (d : I → ℕ)
    (hd : Function.Injective d) (p : ZMod 2)
    (u : ∀ i, K ≃ₗ[K] SingularCohomologyOver K X (d i))
    (hzero : ∀ n ∉ Set.range d, Subsingleton (SingularCohomologyOver K X n)) :
    ({i : I // (d i : ZMod 2) = p} →₀ K) ≃ₗ[K] SingularCohomologyInParity K X p := by
  classical
  let J := {i : I // (d i : ZMod 2) = p}
  let D := {n : ℕ // (n : ZMod 2) = p}
  let H (n : D) : Type := SingularCohomologyOver K X n.val
  let ix (i : J) : D := ⟨d i.val, i.property⟩
  have hi : Function.Injective ix := fun _ _ h ↦ Subtype.ext (hd (congrArg Subtype.val h))
  let f := Finsupp.linearCombination K (fun i : J ↦ DirectSum.lof K D H (ix i) (u i.val 1))
  have hf (i : J) (r : K) : f (Finsupp.single i r) = DirectSum.lof K D H (ix i) (u i.val r) := by
    rw [Finsupp.linearCombination_single, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
  have hproj (i : J) :
      (DirectSum.component K D H (ix i)).comp f =
        (u i.val).toLinearMap.comp (Finsupp.lapply i) := by
    apply Finsupp.basisSingleOne.ext
    intro j
    change (DirectSum.component K D H (ix i)) (f (Finsupp.single j 1)) =
      u i.val ((Finsupp.single j (1 : K)) i)
    rw [hf]
    by_cases h : j = i
    · subst j
      simp
    · simp [DirectSum.component.of, h, hi.ne h]
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    ext i
    apply (u i.val).injective
    have h' := congrArg (DirectSum.component K D H (ix i)) h
    change ((DirectSum.component K D H (ix i)).comp f) x =
      ((DirectSum.component K D H (ix i)).comp f) y at h'
    rw [hproj] at h'
    exact h'
  · intro x
    refine DirectSum.induction_on (motive := fun x ↦ ∃ y, f y = x) x ?_ ?_ ?_
    · exact ⟨0, map_zero f⟩
    · rintro ⟨n, hp⟩ y
      by_cases hn : n ∈ Set.range d
      · obtain ⟨i, rfl⟩ := hn
        let j : J := ⟨i, hp⟩
        refine ⟨Finsupp.single j ((u i).symm y), (hf j _).trans ?_⟩
        rw [DirectSum.lof_eq_of]
        change DirectSum.of H ⟨d i, hp⟩ ((u i) ((u i).symm y)) = _
        rw [LinearEquiv.apply_symm_apply]
      · let : Subsingleton (H ⟨n, hp⟩) := hzero n hn
        have hy : y = 0 := Subsingleton.elim _ _
        subst y
        exact ⟨0, by simp⟩
    · rintro x y ⟨a, rfl⟩ ⟨b, rfl⟩
      exact ⟨a + b, map_add f a b⟩

section Trine

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]

local notation "Lₜ" => TopCat.of TrineLevel
local notation "RP₃" => TopCat.of (RealProjectiveSpace 3)

private def trineParityBasisEquiv
    (u : ∀ i : Fin 4, K ≃ₗ[K] SingularCohomologyOver K Lₜ i.val) (p : ZMod 2) :
    ({i : Fin 4 // (trinePearlDegree i : ZMod 2) = p} →₀ K) ≃ₗ[K]
      SingularCohomologyInParity K RP₃ p := by
  have hparity (i : Fin 4) : (trinePearlDegree i : ZMod 2) = (i.val : ZMod 2) :=
    Int.cast_natCast i.val
  let e : {i : Fin 4 // (trinePearlDegree i : ZMod 2) = p} ≃
      {i : Fin 4 // (i.val : ZMod 2) = p} := Equiv.subtypeEquivRight (fun i ↦ by rw [hparity i])
  refine (Finsupp.domLCongr e).trans
    (parityBasisEquiv (fun i : Fin 4 ↦ i.val) Fin.val_injective p (fun i ↦ ?_) ?_)
  · exact (u i).trans
      (trineHomeomorphRealProjectiveThree.toHomotopyEquiv.singularCohomologyIso
        (ModuleCat.of K K) K (ModuleCat.of K K) i.val).toLinearEquiv.symm
  · intro n hn
    refine subsingleton_singularCohomology_of_realProjectiveThree (Homeomorph.refl _)
      (CharTwo.two_eq_zero (R := K)) ?_
    by_contra! h
    exact hn ⟨⟨n, by omega⟩, rfl⟩

variable {q : Fin 3 → Kˣ}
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
  (hCup : TrineClassicalProduct (trinePearlLaurentCounts β counts) u)

local notation "trineC" => trinePearlLaurentCounts β counts
local notation "trineI" => hindex.laurentIndex β.evaluate.toAddMonoidHom trineMaslovExponent
  (by decide : (0 : ℤ) < 2) trineRelativeMaslov_eq_exponent
local notation "trineB" => counts.boundaryIdentity_map
  (weightedLaurentSpecialization β.evaluate.toAddMonoidHom trineMaslovExponent) hboundary
local notation "trineZ" => trinePearlLaurent_curvature_eq_zero β hq counts n hn hcurv
local notation "trineLC" => singleLaurentComplex trineC trineI (by decide) trineB trineZ

/-- The periodic trine count complex with the curvature proof supplied by equal evaluation
degrees and the compatibility of sphere weights. -/
abbrev trinePearlComplex : FloerTensor.PeriodicComplex K :=
  (trineC).singlePeriodicComplex (trineI) (by decide) (trineB) (trineZ)

include a ha ev hev hfirst hMorse u hCup in
/-- The weighted trine has free Laurent cohomology on its perfect Morse generators,
and its specialization has the parity-graded ordinary cohomology of real projective
three-space, of total dimension four. Its even cohomology is nonzero. -/
theorem trinePearl_selfFloer :
    (∀ p, Nonempty ((trineLC).homology p ≃ₗ[K[T;T⁻¹]]
      ({i : Fin 4 // (trinePearlDegree i : ZMod 2) = p} →₀ K[T;T⁻¹]))) ∧
    (∀ p, Nonempty ((trinePearlComplex β hq counts hindex hboundary n hn hcurv).homology
      p ≃ₗ[K] SingularCohomologyInParity K RP₃ p)) ∧
    Module.finrank K
        ((trinePearlComplex β hq counts hindex hboundary n hn hcurv).homology 0 ×
          (trinePearlComplex β hq counts hindex hboundary n hn hcurv).homology 1) = 4 ∧
    Nontrivial ((trinePearlComplex β hq counts hindex hboundary n hn hcurv).homology 0) := by
  have hd := (trinePearlLaurent_counts_eq_zero β hq counts hindex hboundary n hn hcurv
    a ha ev hev hfirst hMorse u hCup).2
  let e := (trineC).singlePeriodicHomologyEquiv (trineI) (by decide) (trineB) (trineZ) hd
  refine ⟨fun p ↦ ⟨(trineC).singleLaurentHomologyEquiv (trineI) (by decide) (trineB) (trineZ)
    hd p⟩, fun p ↦ ⟨(e p).trans (trineParityBasisEquiv u p)⟩, ?_, ?_⟩
  · rw [((e 0).prodCongr (e 1)).finrank_eq, Module.finrank_prod,
      Module.finrank_finsupp_self, Module.finrank_finsupp_self]
    decide
  · exact (trineC).singlePeriodicHomology_nontrivial (trineI) (by decide) (trineB) (trineZ) hd 0

end Trine

section Antidiagonal

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K]

local notation "S₂" => TopCat.sphere 2

private def antidiagonalParityBasisEquiv (p : ZMod 2) :
    ({i : Fin 2 // (antidiagonalPearlDegree i : ZMod 2) = p} →₀ K) ≃ₗ[K]
      SingularCohomologyInParity K S₂ p := by
  have hparity (i : Fin 2) :
      (antidiagonalPearlDegree i : ZMod 2) = ((2 * i.val : ℕ) : ZMod 2) := by
    simp [antidiagonalPearlDegree]
  let e : {i : Fin 2 // (antidiagonalPearlDegree i : ZMod 2) = p} ≃
      {i : Fin 2 // ((2 * i.val : ℕ) : ZMod 2) = p} :=
    Equiv.subtypeEquivRight (fun i ↦ by rw [hparity i])
  refine (Finsupp.domLCongr e).trans (parityBasisEquiv (fun i : Fin 2 ↦ 2 * i.val)
    (fun i j h ↦ Fin.ext (by
      change 2 * i.val = 2 * j.val at h
      omega)) p (fun i ↦ ?_) ?_)
  · refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact (singularCohomologyZeroEvalEquiv (X := S₂) (k := K) (Classical.choice (inferInstance :
        Nonempty S₂))).symm
    · have hj : j = 0 := Subsingleton.elim _ _
      subst j
      exact (singularCohomologyTopCatSphereEquiv K (ModuleCat.of K K) 1).symm
  · rintro (_ | n) hn
    · exact (hn ⟨0, rfl⟩).elim
    · exact ModuleCat.isZero_iff_subsingleton.mp
        (isZero_singularCohomology_topCatSphere_of_ne K (ModuleCat.of K K) 2 n
          (fun h ↦ hn ⟨1, h.symm⟩))

variable {q : Kˣ}
  (β : BackgroundBrane antidiagonalPair (ModuleCat.of ℤ (Additive Kˣ))
    (antidiagonalSphereBackground q)) (counts : AntidiagonalPearlCounts)
  (hindex : counts.ClassIndex antidiagonalPearlDegree
    antidiagonalRelativeMaslov.hom.toAddMonoidHom) (hboundary : counts.BoundaryIdentity)

local notation "antiC" => antidiagonalPearlLaurentCounts β counts
local notation "antiI" => hindex.laurentIndex β.evaluate.toAddMonoidHom antidiagonalMaslovExponent
  (by decide : (0 : ℤ) < 4) antidiagonalRelativeMaslov_eq_exponent
local notation "antiB" => counts.boundaryIdentity_map
  (weightedLaurentSpecialization β.evaluate.toAddMonoidHom antidiagonalMaslovExponent) hboundary
local notation "antiZ" => And.left (antidiagonalPearlLaurent_counts_eq_zero β counts hindex)
local notation "antiLC" => singleLaurentComplex antiC antiI (by decide) antiB antiZ

/-- The periodic antidiagonal count complex with curvature excluded by the Maslov index. -/
abbrev antidiagonalPearlComplex : FloerTensor.PeriodicComplex K :=
  (antiC).singlePeriodicComplex (antiI) (by decide) (antiB) (antiZ)

/-- The antidiagonal has free Laurent cohomology on both even generators. Its periodic
cohomology is the parity-graded singular cohomology of the two-sphere, of total dimension
two, and its even cohomology is nonzero. -/
theorem antidiagonalPearl_selfFloer :
    (∀ p, Nonempty ((antiLC).homology p ≃ₗ[K[T;T⁻¹]]
      ({i : Fin 2 // (antidiagonalPearlDegree i : ZMod 2) = p} →₀ K[T;T⁻¹]))) ∧
    (∀ p, Nonempty ((antidiagonalPearlComplex β counts hindex hboundary).homology p ≃ₗ[K]
      SingularCohomologyInParity K S₂ p)) ∧
    Module.finrank K ((antidiagonalPearlComplex β counts hindex hboundary).homology 0 ×
      (antidiagonalPearlComplex β counts hindex hboundary).homology 1) = 2 ∧
    Nontrivial ((antidiagonalPearlComplex β counts hindex hboundary).homology 0) := by
  have hd := (antidiagonalPearlLaurent_counts_eq_zero β counts hindex).2
  let e := (antiC).singlePeriodicHomologyEquiv (antiI) (by decide) (antiB) (antiZ) hd
  refine ⟨fun p ↦ ⟨(antiC).singleLaurentHomologyEquiv (antiI) (by decide) (antiB) (antiZ)
    hd p⟩, fun p ↦ ⟨(e p).trans (antidiagonalParityBasisEquiv p)⟩, ?_, ?_⟩
  · rw [((e 0).prodCongr (e 1)).finrank_eq, Module.finrank_prod,
      Module.finrank_finsupp_self, Module.finrank_finsupp_self]
    decide
  · exact (antiC).singlePeriodicHomology_nontrivial (antiI) (by decide) (antiB) (antiZ) hd 0

end Antidiagonal

end JainFirst
