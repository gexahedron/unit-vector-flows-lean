module

public import JainFirst.CliffordInteriorDivisor
public import JainFirst.DiscSobolevHemisphereChart
import all JainFirst.CliffordInteriorDivisor
import all JainFirst.DiscSobolev
import all JainFirst.DiscLinearization
import all JainFirst.DiscLinearizationHemisphere

/-!
# The linear incidence problem at a pole insertion

The integrated hemisphere theorem supplies the actual surjective Sobolev disc operator.
The pole preimage is simple. Allowing its interior mark to move therefore makes the
augmented disc-and-incidence linear operator surjective: after solving the disc equation,
the mark motion solves the remaining complex normal equation.

We use the actual continuous evaluation of Sobolev sections for the section term. This is
a statement about the linear incidence operator. It does not assert differentiability in
the moving mark of evaluation on the entire `W¹ᵖ` map space, or construct a closed-open
operation from the resulting constrained quotient.
-/

public noncomputable section

open Metric Set TauCeti JainFirst.DiscSobolev JainFirst.EquatorTorusDisc
open scoped NNReal ENNReal

namespace JainFirst.CliffordClosedOpen

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1000000

section Linear

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The disc equation together with the normal incidence equation for a moving mark. -/
def insertionLinearization (D : X →L[ℝ] Y) (E : X →L[ℝ] ℂ) (c : ℂ) :
    X × ℂ →L[ℝ] Y × ℂ :=
  (D.comp (ContinuousLinearMap.fst ℝ X ℂ)).prod
    (E.comp (ContinuousLinearMap.fst ℝ X ℂ) +
      (ContinuousLinearMap.mul ℝ ℂ c).comp (ContinuousLinearMap.snd ℝ X ℂ))

/-- A regular disc operator and a nonzero mark derivative solve both linear equations. -/
theorem insertionLinearization_surjective (D : X →L[ℝ] Y) (E : X →L[ℝ] ℂ)
    (c : ℂ) (hD : Function.Surjective D) (hc : c ≠ 0) :
    Function.Surjective (insertionLinearization D E c) := by
  rintro ⟨y, w⟩
  obtain ⟨x, hx⟩ := hD y
  refine ⟨(x, c⁻¹ * (w - E x)), ?_⟩
  apply Prod.ext
  · exact hx
  · change E x + c * (c⁻¹ * (w - E x)) = w
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    exact add_sub_cancel _ _

end Linear

private local instance {n : ℕ} : Module ℝ (Fin n → ℂ) :=
  Module.restrictScalars ℝ ℂ (Fin n → ℂ)

private local instance {n : ℕ} : NormedSpace ℝ (Fin n → ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Fin n → ℂ)

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Evaluate a Sobolev boundary section at an interior mark in one complex normal
coordinate of the product pole divisor. -/
def insertionSectionEvaluation (hp : 2 < p) {n : ℕ}
    (c : Fin n → Circle → Circle) (z : Complex.UnitDisc) (i : Fin n) :
    boundaryModel hp (hemisphereTangentPlanes c) →L[ℝ] ℂ :=
  (ContinuousLinearMap.proj i).comp
    ((ContinuousMap.evalCLM (R := ℝ)
      ⟨(z : ℂ), ball_subset_closedBall (mem_ball_zero_iff.mpr z.norm_lt_one)⟩).comp
      ((representativeL hp).comp (boundaryModel hp (hemisphereTangentPlanes c)).subtypeL))

/-- Pole insertion into any actual hemisphere admits chart coordinates in which both
the actual disc operator and its augmented incidence operator are surjective. The
Fredholm index is the integrated index of the disc operator, before quotienting by
automorphisms or adding the boundary mark. -/
theorem hemisphere_poleInsertion_linear_regular (hp : 2 < p) {n : ℕ}
    (u : EquatorTorusDisc n) (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v)
    (z : Complex.UnitDisc) (hz : u v.1 z = hemispherePole v.2) :
    ∃ (b : Fin n → Bool) (c : Fin n → Circle → Circle),
      (∀ j, ∀ w ∈ closedBall (0 : ℂ) 1, u j w ∈ (hemisphereChart (b j)).source) ∧
      (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
      b v.1 = v.2 ∧
      let D := boundaryDbarL hp id (hemisphereTangentPlanes c)
      Function.Surjective D ∧ D.IsFredholm ∧ D.index = (n : ℤ) + 2 ∧
      Function.Surjective (insertionLinearization D (insertionSectionEvaluation hp c z v.1)
        (deriv (hemisphereChart v.2 ∘ u v.1) z)) := by
  obtain ⟨b, c, _, hsrc, hc, _, _, _, _, hD, hFred, hindex, _, _⟩ :=
    hemisphereDisc_moduli hp u v hu
  have hb : b v.1 = v.2 := by
    have hs := hsrc v.1 z (ball_subset_closedBall (mem_ball_zero_iff.mpr z.norm_lt_one))
    rw [hz, hemisphereChart_source] at hs
    have hne : hemispherePole v.2 ≠ hemispherePole (!(b v.1)) := hs
    cases h₁ : b v.1 <;> cases h₂ : v.2 <;>
      simp_all [hemispherePole]
  exact ⟨b, c, hsrc, hc, hb, hD, hFred, hindex,
    insertionLinearization_surjective _ _ _ hD (poleInsertion_deriv_ne_zero u v hu z hz)⟩

/-- The constrained evaluation has the same degree one as the integrated hemisphere
evaluation, with the orientation pulled back through forgetting the unique pole mark. -/
theorem interiorDivisorEvaluation_degree {n : ℕ} {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [ChartedSpace E (Fin n → Circle)]
    (o : HomologicalOrientation (Fin n → Circle) E n) (hdim : Module.finrank ℝ E = n)
    (v : Fin n × Bool) :
    let e := hemisphereEvaluationHomeomorph v
    letI : T2Space (MarkedHemisphereModuli v) := e.isEmbedding.t2Space
    letI : ChartedSpace E (MarkedHemisphereModuli v) := e.symm.chartedSpace
    let f := interiorDivisorForgetHomeomorph v
    letI : T2Space (InteriorDivisorModuli v v) := f.isEmbedding.t2Space
    letI : ChartedSpace E (InteriorDivisorModuli v v) := f.symm.chartedSpace
    ((o.comap e.isOpenEmbedding).comap f.isOpenEmbedding).degree o hdim
      ((e : C(MarkedHemisphereModuli v, Fin n → Circle)).comp
        (f : C(InteriorDivisorModuli v v, MarkedHemisphereModuli v))) = 1 := by
  dsimp only
  let e := hemisphereEvaluationHomeomorph v
  let : T2Space (MarkedHemisphereModuli v) := e.isEmbedding.t2Space
  let : ChartedSpace E (MarkedHemisphereModuli v) := e.symm.chartedSpace
  let f := interiorDivisorForgetHomeomorph v
  let : T2Space (InteriorDivisorModuli v v) := f.isEmbedding.t2Space
  let : ChartedSpace E (InteriorDivisorModuli v v) := f.symm.chartedSpace
  let g : C(MarkedHemisphereModuli v, Fin n → Circle) := e
  let j : C(InteriorDivisorModuli v v, MarkedHemisphereModuli v) := f
  have hdeg : ((o.comap e.isOpenEmbedding).comap f.isOpenEmbedding).degree o hdim
      (g.comp j) = (o.comap e.isOpenEmbedding).degree o hdim g := by
    rw [HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ ⟨1⟩,
      HomologicalOrientation.degree_eq_localDegree_some _ _ _ _ ⟨1⟩]
    apply (o.comap e.isOpenEmbedding).localDegree_comap_comp o hdim hdim
      (j := j) f.isOpenEmbedding g
    rw [show range j = univ from f.surjective.range_eq]
    exact subset_univ _
  exact hdeg.trans (hemisphereEvaluation_degree o hdim v)

end JainFirst.CliffordClosedOpen
