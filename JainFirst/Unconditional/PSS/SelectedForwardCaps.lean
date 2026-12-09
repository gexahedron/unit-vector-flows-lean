module

public import JainFirst.PaperFaithful.Pearl.CountedMaps
public import JainFirst.TrineFloerWeights
public import JainFirst.Unconditional.PSS.VertexProductClass

/-! # Three forward cap identities for the weighted trine (§4.2) -/

@[expose] public noncomputable section
open CategoryTheory TauCeti
open JainFirst.Floer JainFirst.PaperFaithful
open scoped Classical

namespace JainFirst.Unconditional.PSS

variable {k : Type} [Field k] [CharP k 2] [IsAlgClosed k]
variable {q : Fin 3 → kˣ} (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive kˣ)) (trineSphereBackground q))

/-- The selected positive-energy unary fibres have one point of each disc type
in the first slot and two points of each type in the middle slot. Class
preservation is part of the geometric comparison with the incidence model. -/
structure SelectedUnaryFibres where
  first : Type
  middle : Type
  firstClass : first → IntegralTrineRelativeSecondHomology
  middleClass : middle → IntegralTrineRelativeSecondHomology
  firstEquiv : Fin 3 ≃ first
  middleEquiv : Fin 3 × Bool ≃ middle
  first_eq : ∀ i, firstClass (firstEquiv i) = trineDiagonalBasis i
  middle_eq : ∀ i, middleClass (middleEquiv i) = trineDiagonalBasis i.1

def discCountWeight (B : IntegralTrineRelativeSecondHomology) : k :=
  ↑(Additive.toMul (β.evaluate B) : kˣ)

def SelectedUnaryFibres.firstCount (u : SelectedUnaryFibres) : k :=
  letI := Fintype.ofEquiv _ u.firstEquiv
  ∑ r : u.first, discCountWeight β (u.firstClass r)

def SelectedUnaryFibres.middleCount (u : SelectedUnaryFibres) : k :=
  letI := Fintype.ofEquiv _ u.middleEquiv
  ∑ r : u.middle, discCountWeight β (u.middleClass r)

theorem SelectedUnaryFibres.firstCount_zero (u : SelectedUnaryFibres)
    (hq : ∑ i, ((q i : k)⁻¹) = 0) : u.firstCount β = 0 := by
  let := Fintype.ofEquiv _ u.firstEquiv
  unfold firstCount
  rw [← Equiv.sum_comp u.firstEquiv]
  simpa only [u.first_eq, discCountWeight, trineDiscWeight] using trineDiscWeight_sum_eq_zero hq β

theorem SelectedUnaryFibres.middleCount_zero (u : SelectedUnaryFibres) : u.middleCount β = 0 := by
  let := Fintype.ofEquiv _ u.middleEquiv
  unfold middleCount
  rw [← Equiv.sum_comp u.middleEquiv, Fintype.sum_prod_type]
  simp [u.middle_eq, CharTwo.two_eq_zero (R := k)]

abbrev trineChord {R : Type} [Semiring R] (i : Fin 4) : Fin 4 →₀ R := Finsupp.single i 1

/-- Count only the forward caps from degrees zero, one and two. The equations
refer to the same weighted cap fibres and the differential of the factor.
The unit diagonal comes from the exact local Morse–Floer comparison. -/
def SelectedForwardCaps (D : Module.End k (Fin 4 →₀ k)) : Prop :=
  ∃ (caps : Pearl.MapFamily (Fin 3) (Fin 4) IntegralTrineRelativeSecondHomology)
    (hf : caps.FiniteFibres) (u : SelectedUnaryFibres) (a : Fin 3 → kˣ) (b : k),
    let F := caps.map hf (FloerCountData.weightSpecialization β.evaluate.toAddMonoidHom)
    let v (j : Fin 3) := F (Finsupp.single j 1)
    v 0 = (a 0 : k) • trineChord 0 ∧ v 1 = (a 1 : k) • trineChord 1 ∧
    v 2 = (a 2 : k) • trineChord 2 + b • trineChord 0 ∧
    D (v 0) = 0 ∧ D (v 1) = u.firstCount β • v 0 ∧ D (v 2) = u.middleCount β • v 1

theorem SelectedForwardCaps.threeCycles {D : Module.End k (Fin 4 →₀ k)}
    (h : SelectedForwardCaps β D) (hq : ∑ i, ((q i : k)⁻¹) = 0) :
    D (trineChord 0) = 0 ∧ D (trineChord 1) = 0 ∧ D (trineChord 2) = 0 := by
  obtain ⟨caps, hf, u, a, b, t0, t1, t2, d0, d1, d2⟩ := h
  rw [u.firstCount_zero β hq, zero_smul] at d1
  rw [u.middleCount_zero β, zero_smul] at d2
  rw [t0, map_smul] at d0
  rw [t1, map_smul] at d1
  have h0 := (smul_eq_zero.mp d0).resolve_left (a 0).ne_zero
  have h1 := (smul_eq_zero.mp d1).resolve_left (a 1).ne_zero
  rw [t2, map_add, map_smul, map_smul, h0, smul_zero, add_zero] at d2
  exact ⟨h0, h1, (smul_eq_zero.mp d2).resolve_left (a 2).ne_zero⟩

omit [CharP k 2] [IsAlgClosed k] in
/-- The unknown last column admits a detector on the even plane. Only its
coordinates at chords zero and two enter the proof. -/
theorem evenDetector_of_threeCycles (D : Module.End k (Fin 4 →₀ k))
    (h : D (trineChord 0) = 0 ∧ D (trineChord 1) = 0 ∧ D (trineChord 2) = 0) :
    ∃ c l : Fin 4 → k,
      (∀ y, ∑ x, c x * D (trineChord x) y = 0) ∧
      (∀ x, ∑ y, D (trineChord x) y * l y = 0) ∧
      (∑ x, c x * l x = 1) ∧ (∀ x, c x ≠ 0 → x = 0 ∨ x = 2) ∧
      (∀ x, l x ≠ 0 → x = 0 ∨ x = 2) := by
  obtain ⟨h0, h1, h2⟩ := h
  by_cases hz : D (trineChord 3) 2 = 0
  · refine ⟨![0, 0, 1, 0], ![0, 0, 1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · intro y; simp [Fin.sum_univ_four, h2]
    · intro x; fin_cases x <;> simp [Fin.sum_univ_four, h0, h1, h2, hz]
    · simp [Fin.sum_univ_four]
    · intro x; fin_cases x <;> simp
    · intro x; fin_cases x <;> simp
  · let r := D (trineChord 3) 0 / D (trineChord 3) 2
    refine ⟨![1, 0, 0, 0], ![1, 0, -r, 0], ?_, ?_, ?_, ?_, ?_⟩
    · intro y; simp [Fin.sum_univ_four, h0]
    · intro x; fin_cases x <;> simp [Fin.sum_univ_four, h0, h1, h2, r]
      field_simp [hz]
      ring
    · simp [Fin.sum_univ_four]
    · intro x; fin_cases x <;> simp
    · intro x; fin_cases x <;> simp

end JainFirst.Unconditional.PSS
