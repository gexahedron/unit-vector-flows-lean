module

public import JainFirst.Native.BlockG2MarkedDisc
public import JainFirst.Native.BlockG3DiscInverse
public import JainFirst.TriangleDiscRegularity
import all JainFirst.Native.BlockG2Evaluation
import all JainFirst.Native.BlockG2MarkedDisc
import all JainFirst.DiscSplit
import all JainFirst.TriangleDiscRegularityShear

/-! The two actual Möbius source directions fix the boundary mark and
make the interior diagonal normalization independent of that evaluation. -/

public noncomputable section

open Complex Function Metric Module Set TauCeti
open JainFirst.DiscSobolev JainFirst.Native.BlockG2
open scoped ComplexConjugate ENNReal NNReal

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2800000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))] (hq : 2 < q)

abbrev TrineSplitDomain := boundarySubmodule hq id (splitRotatingPlanes triangleTwists)

abbrev TrineSplitPlane := splitRotatingPlanes triangleTwists (1 : Circle)

private def splitPlaneRealCoordinates : TrineSplitPlane ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun u j := (u.val j).re
  invFun r := ⟨fun j ↦ (r j : ℂ), Submodule.mem_pi.2 fun j _ ↦ by
    rw [mem_rotatingLine, Circle.coe_one, one_zpow, one_mul, conj_ofReal]⟩
  left_inv u := by
    apply Subtype.ext
    funext j
    have h := mem_rotatingLine.1 (Submodule.mem_pi.1 u.property j (mem_univ j))
    rw [Circle.coe_one, one_zpow, one_mul] at h
    have he := congrArg Complex.im h
    simp only [Complex.conj_im] at he
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im]; linarith only [he])
  right_inv r := funext fun j ↦ Complex.ofReal_re (r j)
  map_add' _ _ := funext fun _ ↦ Complex.add_re _ _
  map_smul' r u := funext fun j ↦ by
    change (r • u.val j).re = r * (u.val j).re
    rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private def orbitCoordinate (j : Fin 2) : RotatingW1p hq (triangleTwists (2 : Fin 3)) := by
  change RotatingW1p hq 2
  exact markedOrbit hq j

private def splitOrbit (j : Fin 2) : TrineSplitDomain hq :=
  (domainCoordinatesEquiv hq triangleTwists).symm (Pi.single (2 : Fin 3) (orbitCoordinate hq j))

private theorem splitOrbit_coordinates (j : Fin 2) :
    domainCoordinatesEquiv hq triangleTwists (splitOrbit hq j) = Pi.single (2 : Fin 3) (orbitCoordinate hq j) :=
  (domainCoordinatesEquiv hq triangleTwists).apply_symm_apply _

private theorem splitOrbit_Dbar (j : Fin 2) : splitBoundaryDbarL hq triangleTwists (splitOrbit hq j) = 0 := by
  apply (lpCoordinatesEquiv (p := q) (ι := Fin 3)).injective
  have h := DFunLike.congr_fun (splitCoordinates_commute hq triangleTwists) (splitOrbit hq j)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe] at h
  rw [map_zero, h, splitOrbit_coordinates]
  funext k
  change rotatingDbarL hq (triangleTwists k)
    ((Pi.single (2 : Fin 3) (orbitCoordinate hq j) : ∀ l, RotatingW1p hq (triangleTwists l)) k) = 0
  by_cases hk : k = 2
  · subst k
    rw [Pi.single_eq_same]
    exact rotatingDbarL_markedOrbit hq j
  · rw [Pi.single_eq_of_ne hk, map_zero]

private theorem split_representative (u : TrineSplitDomain hq) (z : closedBall (0 : ℂ) 1) (k : Fin 3) :
    representativeL hq (domainCoordinatesEquiv hq triangleTwists u k).val z = representativeL hq u.val z k := by
  change representativeL hq (postcomposeW1pL ((coord k).restrictScalars ℝ) u.val) z = _
  rw [representative_postcomposeW1pL]
  rfl

private theorem splitOrbit_boundary (j : Fin 2) :
    boundaryEvaluation hq (splitRotatingPlanes triangleTwists) 1 (splitOrbit hq j) = 0 := by
  apply Subtype.ext
  funext k
  rw [boundaryEvaluation_apply, ← split_representative, splitOrbit_coordinates]
  by_cases hk : k = 2
  · subst k
    rw [Pi.single_eq_same]
    exact congrArg Subtype.val (boundaryEvaluation_markedOrbit hq j)
  · rw [Pi.single_eq_of_ne hk]
    simp

private def splitContactValue : TrineSplitDomain hq →L[ℝ] ℂ :=
  ((coord (2 : Fin 3)).restrictScalars ℝ).comp
    (((ContinuousMap.evalCLM ℝ ⟨0, by simp⟩).comp (representativeL hq)).comp
      (boundarySubmodule hq id (splitRotatingPlanes triangleTwists)).subtypeL)

private def splitContactCoordinates : TrineSplitDomain hq →L[ℝ] ℝ × ℝ :=
  ((-Complex.imCLM).comp (splitContactValue hq)).prod (Complex.reCLM.comp (splitContactValue hq))

private theorem splitContact_on_orbit (j : Fin 2) :
    splitContactCoordinates hq (splitOrbit hq j) = markedModelSlice hq (markedOrbit hq j) := by
  have h : splitContactValue hq (splitOrbit hq j) = markedCentreEvaluation hq (markedOrbit hq j) := by
    change representativeL hq (splitOrbit hq j).val ⟨0, by simp⟩ (2 : Fin 3) = _
    rw [← split_representative, splitOrbit_coordinates, Pi.single_eq_same]
    rfl
  unfold splitContactCoordinates markedModelSlice
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply, h]

private theorem trineSplit_singleEvaluation :
    NativeInterface.SingleEvaluationAcceptance (splitBoundaryDbarL hq triangleTwists)
      (boundaryEvaluation hq (splitRotatingPlanes triangleTwists) 1) := by
  have h : (fun i : Fin 3 ↦ ((![0, 0, 2] : Fin 3 → ℕ) i : ℤ)) = triangleTwists := by
    funext i
    fin_cases i <;> rfl
  rw [← h]
  exact split_singleEvaluation_acceptance hq (![0, 0, 2] : Fin 3 → ℕ) 1

private theorem trineSplit_markedIndex :
    (splitBoundaryDbarL hq triangleTwists).index = finrank ℝ (TrineSplitPlane × (ℝ × ℝ)) := by
  have hF := splitPlaneRealCoordinates.finrank_eq
  rw [Module.finrank_fin_fun] at hF
  rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_self, hF]
  exact (splitBoundaryDbarL_isFredholm_index hq triangleTwists).2.trans (by rw [sum_triangleTwists]; norm_num)

/-- In the actual shear frame the first entry reads the boundary mark
and the second reads the normal diagonal coordinate at the centre. -/
def trineSplitMarkedReadout : TrineSplitDomain hq →L[ℝ] TrineSplitPlane × (ℝ × ℝ) :=
  (boundaryEvaluation hq (splitRotatingPlanes triangleTwists) 1).prod (splitContactCoordinates hq)

private theorem correct_contactPair (s c : ℝ × ℝ) :
    s + (c - s).1 • ((1, 0) : ℝ × ℝ) + (c - s).2 • ((0, 1) : ℝ × ℝ) = c := by
  apply Prod.ext <;> simp

private theorem trineSplitMarked_kernel_evaluation (v : TrineSplitPlane × (ℝ × ℝ)) :
    ∃ x, splitBoundaryDbarL hq triangleTwists x = 0 ∧ trineSplitMarkedReadout hq x = v := by
  let D := splitBoundaryDbarL hq triangleTwists
  let ev := boundaryEvaluation hq (splitRotatingPlanes triangleTwists) 1
  let S := splitContactCoordinates hq
  obtain ⟨x, hx, he⟩ := (trineSplit_singleEvaluation hq).2.2 v.1
  let a := v.2 - S x
  let o₀ := splitOrbit hq 0
  let o₁ := splitOrbit hq 1
  have hD₀ : D o₀ = 0 := splitOrbit_Dbar hq 0
  have hD₁ : D o₁ = 0 := splitOrbit_Dbar hq 1
  have he₀ : ev o₀ = 0 := splitOrbit_boundary hq 0
  have he₁ : ev o₁ = 0 := splitOrbit_boundary hq 1
  have hS₀ : S o₀ = (1, 0) := (splitContact_on_orbit hq 0).trans (markedModelSlice_orbit_zero hq)
  have hS₁ : S o₁ = (0, 1) := (splitContact_on_orbit hq 1).trans (markedModelSlice_orbit_one hq)
  refine ⟨x + a.1 • o₀ + a.2 • o₁, ?_, ?_⟩
  · change D (x + a.1 • o₀ + a.2 • o₁) = 0
    simp only [map_add, map_smul, hD₀, hD₁, smul_zero, add_zero]
    exact hx
  · apply Prod.ext
    · change ev (x + a.1 • o₀ + a.2 • o₁) = v.1
      simp only [map_add, map_smul, he₀, he₁, smul_zero, add_zero]
      exact he
    · change S (x + a.1 • o₀ + a.2 • o₁) = v.2
      simp only [map_add, map_smul, hS₀, hS₁]
      exact correct_contactPair (S x) v.2

/-- The Cauchy–Riemann equation with the literal boundary evaluation and
interior contact normalization has a bounded two-sided inverse. -/
theorem trineSplitMarked_inverse :
    ∃ Q : (DiscLp (Fin 3 → ℂ) q × (TrineSplitPlane × (ℝ × ℝ))) →L[ℝ] TrineSplitDomain hq,
      ((splitBoundaryDbarL hq triangleTwists).prod (trineSplitMarkedReadout hq)).comp Q =
        ContinuousLinearMap.id ℝ _ ∧
      Q.comp ((splitBoundaryDbarL hq triangleTwists).prod (trineSplitMarkedReadout hq)) =
        ContinuousLinearMap.id ℝ _ := by
  have hA := trineSplit_singleEvaluation hq
  exact Native.BlockG3.equationEvaluation_inverse (splitBoundaryDbarL hq triangleTwists)
    (trineSplitMarkedReadout hq) hA.1 hA.2.1 (trineSplitMarked_kernel_evaluation hq)
    (trineSplit_markedIndex hq)

end JainFirst.PaperFaithful.Pearl2
