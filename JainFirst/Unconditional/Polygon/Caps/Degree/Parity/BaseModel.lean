module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Interface
public import JainFirst.Native.StripAnalysis.StripConstantAngleInverse
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripScalarDiagonalIndex
import all JainFirst.Native.StripAnalysis.StripRealBoundaryModes

/-!
# The base pair `(J Λ, Λ)` is invertible at all weights `0 ≤ δ < π/2` (node `cap-degree`, package C, C3)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g, proof of Lemma 11.11, (11.21) with `α = -π/2`: the base
model of the cap computation is the pair `(J Λ, Λ)` of a Lagrangian plane and its image under the compatible complex
structure. In a Lagrangian frame `F z = Σ_j Re z_j · J v_j - Im z_j · v_j` (`v` a basis of `Λ`), which intertwines
multiplication by `i` with `J`, the pair becomes the diagonal model with real lower lines and upper lines
`e^{-iπ/2} ℝ` in every coordinate; its transverse modes have rates `π k + π/2`, so the constant operator is invertible
for every weight `0 ≤ δ < π/2` (`isInvertible_scalarStripDiagonal_const_of_weight_gap`).

* `lagrangianFrame`: the frame `F` (a real-linear isomorphism `(Fin m → ℂ) ≃ V`);
* **`pairOperator_base_isInvertible`**: `(pairOperator J (Λ.map J) Λ δ).IsInvertible` for `0 ≤ δ < π/2`.

Negative weights are NOT covered: the diagonal modal analysis of the codebase is for `0 ≤ δ` only.
-/

public noncomputable section

open Complex Function Module Set TauCeti
open scoped ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {Ω : SymplecticForm V} {J : AlmostComplexStructure V} {Λ : Submodule ℝ V} {m : ℕ}

/-- The Lagrangian frame `F z = Σ_j Re z_j · J v_j - Im z_j · v_j` of a family `v` in `V`. -/
@[expose] def lagrangianFrameMap (J : AlmostComplexStructure V) (v : Fin m → V) : (Fin m → ℂ) →ₗ[ℝ] V :=
  ∑ j, ((Complex.reLm.comp (LinearMap.proj j)).smulRight (J (v j)) -
    (Complex.imLm.comp (LinearMap.proj j)).smulRight (v j))

theorem lagrangianFrameMap_apply (v : Fin m → V) (z : Fin m → ℂ) :
    lagrangianFrameMap J v z = ∑ j, ((z j).re • J (v j) - (z j).im • v j) := by
  simp [lagrangianFrameMap, LinearMap.sum_apply]

theorem lagrangianFrameMap_I_smul (v : Fin m → V) (z : Fin m → ℂ) :
    lagrangianFrameMap J v (Complex.I • z) = J (lagrangianFrameMap J v z) := by
  rw [lagrangianFrameMap_apply, lagrangianFrameMap_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, zero_add, J.apply_sub, J.apply_smul, J.apply_apply, neg_smul,
    smul_neg]
  abel

/-- A Lagrangian plane meets its image under a tamed complex structure trivially. -/
theorem lagrangian_inf_map_J_eq_bot (hJ : Ω.Tames J) (hΛ : Ω.IsLagrangian Λ) {y w : V} (hy : y ∈ Λ)
    (hw : w ∈ Λ) (h : J y = w) : y = 0 := by
  by_contra hy0
  have hpos := hJ y hy0
  rw [h, SymplecticForm.isIsotropic_iff.mp hΛ.isIsotropic y hy w hw] at hpos
  exact lt_irrefl _ hpos

theorem lagrangianFrameMap_injective (hJ : Ω.Tames J) (hΛ : Ω.IsLagrangian Λ) (v : Basis (Fin m) ℝ Λ) :
    Injective (lagrangianFrameMap J (fun j ↦ (v j : V))) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro z hz
  rw [LinearMap.mem_ker, lagrangianFrameMap_apply] at hz
  let a : V := ∑ j, (z j).re • (v j : V)
  let b : V := ∑ j, (z j).im • (v j : V)
  have ha : a ∈ Λ := Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (v j).2
  have hb : b ∈ Λ := Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (v j).2
  have hJab : J a = b := by
    simp only [a, b, map_sum, J.apply_smul]
    rw [Finset.sum_sub_distrib, sub_eq_zero] at hz
    exact hz
  have ha0 : a = 0 := lagrangian_inf_map_J_eq_bot hJ hΛ ha hb hJab
  have hb0 : b = 0 := by rw [← hJab, ha0, J.apply_zero]
  have hli := v.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  have hre := Fintype.linearIndependent_iff.mp hli (fun j ↦ (z j).re) ha0
  have him := Fintype.linearIndependent_iff.mp hli (fun j ↦ (z j).im) hb0
  funext j
  exact Complex.ext (hre j) (him j)

/-- **The Lagrangian frame** as a real-linear isomorphism `(Fin m → ℂ) ≃ V`. -/
@[expose] def lagrangianFrame [FiniteDimensional ℝ V] (hJ : Ω.Tames J) (hΛ : Ω.IsLagrangian Λ) (hdim : finrank ℝ V = 2 * m)
    (v : Basis (Fin m) ℝ Λ) : (Fin m → ℂ) ≃ₗ[ℝ] V :=
  LinearEquiv.ofBijective (lagrangianFrameMap J (fun j ↦ (v j : V)))
    ⟨lagrangianFrameMap_injective hJ hΛ v,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
        rw [hdim, Module.finrank_pi_fintype]; simp [Complex.finrank_real_complex, mul_comm])).mp
        (lagrangianFrameMap_injective hJ hΛ v)⟩

theorem mem_pi_realLine_iff (z : Fin m → ℂ) :
    z ∈ Submodule.pi univ (fun _ : Fin m ↦ scalarStripRealLine) ↔ ∀ j, (z j).im = 0 := by
  simp only [Submodule.mem_pi, mem_univ, true_implies, Submodule.mem_span_singleton]
  refine forall_congr' fun j ↦ ⟨?_, fun h ↦ ⟨(z j).re, ?_⟩⟩
  · rintro ⟨r, hr⟩
    rw [← hr]
    simp
  · apply Complex.ext <;> simp [h]

theorem mem_pi_angleLine_iff (z : Fin m → ℂ) :
    z ∈ Submodule.pi univ (fun _ : Fin m ↦ Submodule.span ℝ {scalarStripAngleVector (Real.pi / 2)}) ↔
      ∀ j, (z j).re = 0 := by
  have hv : scalarStripAngleVector (Real.pi / 2) = -Complex.I := by
    rw [scalarStripAngleVector, Complex.exp_mul_I]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    ring
  simp only [Submodule.mem_pi, mem_univ, true_implies, Submodule.mem_span_singleton, hv]
  refine forall_congr' fun j ↦ ⟨?_, fun h ↦ ⟨-(z j).im, ?_⟩⟩
  · rintro ⟨r, hr⟩
    rw [← hr]
    simp
  · apply Complex.ext <;> simp [h]

theorem lagrangianFrameMap_eq_sub (v : Fin m → V) (z : Fin m → ℂ) :
    lagrangianFrameMap J v z = J (∑ j, (z j).re • v j) - ∑ j, (z j).im • v j := by
  rw [lagrangianFrameMap_apply, map_sum, ← Finset.sum_sub_distrib]
  simp only [J.apply_smul]

theorem lagrangianFrame_mem_map_J_iff [FiniteDimensional ℝ V] (hJ : Ω.Tames J) (hΛ : Ω.IsLagrangian Λ)
    (hdim : finrank ℝ V = 2 * m) (v : Basis (Fin m) ℝ Λ) (z : Fin m → ℂ) :
    lagrangianFrame hJ hΛ hdim v z ∈ Λ.map J.toLinearMap ↔ ∀ j, (z j).im = 0 := by
  have hli := v.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  change lagrangianFrameMap J (fun j ↦ (v j : V)) z ∈ _ ↔ _
  rw [lagrangianFrameMap_eq_sub]
  have ha : ∑ j, (z j).re • (v j : V) ∈ Λ := Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (v j).2
  have hb : ∑ j, (z j).im • (v j : V) ∈ Λ := Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (v j).2
  constructor
  · rintro ⟨y, hy, hJy⟩
    have hJy' : J (y - ∑ j, (z j).re • (v j : V)) = -∑ j, (z j).im • (v j : V) := by
      change J y = _ at hJy
      rw [J.apply_sub, hJy]
      abel
    have h0 := lagrangian_inf_map_J_eq_bot hJ hΛ (Λ.sub_mem hy ha) (Λ.neg_mem hb) hJy'
    rw [h0, J.apply_zero, zero_eq_neg] at hJy'
    exact Fintype.linearIndependent_iff.mp hli (fun j ↦ (z j).im) hJy'
  · intro h
    refine ⟨∑ j, (z j).re • (v j : V), ha, ?_⟩
    simp [h]

theorem lagrangianFrame_mem_iff [FiniteDimensional ℝ V] (hJ : Ω.Tames J) (hΛ : Ω.IsLagrangian Λ)
    (hdim : finrank ℝ V = 2 * m) (v : Basis (Fin m) ℝ Λ) (z : Fin m → ℂ) :
    lagrangianFrame hJ hΛ hdim v z ∈ Λ ↔ ∀ j, (z j).re = 0 := by
  have hli := v.linearIndependent.map' Λ.subtype (Submodule.ker_subtype Λ)
  change lagrangianFrameMap J (fun j ↦ (v j : V)) z ∈ _ ↔ _
  rw [lagrangianFrameMap_eq_sub]
  have ha : ∑ j, (z j).re • (v j : V) ∈ Λ := Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (v j).2
  have hb : ∑ j, (z j).im • (v j : V) ∈ Λ := Submodule.sum_mem _ fun j _ ↦ Λ.smul_mem _ (v j).2
  constructor
  · intro h
    have hJa : J (∑ j, (z j).re • (v j : V)) ∈ Λ := by
      have := Λ.add_mem h hb
      rwa [sub_add_cancel] at this
    have h0 := lagrangian_inf_map_J_eq_bot hJ hΛ ha hJa rfl
    exact Fintype.linearIndependent_iff.mp hli (fun j ↦ (z j).re) h0
  · intro h
    simp only [h, zero_smul, Finset.sum_const_zero, J.apply_zero, zero_sub]
    exact Λ.neg_mem hb

/-- **Every base pair is the standard diagonal pair** (angle `π/2` in every coordinate of `Fin m → ℂ`), at every
weight `δ` (of either sign): the constant operator of `(J Λ, Λ)` is invertible iff the standard diagonal one is. -/
theorem pairOperator_base_isInvertible_iff [FiniteDimensional ℝ V] (hJ : Ω.Compatible J)
    (hΛ : Ω.IsLagrangian Λ) (hdim : finrank ℝ V = 2 * m) (δ : ℝ) :
    (pairOperator J (Λ.map J.toLinearMap) Λ δ).IsInvertible ↔
      (stripConstantPrincipal scalarStripDiagonalPrincipal δ
        (scalarStripDiagonalPlanes (fun _ : Fin m ↦ BoundedContinuousFunction.const ℝ (Real.pi / 2))) 4).IsInvertible := by
  have hT := ((Ω.compatible_iff J).mp hJ).2
  have hΛdim : finrank ℝ Λ = m := by have := hΛ.two_mul_finrank; omega
  let v : Basis (Fin m) ℝ Λ := Module.finBasisOfFinrankEq ℝ Λ hΛdim
  let F := lagrangianFrame hT hΛ hdim v
  let A : V ≃L[ℝ] (Fin m → ℂ) := F.symm.toContinuousLinearEquiv
  have hAJ (w : V) : A (capJ J w) = scalarStripDiagonalPrincipal (A w) := by
    have h1 : F (Complex.I • F.symm w) = J w := by
      change lagrangianFrameMap J (fun j ↦ (v j : V)) (Complex.I • F.symm w) = J w
      rw [lagrangianFrameMap_I_smul]
      exact congrArg J (F.apply_symm_apply w)
    change F.symm (J w) = fun i ↦ (AlmostComplexStructure.ofComplexModule ℂ) (F.symm w i)
    rw [← h1, F.symm_apply_apply]
    funext i
    rw [AlmostComplexStructure.ofComplexModule_apply]
    rfl
  have hP := stripConstantPrincipal_properties_of_constantFibreEquiv A (capJ J)
    scalarStripDiagonalPrincipal hAJ δ (fun b _ ↦ if b then Λ else Λ.map J.toLinearMap) 4
  refine hP.2.2.trans ?_
  have hplanes : (fun (b : Bool) (s : ℝ) ↦
      ((fun (b : Bool) (_ : ℝ) ↦ if b then Λ else Λ.map J.toLinearMap) b s).map A.toLinearMap) =
      scalarStripDiagonalPlanes (fun _ : Fin m ↦ BoundedContinuousFunction.const ℝ (Real.pi / 2)) := by
    funext b s
    ext z
    change z ∈ Submodule.map (F.symm : V →ₗ[ℝ] (Fin m → ℂ)) _ ↔ _
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_symm]
    cases b
    · change F z ∈ Λ.map J.toLinearMap ↔ z ∈ Submodule.pi univ (fun _ : Fin m ↦ scalarStripRealLine)
      rw [lagrangianFrame_mem_map_J_iff, mem_pi_realLine_iff]
    · change F z ∈ Λ ↔ z ∈ Submodule.pi univ
        (fun _ : Fin m ↦ Submodule.span ℝ {scalarStripAngleVector (Real.pi / 2)})
      rw [lagrangianFrame_mem_iff, mem_pi_angleLine_iff]
  rw [hplanes]

/-- **Any two base pairs of the same rank are invertible at the same weights** (both are the standard diagonal pair).
Used to carry the interval of the standard base pair `standardBaseOperator` (clause (j) of `HeightWeightFacts`) to every
base pair. -/
theorem pairOperator_base_isInvertible_iff_base [FiniteDimensional ℝ V] (hJ : Ω.Compatible J)
    (hΛ : Ω.IsLagrangian Λ) (hdim : finrank ℝ V = 2 * m) {V' : Type} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    [FiniteDimensional ℝ V'] {Ω' : SymplecticForm V'} {J' : AlmostComplexStructure V'} {Λ' : Submodule ℝ V'}
    (hJ' : Ω'.Compatible J') (hΛ' : Ω'.IsLagrangian Λ') (hdim' : finrank ℝ V' = 2 * m) (δ : ℝ) :
    (pairOperator J (Λ.map J.toLinearMap) Λ δ).IsInvertible ↔
      (pairOperator J' (Λ'.map J'.toLinearMap) Λ' δ).IsInvertible :=
  (pairOperator_base_isInvertible_iff hJ hΛ hdim δ).trans
    (pairOperator_base_isInvertible_iff hJ' hΛ' hdim' δ).symm

/-- **C3: the base pair `(J Λ, Λ)` is invertible at every weight `0 ≤ δ < π/2`.** -/
theorem pairOperator_base_isInvertible [FiniteDimensional ℝ V] (hJ : Ω.Compatible J)
    (hΛ : Ω.IsLagrangian Λ) {δ : ℝ} (hδ : 0 ≤ δ) (hδπ : δ < Real.pi / 2) :
    (pairOperator J (Λ.map J.toLinearMap) Λ δ).IsInvertible := by
  obtain ⟨m, hdim⟩ : ∃ m, finrank ℝ V = 2 * m := ⟨finrank ℝ Λ, hΛ.two_mul_finrank.symm⟩
  refine (pairOperator_base_isInvertible_iff hJ hΛ hdim δ).mpr ?_
  refine isInvertible_scalarStripDiagonal_const_of_weight_gap (fun _ ↦ Real.pi / 2) hδ fun _ k ↦ ?_
  unfold scalarStripModeRate
  have hk : (1 / 2 : ℝ) ≤ |(k : ℝ) + 1 / 2| := by
    rcases le_or_gt 0 k with hk | hk
    · rw [abs_of_nonneg (by positivity)]
      have : (0 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_iff.mpr hk)
      rw [abs_of_neg (by linarith)]
      linarith
  have hpi := Real.pi_pos
  rw [show Real.pi * (k : ℝ) + Real.pi / 2 = Real.pi * ((k : ℝ) + 1 / 2) by ring, abs_mul,
    abs_of_pos hpi]
  nlinarith

end JainFirst.Unconditional.Polygon.Caps.Degree
