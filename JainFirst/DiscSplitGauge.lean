module

public import JainFirst.DiscUnitaryExtension
public import TauCeti.LinearAlgebra.TotallyReal.Lagrangian
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Index
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.Star.Unitary
import TauCeti.Analysis.InnerProductSpace.Reflection
import TauCeti.Analysis.Matrix.PosDef

/-!
# A continuous disc gauge to a split totally real loop

Real orthonormalization followed by polar decomposition gives a unitary frame with real
orthogonal endpoint monodromy. A path of determinant-one real orthogonal matrices puts
that monodromy on the first coordinate. Removing the determinant from that coordinate
leaves a unitary loop that extends over the disc. The continuous lift of the determinant
angle supplies the one rotating coordinate.
-/

public noncomputable section

open Complex Matrix Matrix.GeneralLinearGroup Matrix.UnitaryGroup Metric Set TauCeti
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator unitInterval

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

private theorem exists_disc_extension {X : Type*} [TopologicalSpace X] [ContractibleSpace X]
    {x : X} (γ : Path x x) : ∃ F : C(closedBall (0 : ℂ) 1, X),
      ∀ t : I, F ⟨(unitToCircle t).val, sphere_subset_closedBall (unitToCircle t).2⟩ =
        γ t := by
  have h : γ.toCircle.Nullhomotopic := by
    simpa using (id_nullhomotopic X).comp_left γ.toCircle
  obtain ⟨F, hF⟩ := γ.toCircle.nullhomotopic_iff_exists_extension_closedBall.1 h
  exact ⟨F, fun t ↦ (hF (unitToCircle t)).trans (γ.toCircle_unitToCircle t)⟩

private def complexify {n : Type*} [Fintype n] [DecidableEq n] :
    unitaryGroup n ℝ →* unitaryGroup n ℂ where
  toFun O := ⟨(O : Matrix n n ℝ).map ((↑) : ℝ → ℂ), map_ofReal_mem_unitaryGroup O.2⟩
  map_one' := Subtype.ext (map_one Complex.ofRealHom.mapMatrix)
  map_mul' O P := Subtype.ext (map_mul Complex.ofRealHom.mapMatrix
    (O : Matrix n n ℝ) (P : Matrix n n ℝ))

private theorem continuous_complexify {n : Type*} [Fintype n] [DecidableEq n] :
    Continuous (complexify (n := n)) :=
  (continuous_subtype_val.matrix_map continuous_ofReal).subtype_mk _

private theorem coe_detCircle_complexify {n : Type*} [Fintype n] [DecidableEq n]
    (O : unitaryGroup n ℝ) :
    (detCircle (complexify O) : ℂ) = ((O : Matrix n n ℝ).det : ℂ) := by
  rw [coe_detCircle]
  exact (RingHom.map_det Complex.ofRealHom (O : Matrix n n ℝ)).symm

private theorem det_sq_realUnitary {n : Type*} [Fintype n] [DecidableEq n]
    (O : unitaryGroup n ℝ) : (O : Matrix n n ℝ).det ^ 2 = 1 := by
  simpa only [pow_two, star_trivial] using
    Unitary.star_mul_self_of_mem (det_of_mem_unitary O.2)

private theorem exists_det_one_path {n : Type*} [Fintype n] [DecidableEq n]
    (O : unitaryGroup n ℝ) (hO : (O : Matrix n n ℝ).det = 1) :
    ∃ R : Path (1 : unitaryGroup n ℝ) O, ∀ t, (R t : Matrix n n ℝ).det = 1 := by
  let Q := toLinearIsometryEquiv O
  have hQ : (LinearEquiv.det Q.toLinearEquiv : ℝ) = 1 := by
    rw [LinearEquiv.coe_det]
    exact (det_toLinearIsometryEquiv O).trans hO
  obtain ⟨e, he, he₀, he₁⟩ := Q.exists_contDiff_path_of_det_eq_one hQ
  let b := EuclideanSpace.basisFun n ℝ
  let r (t : I) : unitaryGroup n ℝ :=
    ⟨(e t).toLinearIsometry.toLinearMap.toMatrix b.toBasis b.toBasis,
      (e t).toMatrix_mem_unitaryGroup b b⟩
  have hc : Continuous r := by
    apply continuous_induced_rng.2
    apply continuous_matrix
    intro i j
    change Continuous fun t : I ↦ ((e t).toLinearIsometry.toLinearMap.toMatrix
      b.toBasis b.toBasis) i j
    simp only [LinearMap.toMatrix_apply, LinearIsometry.coe_toLinearMap, b,
      OrthonormalBasis.coe_toBasis]
    exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp
      (he.continuous.comp (continuous_subtype_val.prodMk continuous_const))
  have ht (t : I) : toLinearIsometryEquiv (r t) = e t := by
    have hM : toEuclideanLin (r t : Matrix n n ℝ) = (e t).toLinearIsometry.toLinearMap := by
      change toEuclideanLin
        ((e t).toLinearIsometry.toLinearMap.toMatrix b.toBasis b.toBasis) = _
      rw [toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_toMatrix]
    apply LinearIsometryEquiv.ext
    intro v
    rw [toLinearIsometryEquiv_apply]
    exact LinearMap.congr_fun hM v
  have hr₀ : r 0 = 1 := toLinearIsometryEquiv_injective (by
    rw [ht, map_one]
    exact LinearIsometryEquiv.ext fun v ↦ he₀ v)
  have hr₁ : r 1 = O := toLinearIsometryEquiv_injective (by
    rw [ht]
    exact LinearIsometryEquiv.ext fun v ↦ he₁ v)
  let d (t : I) : ℝ := (r t : Matrix n n ℝ).det
  have hd : Continuous d := (continuous_subtype_val.comp hc).matrix_det
  have hd₀ : d 0 = 1 := by simp [d, hr₀]
  refine ⟨⟨⟨r, hc⟩, hr₀, hr₁⟩, fun t ↦ ?_⟩
  change d t = 1
  by_contra h
  have hneg : d t = -1 := by
    have hs : (d t - 1) * (d t + 1) = 0 := by nlinarith [det_sq_realUnitary (r t)]
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 hs).resolve_left (sub_ne_zero.2 h))
  have hrange : (0 : ℝ) ∈ range d :=
    (isPreconnected_range hd).ordConnected.out (mem_range_self t) (mem_range_self (0 : I))
      (by rw [hneg, hd₀]; norm_num)
  obtain ⟨s, hs⟩ := hrange
  have hh := det_sq_realUnitary (r s)
  change d s ^ 2 = 1 at hh
  rw [hs] at hh
  norm_num at hh

private def determinantDiagonal (n : ℕ) : Circle →* unitaryGroup (Fin (n + 1)) ℂ where
  toFun a := unitaryTorusHom _ (fun i ↦ if i = 0 then a else 1)
  map_one' := by
    simp only [ite_self]
    exact map_one (unitaryTorusHom (Fin (n + 1)))
  map_mul' a b := by
    rw [← map_mul]
    congr 1
    funext i
    by_cases hi : i = 0 <;> simp [hi]

private theorem continuous_determinantDiagonal (n : ℕ) : Continuous (determinantDiagonal n) :=
  (continuous_unitaryTorusHom).comp (continuous_pi fun i ↦ by
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      fun_prop
    · simp only [ite_eq_right hi]
      exact continuous_const)

private theorem coe_determinantDiagonal (n : ℕ) (a : Circle) :
    (determinantDiagonal n a : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) =
      diagonal (fun i ↦ ((if i = 0 then a else 1 : Circle) : ℂ)) :=
  coe_unitaryTorusHom _

private theorem detCircle_determinantDiagonal (n : ℕ) (a : Circle) :
    detCircle (determinantDiagonal n a) = a := by
  apply Circle.ext
  rw [coe_detCircle, coe_determinantDiagonal, det_diagonal, Finset.prod_eq_single (0 : Fin (n + 1))]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private def realDeterminantDiagonal {n : ℕ} (O : unitaryGroup (Fin (n + 1)) ℝ) :
    unitaryGroup (Fin (n + 1)) ℝ :=
  ⟨diagonal fun i ↦ if i = 0 then O.val.det else 1,
    diagonal_mem_unitary.2 (Pi.mem_unitary_iff.2 fun i ↦ by
      by_cases hi : i = 0
      · simpa [hi] using det_of_mem_unitary O.2
      · simp [hi])⟩

private theorem det_realDeterminantDiagonal {n : ℕ} (O : unitaryGroup (Fin (n + 1)) ℝ) :
    (realDeterminantDiagonal O).val.det = O.val.det := by
  change (diagonal fun i : Fin (n + 1) ↦ if i = 0 then O.val.det else 1).det = _
  rw [det_diagonal, Finset.prod_eq_single (0 : Fin (n + 1))]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

private theorem complexify_realDeterminantDiagonal {n : ℕ} (O : unitaryGroup (Fin (n + 1)) ℝ) :
    complexify (realDeterminantDiagonal O) = determinantDiagonal n (detCircle (complexify O)) := by
  apply Subtype.ext
  rw [coe_determinantDiagonal]
  change (diagonal (fun i : Fin (n + 1) ↦ if i = 0 then O.val.det else 1)).map
    ((↑) : ℝ → ℂ) = _
  ext i j
  by_cases hij : i = j
  · subst j
    simp only [Matrix.map_apply, diagonal_apply_eq]
    by_cases hi : i = 0
    · simp only [ite_eq_left hi]
      exact (coe_detCircle_complexify O).symm
    · simp [hi]
  · simp [Matrix.map_apply, diagonal_apply_ne _ hij]

private theorem exists_matrix_frame {n : Type*} [Fintype n] [DecidableEq n]
    (Λ : TotallyRealLoop (EuclideanSpace ℂ n)) :
    ∃ M : C(I, GL n ℂ), ∀ t, (M t : Matrix n n ℂ).realImage = Λ t := by
  obtain ⟨L, hL, A, hAc, hA⟩ := Λ.exists_frame
  obtain ⟨C, hC⟩ := isMaximalTotallyReal_realSubspace.exists_linearEquiv_map_eq hL
  let M (t : I) := ofEuclideanCLE (C.toContinuousLinearEquiv.trans (A t))
  have hMc : Continuous M := continuous_ofEuclideanCLE <|
    (hAc.clm_comp (continuous_const (y := (C.toContinuousLinearEquiv :
      EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n)))).congr fun _ ↦
        ContinuousLinearEquiv.comp_coe _ _
  refine ⟨⟨M, hMc⟩, fun t ↦ ?_⟩
  change (M t : Matrix n n ℂ).realImage = Λ t
  rw [show M t = ofEuclideanCLE (C.toContinuousLinearEquiv.trans (A t)) from rfl,
    realImage_ofEuclideanCLE, hA t, ← hC, ← Submodule.map_comp]
  exact congrArg (fun f ↦ (realSubspace n).map f) (LinearMap.ext fun _ ↦ by simp)

/-- An extending complex gauge takes the one-coordinate rotating model to the given
totally real loop. The angle of the rotating coordinate is `π * k * t`. -/
theorem exists_matrix_split_gauge {n : ℕ}
    (Λ : TotallyRealLoop (EuclideanSpace ℂ (Fin (n + 1)))) :
    ∃ (k : ℤ) (G : C(closedBall (0 : ℂ) 1, GL (Fin (n + 1)) ℂ)), ∀ t : I,
      Λ t = ((G ⟨(Circle.expLoop t).val, sphere_subset_closedBall (Circle.expLoop t).2⟩ :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) *
        diagonal (fun i ↦ if i = 0 then
          Complex.exp ((Real.pi * k * t : ℝ) * Complex.I) else 1)).realImage :=
    by
  let ι := Fin (n + 1)
  obtain ⟨M, hM⟩ := exists_matrix_frame Λ
  let N (t : I) := realOrthonormalize (M t)
  have hNc : Continuous N := continuous_realOrthonormalize M.continuous
  have hN (t : I) : (N t : Matrix ι ι ℂ).realImage = Λ t :=
    (realImage_realOrthonormalize (M t)).trans (hM t)
  obtain ⟨o, ho, he⟩ := exists_mem_orthogonalGroup_eq_mul_map_ofReal
    (M := N 0) (M' := N 1) (by rw [hN, hN]; exact Λ.toFun_zero_eq_toFun_one)
    (map_re_conjTranspose_mul_self_realOrthonormalize _)
    (map_re_conjTranspose_mul_self_realOrthonormalize _)
  let O : unitaryGroup ι ℝ := ⟨o, ho⟩
  have hN₁ : N 1 = N 0 * Unitary.toUnits (complexify O) := Units.ext he
  let U (t : I) := (N t).polarUnitary
  have hUc : Continuous U :=
    ((contMDiff_coe_polarUnitary (n := ι) (𝕜 := ℂ) (k := 0)).continuous.comp hNc).subtype_mk _
  have hU₁ : U 1 = U 0 * complexify O := by
    change (N 1).polarUnitary = (N 0).polarUnitary * complexify O
    rw [hN₁]
    simpa using Units.polarUnitary_unitary_mul_mul_unitary (N 0) 1 (complexify O)
  let hP (t : I) := N t * (Unitary.toUnits (U t))⁻¹
  have hPc : Continuous hP := hNc.mul
    (((contMDiff_toUnits_polarUnitary (n := ι) (𝕜 := ℂ) (k := 0)).continuous.comp hNc).inv)
  have hPpos (t : I) : (hP t : Matrix ι ι ℂ).PosDef := by
    rw [show (hP t : Matrix ι ι ℂ) =
      ((N t * (Unitary.toUnits (N t).polarUnitary)⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) from rfl,
      coe_mul_inv_toUnits_polarUnitary]
    exact posDef_sqrt_mul_star _
  have hP₁ : hP 1 = hP 0 := by
    dsimp only [hP]
    rw [hN₁, hU₁, map_mul, _root_.mul_inv_rev]
    simp [mul_assoc]
    exact mul_inv_cancel_left _ _
  let P (t : I) : {P : Matrix ι ι ℂ | P.PosDef} := ⟨hP t, hPpos t⟩
  let _ : ContractibleSpace {P : Matrix ι ι ℂ | P.PosDef} :=
    Convex.contractibleSpace (convex_setOfPred_posDef (𝕜 := ℝ)) ⟨1, PosDef.one⟩
  let γP : Path (P 0) (P 0) :=
    ⟨⟨P, (Units.continuous_val.comp hPc).subtype_mk _⟩, rfl,
      Subtype.ext (congrArg Units.val hP₁)⟩
  obtain ⟨PD, hPD⟩ := exists_disc_extension γP
  let Pext (z : closedBall (0 : ℂ) 1) : GL ι ℂ := (PD z).2.isUnit.unit
  have hPext : Continuous Pext := Units.isOpenEmbedding_val.continuous_iff.2 (by
    simpa only [Function.comp_def, Pext, IsUnit.unit_spec] using PD.continuous.subtype_val)
  let J := realDeterminantDiagonal O
  have hdet : (O⁻¹ * J).val.det = 1 := by
    change ((O⁻¹ : unitaryGroup ι ℝ).val * J.val).det = 1
    rw [det_mul, det_realDeterminantDiagonal, ← det_mul]
    change (O⁻¹ * O).val.det = 1
    rw [inv_mul_cancel, Submonoid.coe_one, det_one]
  obtain ⟨R, hR⟩ := exists_det_one_path (O⁻¹ * J) hdet
  let d (t : I) := detCircle (U t)
  let D (a : Circle) := determinantDiagonal n a
  have hd : Continuous d := continuous_detCircle.comp hUc
  have hD₁ : D (d 1) = D (d 0) * complexify J := by
    simp only [d, D, hU₁, map_mul, J, complexify_realDeterminantDiagonal]
    rfl
  let B (t : I) := U t * complexify (R t) * (D (d t))⁻¹
  have hBc : Continuous B := (hUc.mul (continuous_complexify.comp R.continuous)).mul
    ((continuous_determinantDiagonal n).comp hd).inv
  have hB₁ : B 1 = B 0 := by
    dsimp only [B]
    rw [R.source, R.target, hU₁, hD₁, map_one, map_mul, map_inv]
    simp [_root_.mul_inv_rev, mul_assoc]
    exact mul_inv_cancel_left _ _
  have hBD (t : I) : detCircle (B t) = 1 := by
    have hdc : detCircle (complexify (R t)) = 1 :=
      Circle.ext (by rw [coe_detCircle_complexify, hR]; simp)
    change detCircle (U t * complexify (R t) * (determinantDiagonal n (d t))⁻¹) = 1
    rw [map_mul, map_mul, hdc, mul_one, map_inv, detCircle_determinantDiagonal]
    exact mul_inv_cancel (d t)
  let γB : Path (B 0) (B 0) := ⟨⟨B, hBc⟩, rfl, hB₁⟩
  have hγB (z : Circle) : detCircle (γB.toCircle z) = detCircle (γB.toCircle 1) := by
    obtain ⟨t, rfl⟩ := unitToCircle_surjective z
    rw [γB.toCircle_unitToCircle, γB.toCircle_one]
    exact (hBD t).trans (hBD 0).symm
  obtain ⟨BD, hBDisc⟩ := exists_unitary_disc_extension_of_det_const γB.toCircle hγB
  let γd : Path (d 0) (d 1) := ⟨⟨d, hd⟩, rfl, rfl⟩
  obtain ⟨θ, hθ⟩ := Circle.exists_lift γd
  let k := Λ.maslovIndex
  have hAngle : θ 1 - θ 0 = k * Real.pi := by
    refine Λ.sub_eq_maslovIndex_mul_pi
      (fun t ↦ ((N t : Matrix ι ι ℂ).toEuclideanCLE (N t).det_ne_zero).toLinearEquiv)
      (fun t ↦ (hN t).symm.trans (realImage_eq_map_toEuclideanCLE _))
      θ.continuous ?_
    intro t
    have ht : Circle.exp (θ t) = d t := hθ t
    have ht' : Complex.exp (θ t * Complex.I) = (U t : Matrix ι ι ℂ).det := by
      simpa only [Circle.coe_exp, d, coe_detCircle] using congrArg (fun z : Circle ↦ (z : ℂ)) ht
    rw [det_toEuclideanCLE, ht', show (U t : Matrix ι ι ℂ).det =
      (N t : Matrix ι ι ℂ).det / ‖(N t : Matrix ι ι ℂ).det‖ from det_polarUnitary _]
    have hne : (↑‖(N t : Matrix ι ι ℂ).det‖ : ℂ) ≠ 0 := by simp [(N t).det_ne_zero]
    rw [mul_comm, div_mul_cancel₀ _ hne]
  let restPhase (t : I) := θ t - Real.pi * (k : ℝ) * t
  have hPhase₀ : restPhase 0 = θ 0 := by simp [restPhase]
  have hPhase₁ : restPhase 1 = θ 0 := by
    simp only [restPhase, Set.Icc.coe_one, mul_one, mul_comm Real.pi]
    exact sub_eq_iff_eq_add.2 ((sub_eq_iff_eq_add.1 hAngle).trans (add_comm _ _))
  let γPhase : Path (θ 0) (θ 0) :=
    ⟨⟨restPhase, by unfold restPhase; fun_prop⟩, hPhase₀, hPhase₁⟩
  obtain ⟨SD, hSD⟩ := exists_disc_extension γPhase
  let G (z : closedBall (0 : ℂ) 1) :=
    Pext z * Unitary.toUnits (BD z * D (Circle.exp (SD z)))
  have hG : Continuous G := hPext.mul <| Units.isOpenEmbedding_val.continuous_iff.2 <|
    continuous_subtype_val.comp (BD.continuous.mul ((continuous_determinantDiagonal n).comp
      (Circle.exp.continuous.comp SD.continuous)))
  refine ⟨k, ⟨G, hG⟩, fun t ↦ ?_⟩
  rw [Circle.expLoop_apply, ← unitToCircle_apply]
  change Λ t = ((G ⟨(unitToCircle t).val, _⟩ : Matrix ι ι ℂ) *
    diagonal (fun i : ι ↦ if i = 0 then
      Complex.exp ((Real.pi * k * t : ℝ) * Complex.I) else 1)).realImage
  let w : closedBall (0 : ℂ) 1 :=
    ⟨(unitToCircle t).val, sphere_subset_closedBall (unitToCircle t).2⟩
  change Λ t = ((G w : Matrix ι ι ℂ) * _).realImage
  have hpw : Pext w = hP t := Units.ext (by
    change ((PD w).2.isUnit.unit : Matrix ι ι ℂ) = _
    rw [IsUnit.unit_spec]
    exact congrArg Subtype.val (hPD t))
  have hbw : BD w = B t :=
    (hBDisc (unitToCircle t)).trans (γB.toCircle_unitToCircle t)
  have hsw : SD w = restPhase t := hSD t
  have heD : Circle.exp (restPhase t) * Circle.exp (Real.pi * (k : ℝ) * t) =
      d t := by
    rw [← Circle.exp_add,
      show restPhase t + Real.pi * (k : ℝ) * t = θ t from sub_add_cancel _ _]
    exact hθ t
  have hdiag : (D (Circle.exp (Real.pi * (k : ℝ) * t)) : Matrix ι ι ℂ) =
      diagonal (fun i ↦ if i = 0 then
        Complex.exp ((Real.pi * k * t : ℝ) * Complex.I) else 1) := by
    rw [show D (Circle.exp (Real.pi * (k : ℝ) * t)) =
      determinantDiagonal n (Circle.exp (Real.pi * (k : ℝ) * t)) from rfl,
      coe_determinantDiagonal]
    apply congrArg diagonal
    funext i
    by_cases hi : i = 0 <;> simp [hi, Circle.coe_exp]
  rw [← hdiag]
  have hDD : D (Circle.exp (restPhase t)) * D (Circle.exp (Real.pi * (k : ℝ) * t)) = D (d t) :=
    ((map_mul (determinantDiagonal n) _ _).symm).trans (congrArg D heD)
  have hprod : B t * D (Circle.exp (restPhase t)) * D (Circle.exp (Real.pi * (k : ℝ) * t)) =
      U t * complexify (R t) := by
    rw [mul_assoc, hDD]
    exact inv_mul_cancel_right (U t * complexify (R t)) (D (d t))
  have hGw : G w * Unitary.toUnits (D (Circle.exp (Real.pi * (k : ℝ) * t))) =
      N t * Unitary.toUnits (complexify (R t)) := by
    simp only [G, hpw, hbw, hsw]
    rw [mul_assoc (hP t), ← map_mul, hprod, map_mul]
    dsimp only [hP]
    simp [mul_assoc]
    rfl
  change Λ t = ((G w * Unitary.toUnits (D (Circle.exp (Real.pi * (k : ℝ) * t))) :
    GL ι ℂ) : Matrix ι ι ℂ).realImage
  rw [hGw]
  change Λ t =
    ((N t : Matrix ι ι ℂ) * ((R t : Matrix ι ι ℝ).map ((↑) : ℝ → ℂ))).realImage
  have hRt : IsUnit (R t).val := ⟨Unitary.toUnits (R t), Unitary.val_toUnits_apply _⟩
  rw [realImage_mul_map_ofReal _ hRt, hN]

end JainFirst.DiscSobolev
