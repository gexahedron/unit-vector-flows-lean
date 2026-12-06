module

public import JainFirst.Native.StripAnalysis.StripConstantAngleInverse
public import JainFirst.Native.StripAnalysis.StripDiagonalEndMode
public import JainFirst.Native.StripAnalysis.StripEndEigenvalueGap
public import JainFirst.Native.StripAnalysis.StripEuclideanMovingBoundaryFrameIndex
import all JainFirst.Native.StripAnalysis.StripUnitaryBoundaryIndex
import JainFirst.Native.StripAnalysis.StripUnitaryEndFactor
import Mathlib.Tactic.Group

/-! A recorded physical spectral gap is enough for the positive-weight end
inverse. The diagonal Fourier modes are tested in the literal recorded
frame; no comparison of the two norms, or smaller Neumann cap, is used. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold Matrix Matrix.UnitaryGroup Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Elementwise

namespace JainFirst.Pairwise.NativeBaseStage

open NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ

/-- There are fixed complex modal coordinates for the exact end planes.
They normalize both original planes simultaneously. -/
theorem exists_normalizedEnd_modeCoordinates {n : ℕ}
    (P : Bool → Submodule ℝ (H (n + 1)))
    (hRank : ∀ b, Module.finrank ℝ (P b) = n + 1)
    (hIso : ∀ b, ∀ x ∈ P b, ∀ y ∈ P b, (inner ℂ x y).im = 0)
    (hTrans : Disjoint (P false) (P true)) :
    ∃ (e : H (n + 1) ≃L[ℝ] (Fin (n + 1) → ℂ)) (θ : Fin (n + 1) → ℝ),
      (∀ x, e (stripEuclideanPrincipal (n + 1) x) = scalarStripDiagonalPrincipal (e x)) ∧
      (P false).map e.toLinearMap = stripRealProduct (n + 1) ∧
      (P true).map e.toLinearMap =
        (stripRealProduct (n + 1)).map
          (stripMatrixOperator (diagonal fun i ↦ scalarStripAngleVector (θ i))).toLinearMap := by
  obtain ⟨_, W, _, _, _, _, hW, _⟩ := exists_stripUnitaryFrames_of_plateau
    (fun b (_ : ℝ) ↦ P b) (fun _ ↦ P)
    (fun _ ↦ contDiff_const) (fun b _ ↦ hRank b)
    (fun b _ ↦ hIso b) (fun _ _ ↦ Eventually.of_forall fun _ ↦ rfl)
  let A (b : Bool) := W b false
  have hA (b : Bool) : (A b : Mat (n + 1)).realImage = P b := hW b false
  have hT := stripUnitaryPair_end_transverse_of_boundaryFrames P A hA hTrans
  obtain ⟨O, K, θ, hFactor⟩ := exists_stripUnitaryEnd_factor ((A false)⁻¹ * A true) hT
  let M : U (n + 1) := (stripOrthogonalComplexification O)⁻¹ * (A false)⁻¹
  obtain ⟨L, hL⟩ := stripMatrixOperator_isInvertible (M : Mat (n + 1))
    (UnitaryGroup.det_isUnit M).ne_zero
  let e := (stripEuclideanProductEquiv (n + 1)).trans L
  have hLC (v : Fin (n + 1) → ℂ) :
      L (scalarStripDiagonalPrincipal v) = scalarStripDiagonalPrincipal (L v) := by
    change L.toContinuousLinearMap (scalarStripDiagonalPrincipal v) =
      scalarStripDiagonalPrincipal (L.toContinuousLinearMap v)
    rw [hL, scalarStripDiagonalPrincipal_apply, scalarStripDiagonalPrincipal_apply]
    exact stripMatrixOperator_complex _ _
  have hMapped (b : Bool) : (P b).map e.toLinearMap =
      (stripRealProduct (n + 1)).map
        (stripMatrixOperator ((M * A b : U (n + 1)) : Mat (n + 1))).toLinearMap := by
    change (P b).map (L.toLinearMap.comp (stripEuclideanProductEquiv (n + 1)).toLinearMap) = _
    rw [Submodule.map_comp, ← hA b, stripEuclideanProductEquiv_map_realImage,
      show L.toLinearMap = (stripMatrixOperator (M : Mat (n + 1))).toLinearMap from
        congrArg ContinuousLinearMap.toLinearMap hL,
      ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul]
    rfl
  refine ⟨e, θ, ?_, ?_, ?_⟩
  · intro v
    change L (stripEuclideanProductEquiv (n + 1) (stripEuclideanPrincipal (n + 1) v)) =
      scalarStripDiagonalPrincipal (L (stripEuclideanProductEquiv (n + 1) v))
    rw [stripEuclideanProductEquiv_intertwines, hLC]
  · rw [hMapped, show M * A false = stripOrthogonalComplexification O⁻¹ by
      simp [M, mul_assoc, map_inv]]
    exact stripRealProduct_map_of_orthogonal O⁻¹
  · let Q := unitaryTorusHom (Fin (n + 1)) (fun i ↦ Circle.exp (-θ i))
    have hMA : M * A true = Q * stripOrthogonalComplexification K := by
      change ((stripOrthogonalComplexification O)⁻¹ * (A false)⁻¹) * A true = _
      rw [mul_assoc, hFactor]
      change (stripOrthogonalComplexification O)⁻¹ *
        (stripOrthogonalComplexification O * Q * stripOrthogonalComplexification K) =
          Q * stripOrthogonalComplexification K
      group
    have hQ : (Q : Mat (n + 1)) = diagonal fun i ↦ scalarStripAngleVector (θ i) := by
      rw [coe_unitaryTorusHom]
      rfl
    rw [hMapped, hMA, UnitaryGroup.mul_val, hQ, stripMatrixOperator_mul,
      ContinuousLinearMap.toLinearMap_comp, Submodule.map_comp, stripRealProduct_map_of_orthogonal]

/-- At the given nonnegative weight, the normalized completed end operator
is invertible whenever its original spectral frame has a strictly larger
recorded coercive gap. The constant map need not be isometric. -/
theorem normalizedEnd_isInvertible_of_recordedGap {n : ℕ} {W : Type}
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (P : Bool → Submodule ℝ (H (n + 1)))
    (hRank : ∀ b, Module.finrank ℝ (P b) = n + 1)
    (hIso : ∀ b, ∀ x ∈ P b, ∀ y ∈ P b, (inner ℂ x y).im = 0)
    (hTrans : Disjoint (P false) (P true))
    (R : H (n + 1) ≃L[ℝ] W)
    (Jt : ℝ → AlmostComplexStructure W) (F : Bool → Submodule ℝ W)
    (hMap : ∀ b, (P b).map R.toLinearMap = F b)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      Jt t (R x) = R (stripEuclideanPrincipal (n + 1) x))
    {gap δ : ℝ} (hGap : SpectralGapRealization
      (TauCeti.Floer.asymptoticOperator Jt (fun _ ↦ 0)) (F false) (F true) gap)
    (hδ : 0 ≤ δ) (hWeight : δ < gap) :
    (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ (fun b _ ↦ P b) 4).IsInvertible := by
  obtain ⟨e, θ, hE, hL, hU⟩ := exists_normalizedEnd_modeCoordinates P hRank hIso hTrans
  let C := e.symm.trans R
  have hC (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (x : Fin (n + 1) → ℂ) :
      Jt t (C x) = C (scalarStripDiagonalPrincipal x) := by
    have he : stripEuclideanPrincipal (n + 1) (e.symm x) =
        e.symm (scalarStripDiagonalPrincipal x) := by
      apply e.injective
      rw [hE, e.apply_symm_apply, e.apply_symm_apply]
    change Jt t (R (e.symm x)) = R (e.symm (scalarStripDiagonalPrincipal x))
    rw [hJ t ht, he]
  have hPull (b : Bool) {x : Fin (n + 1) → ℂ} (hx : x ∈ (P b).map e.toLinearMap) :
      C x ∈ F b := by
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
    rw [← hMap b]
    exact ⟨y, hy, by change R y = R (e.symm (e y)); rw [e.symm_apply_apply]⟩
  have hMode (i : Fin (n + 1)) (k : ℤ) : δ < |scalarStripModeRate k + θ i| := by
    let f := stripDiagonalEndMode θ i k
    let v := C ∘ f
    have hf : ContDiff ℝ ∞ f := contDiff_stripDiagonalEndMode θ i k
    have hv : ContDiff ℝ ∞ v := C.contDiff.comp hf
    have hb := stripDiagonalEndMode_boundary θ i k
    have h₀ : v 0 ∈ F false := hPull false (hL.symm ▸ hb.1)
    have h₁ : v 1 ∈ F true := hPull true (hU.symm ▸ hb.2)
    have hNz : ∃ t ∈ Icc (0 : ℝ) 1, v t ≠ 0 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, (map_ne_zero_iff _ C.injective).2 (stripDiagonalEndMode_ne_zero θ i k 0)⟩
    refine hWeight.trans_le (le_abs_eigenvalue_of_spectralGapRealization
      hGap v (hv.of_le (by simp)).contDiffOn h₀ h₁ hNz ?_)
    intro t ht
    have hd : deriv v t = C (deriv f t) :=
      (C.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        ((hf.differentiable (by simp) t).hasDerivAt)).deriv
    rw [TauCeti.Floer.asymptoticOperator_def, hd, zero_apply,
      sub_zero, hC t ht, stripDiagonalEndMode_eigen, map_smul]; rfl
  have hPlanes : (fun b (_ : ℝ) ↦ (P b).map e.toLinearMap) =
      scalarStripDiagonalPlanes (fun i ↦ BoundedContinuousFunction.const ℝ (θ i)) := by
    funext b s
    cases b
    · exact hL
    · rw [hU, ← stripRealProduct_map_diagonalAngle
        (fun i ↦ BoundedContinuousFunction.const ℝ (θ i)) s]; rfl
  have hProp := stripConstantPrincipal_properties_of_constantFibreEquiv e
    (stripEuclideanPrincipal (n + 1)) scalarStripDiagonalPrincipal hE δ (fun b _ ↦ P b) 4
  apply hProp.2.2.mpr
  rw [hPlanes]
  exact isInvertible_scalarStripDiagonal_const_of_weight_gap θ hδ hMode

end JainFirst.Pairwise.NativeBaseStage

/-- info: 'JainFirst.Pairwise.NativeBaseStage.exists_normalizedEnd_modeCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.exists_normalizedEnd_modeCoordinates

/-- info: 'JainFirst.Pairwise.NativeBaseStage.normalizedEnd_isInvertible_of_recordedGap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStage.normalizedEnd_isInvertible_of_recordedGap
