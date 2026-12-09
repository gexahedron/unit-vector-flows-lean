module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Gluing.Final
public import JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
public import JainFirst.Native.StripAnalysis.StripFrozenBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripPlaneProjection
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripAxisCompactification
public import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
public import JainFirst.Native.StripAnalysis.StripProjectorLimit
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialProjectionEnd
public import JainFirst.Floer.StripEndTopology
public import JainFirst.Unconditional.Polygon.Orbit.SpatialIndex
import all JainFirst.Native.StripAnalysis.StripUnitaryPairIndex
import all JainFirst.Native.StripAnalysis.StripMatrixGaugeIndex
import all JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Native.StripAnalysis.StripProjectedEndFrame
import all JainFirst.Unconditional.Polygon.Caps.Degree.Interface
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficientDomain
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import Mathlib.Tactic.Group

/-! Exact strip excision and the geometry of the weighted boundary comparison. -/

public noncomputable section

open Complex Filter Function Manifold Matrix Matrix.UnitaryGroup Module Set TauCeti
open scoped ContDiff ENNReal Manifold Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace JainFirst.Unconditional.Polygon.Index

open Floer Floer.V4 NativeInterface NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice Native.StripAnalysis
  Native.Slice.Block Caps Caps.Degree DiscSobolev
open AffineEndRadiiCaps

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 1800

local notation "Vec" n:max => (Fin n → ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "J" n:max => (AlmostComplexStructure.ofComplexModule (Vec n))
local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "JH" n:max => (AlmostComplexStructure.ofComplexModule (H n))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] JainFirst.Native.StripAnalysis.complexEuclideanRealInnerProduct

private theorem unitary_plane_map {n : ℕ} (a b : U n) :
    ((stripRealProduct n).map (stripMatrixOperator (b : Mat n)).toLinearMap).map
      (stripMatrixOperator (a : Mat n)).toLinearMap =
        (stripRealProduct n).map (stripMatrixOperator ((a * b : U n) : Mat n)).toLinearMap := by
  rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp,
    ← stripMatrixOperator_mul, UnitaryGroup.mul_val]

/-- Compress the two plateau boundary frames by the same positive change of
strip parameter. The complex gauge realizes the comparison on the weighted
completions and equals the identity on both ends. -/
theorem index_stripUnitaryPair_of_dilation {n : ℕ} (A : Bool → ℝ → U n)
    (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat n)))
    (W : Bool → Bool → U n) {R δ r : ℝ} (hRr : R ≤ r) (hr : 1 ≤ r)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hδ : 0 ≤ δ)
    (hD : (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4).IsFredholm) :
    let P := stripUnitaryPairPlanes (fun b s ↦ A b (r * s))
    (stripConstantPrincipal scalarStripDiagonalPrincipal δ P 4).IsFredholm ∧
      (stripConstantPrincipal scalarStripDiagonalPrincipal δ P 4).index =
        (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4).index := by
  intro P
  let χ := Real.smoothTransition
  let rate (t : ℝ) := 1 + (r - 1) * χ t
  have hrate (t : ℝ) : 1 ≤ rate t := by
    change 1 ≤ 1 + (r - 1) * Real.smoothTransition t
    linarith [mul_nonneg (sub_nonneg.mpr hr) (Real.smoothTransition.nonneg t)]
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
  have hsmooth : ContDiff ℝ ∞ rate := contDiff_const.add (contDiff_const.mul hχ)
  have hrate₀ : rate 0 = 1 := by simp [rate, χ]
  have hrate₁ : rate 1 = r := by simp [rate, χ]
  let a (b : Bool) (z : ℝ × ℝ) : U n :=
    A b (rate (if b then z.2 else 1 - z.2) * z.1) * (A b z.1)⁻¹
  have ha (b : Bool) : ContDiff ℝ ∞ (fun z ↦ (a b z : Mat n)) := by
    have h : ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ if b then z.2 else 1 - z.2) := by
      cases b
      · exact contDiff_const.sub contDiff_snd
      · exact contDiff_snd
    exact contDiff_complexMatrix_mul ((hA b).comp ((hsmooth.comp h).mul contDiff_fst))
      ((contDiff_unitaryMatrix_inv (hA b)).comp contDiff_fst)
  let m (z : ℝ × ℝ) : U n := a true z * a false z
  have hEnd (z : ℝ × ℝ) (hz : r ≤ |z.1|) : (m z : Mat n) = 1 := by
    have h (b : Bool) : a b z = 1 := by
      let k := rate (if b then z.2 else 1 - z.2)
      change A b (k * z.1) * (A b z.1)⁻¹ = 1
      have hk : 1 ≤ k := hrate _
      by_cases hz₀ : 0 ≤ z.1
      · rw [abs_of_nonneg hz₀] at hz
        have h₁ : R ≤ z.1 := hRr.trans hz
        have h₂ : R ≤ k * z.1 := h₁.trans (le_mul_of_one_le_left hz₀ hk)
        rw [hTail b true _ h₂, hTail b true _ h₁, mul_inv_cancel]
      · have hz₀' : z.1 ≤ 0 := le_of_lt (lt_of_not_ge hz₀)
        rw [abs_of_nonpos hz₀'] at hz
        have h₁ : z.1 ≤ -R := by linarith
        have h₂ : k * z.1 ≤ -R := by
          have h₃ := mul_le_mul_of_nonpos_right hk hz₀'
          linarith
        rw [hTail b false _ h₂, hTail b false _ h₁, mul_inv_cancel]
    simp [m, h]
  have hPlane (b : Bool) (s : ℝ) :
      (stripUnitaryPairPlanes A b s).map
        (stripMatrixOperator (m (s, if b then 1 else 0) : Mat n)).toLinearMap = P b s := by
    have h0 : m (s, 0) * A false s = A false (r * s) := by
      simp [m, a, hrate₀, hrate₁, mul_assoc]
    have h1 : m (s, 1) * A true s = A true (r * s) := by
      simp [m, a, hrate₀, hrate₁, mul_assoc]
    cases b
    · simp only [Bool.false_eq_true, ite_false, P, stripUnitaryPairPlanes]
      change (((stripRealProduct n).map (stripMatrixOperator (A false s : Mat n)).toLinearMap).map
        (stripMatrixOperator (m (s, 0) : Mat n)).toLinearMap) =
          (stripRealProduct n).map (stripMatrixOperator (A false (r * s) : Mat n)).toLinearMap
      rw [unitary_plane_map, h0]
    · simp only [ite_true, P, stripUnitaryPairPlanes]
      change (((stripRealProduct n).map (stripMatrixOperator (A true s : Mat n)).toLinearMap).map
        (stripMatrixOperator (m (s, 1) : Mat n)).toLinearMap) =
          (stripRealProduct n).map (stripMatrixOperator (A true (r * s) : Mat n)).toLinearMap
      rw [unitary_plane_map, h1]
  exact (fredholm_index_stripConstantPrincipal_of_plateau_matrixGauge (stripUnitaryPairPlanes A) P δ hδ
    (fun z ↦ (m z : Mat n)) (contDiff_complexMatrix_mul (ha true) (ha false))
    (fun z ↦ (UnitaryGroup.det_isUnit (m z)).ne_zero) hEnd hPlane).1 hD

/-- Write a dilated moving boundary frame as a smooth cap-style path. Both ends
are constant on the unit plateau required by strip excision. -/
private theorem exists_bodyCapPath {n : ℕ} (Ω : SymplecticForm (Vec n))
    (A : Bool → ℝ → U n) (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat n)))
    (W : Bool → Bool → U n) {R r : ℝ} (hRr : R ≤ r) (hr : 1 ≤ r)
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hLag : ∀ b s, Ω.IsLagrangian (stripUnitaryPairPlanes A b s)) (b : Bool) :
    ∃ γ : CapPath Ω (J n) (stripUnitaryPairPlanes (fun b _ ↦ W b false) b 0)
          (stripUnitaryPairPlanes (fun b _ ↦ W b true) b 0),
      ∀ s, γ.plane s = stripUnitaryPairPlanes A b (r * s) := by
  let f (s : ℝ) : U n := A b (r * s) * (W b false)⁻¹
  have hMul : ContDiff ℝ ∞ (fun s : ℝ ↦ r * s) :=
    contDiff_const.mul contDiff_id
  have hf : ContDiff ℝ ∞ (fun s ↦ (f s : Mat n)) :=
    contDiff_complexMatrix_mul ((hA b).comp hMul) contDiff_const
  have he (s : ℝ) :
      (stripUnitaryPairPlanes (fun b _ ↦ W b false) b 0).map
        (stripMatrixOperator (f s : Mat n)).toLinearMap = stripUnitaryPairPlanes A b (r * s) := by
    change ((stripRealProduct n).map (stripMatrixOperator (W b false : Mat n)).toLinearMap).map
      (stripMatrixOperator (f s : Mat n)).toLinearMap = _
    rw [unitary_plane_map, show f s * W b false = A b (r * s) by simp [f, mul_assoc]]
    rfl
  have hLeft (s : ℝ) (hs : s ≤ -1) : f s = 1 := by
    have h : r * s ≤ -R := by
      have h' := mul_le_mul_of_nonneg_left hs (by linarith : 0 ≤ r)
      linarith
    simp [f, hTail b false _ h]
  have hRight (s : ℝ) (hs : 1 ≤ s) : A b (r * s) = W b true := by
    have h' : r ≤ r * s := (le_mul_of_one_le_right (by linarith : 0 ≤ r) hs)
    exact hTail b true _ (hRr.trans h')
  let γ : CapPath Ω (J n) (stripUnitaryPairPlanes (fun b _ ↦ W b false) b 0)
        (stripUnitaryPairPlanes (fun b _ ↦ W b true) b 0) :=
    { frame := fun s ↦ stripMatrixOperator (f s : Mat n)
      frameInv := fun s ↦ stripMatrixOperator (((f s)⁻¹ : U n) : Mat n)
      smooth := stripMatrixOperator.contDiff.comp hf
      smoothInv := stripMatrixOperator.contDiff.comp (contDiff_unitaryMatrix_inv hf)
      inv_frame := fun s v ↦ by
        change ((stripMatrixOperator (((f s)⁻¹ : U n) : Mat n)).comp (stripMatrixOperator (f s : Mat n))) v = v
        rw [← stripMatrixOperator_mul, ← UnitaryGroup.mul_val, inv_mul_cancel, UnitaryGroup.one_val,
          stripMatrixOperator_one, ContinuousLinearMap.id_apply]
      frame_inv := fun s v ↦ by
        change ((stripMatrixOperator (f s : Mat n)).comp (stripMatrixOperator (((f s)⁻¹ : U n) : Mat n))) v = v
        rw [← stripMatrixOperator_mul, ← UnitaryGroup.mul_val, mul_inv_cancel, UnitaryGroup.one_val,
          stripMatrixOperator_one, ContinuousLinearMap.id_apply]
      complexLinear := fun s v ↦ by
        change stripMatrixOperator (f s : Mat n) ((J n) v) =
          (J n) (stripMatrixOperator (f s : Mat n) v)
        simpa only [AlmostComplexStructure.ofComplexModule_apply] using
          stripMatrixOperator_complex (f s : Mat n) v
      left := fun s hs ↦ by rw [hLeft s hs, UnitaryGroup.one_val, stripMatrixOperator_one]
      right := fun s hs ↦ by simp only [f, hRight s hs, hRight 1 le_rfl]
      lagrangian := fun s ↦ (he s).symm ▸ hLag b (r * s)
      map_one := by
        rw [he]
        unfold stripUnitaryPairPlanes
        rw [hRight 1 le_rfl] }
  exact ⟨γ, he⟩

/-- Excision computes the unquotiented strip-body index using the actual
boundary paths, with the reverse cap on the outgoing chord. -/
theorem stripConstantPrincipal_index_eq_cappedMaslov {n m : ℕ}
    {d : Domain m} {hm : 1 ≤ m} (R₀ : AffineEndRadii d hm)
    (Ω : SymplecticForm (Vec n)) (hΩ : Ω.Compatible (J n))
    (A : Bool → ℝ → U n) (hA : ∀ b, ContDiff ℝ ∞ (fun s ↦ (A b s : Mat n)))
    (W : Bool → Bool → U n) {R δ L L' : ℝ} (hL : 3 ≤ L) (hL' : 3 ≤ L')
    (hTail : ∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → A b s = W b d)
    (hLag : ∀ b s, Ω.IsLagrangian (stripUnitaryPairPlanes A b s)) (hδ : 0 ≤ δ)
    (hD : (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4).IsFredholm) :
    let Q := fun d b ↦ stripUnitaryPairPlanes (fun b _ ↦ W b d) b 0
    ∀ (_hT : ∀ d, Disjoint (Q d false) (Q d true))
      (_hInv : ∀ d, (pairOperator (J n) (Q d false) (Q d true) δ).IsInvertible)
      (γi : CapPath Ω (J n) (Q true false) (Q true true))
      (γo : CapPath Ω (J n) (Q false true) (Q false false)),
      ∃ (r : ℝ) (σ₀ : CapPath Ω (J n) (Q false false) (Q true false))
        (σ₁ : CapPath Ω (J n) (Q false true) (Q true true))
        (Λl : TotallyRealLoop (Vec n)), 1 ≤ r ∧
        (∀ b s, zPlanes σ₀ σ₁ b s = stripUnitaryPairPlanes A b (r * s)) ∧
        (∀ z : Circle, circlePlanes Λl z = gzPlanes R₀ γi γo σ₀ σ₁ L L' z) ∧
        (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4).index +
          ((inCap R₀ γi (firstInput hm) L δ).index + (outCap R₀ γo L' δ).index) =
            (n : ℤ) + Λl.maslovIndex := by
  intro Q hT hInv γi γo
  let r := max R 1
  have hr := le_max_right R (1 : ℝ)
  have hRr := le_max_left R (1 : ℝ)
  obtain ⟨σ₀, hσ₀⟩ := exists_bodyCapPath Ω A hA W hRr hr hTail hLag false
  obtain ⟨σ₁, hσ₁⟩ := exists_bodyCapPath Ω A hA W hRr hr hTail hLag true
  have hz : ∀ b s, zPlanes σ₀ σ₁ b s = stripUnitaryPairPlanes A b (r * s) := by
    intro b s
    cases b
    · exact hσ₀ s
    · exact hσ₁ s
  have hPrincipal : capJ (J n) = scalarStripDiagonalPrincipal := by
    apply ContinuousLinearMap.ext
    intro v
    change (J n) v = scalarStripDiagonalPrincipal v
    rw [AlmostComplexStructure.ofComplexModule_apply, scalarStripDiagonalPrincipal_apply]
  have hZI : (zOperator σ₀ σ₁ δ).index =
      (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes A) 4).index := by
    have hEq : zPlanes σ₀ σ₁ = stripUnitaryPairPlanes (fun b s ↦ A b (r * s)) := by
      funext b s
      exact hz b s
    change (stripConstantPrincipal (capJ (J n)) δ (zPlanes σ₀ σ₁) 4).index = _
    rw [hPrincipal, hEq]
    exact (index_stripUnitaryPair_of_dilation A hA W hRr hr hTail hδ hD).2
  have hDim : Module.finrank ℝ (Vec n) = 2 * n := by
    rw [Module.finrank_pi_fintype]
    simp [Complex.finrank_real_complex, Nat.mul_comm]
  let e := ContinuousLinearEquiv.refl ℝ (Vec n)
  have he : ∀ v, e (capJ (J n) v) = Complex.I • e v := by
    intro v
    rw [hPrincipal]
    exact scalarStripDiagonalPrincipal_apply v
  obtain ⟨_, Λl, hΛl, hI⟩ := gzIdentity R₀ (Vec n) n hDim Ω (J n) hΩ e he
    (hT false) (hT true) σ₀ σ₁ γi γo L L' δ hL hL' hδ (hInv false) (hInv true)
  refine ⟨r, σ₀, σ₁, Λl, hr, hz, fun z ↦ ?_, ?_⟩
  · rw [hΛl]
    exact Submodule.map_id _
  · rwa [hZI] at hI

/-- The strip end correction preserves the weighted Fredholm index and supplies
unitary frames of the corrected boundaries. The edge correction is retained as
an actual small complex map, tending to the identity at the two ends. -/
theorem exists_strip_boundaryPlateau_with_index {n : ℕ}
    (Ω : SymplecticForm (H n)) (hΩ : Ω.Compatible (JH n))
    (hMetric : ∀ x y, (inner ℂ x y).im = Ω x y)
    (P : Bool → ℝ → Submodule ℝ (H n)) (Q : Bool → Bool → Submodule ℝ (H n))
    (hLag : ∀ b s, Ω.IsLagrangian (P b s))
    (hQLag : ∀ d b, Ω.IsLagrangian (Q d b))
    (hProj : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    {κ : ℝ} (hκ : 0 < κ)
    (hC1 : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in stripAxisTail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hD : (stripConstantPrincipal (stripEuclideanPrincipal n) δ P 4).IsFredholm) :
    ∃ (A : ℝ × ℝ → H n →L[ℝ] H n)
      (U₁ : Bool → ℝ → U n) (W : Bool → Bool → U n) (R : ℝ),
      0 < R ∧ ContDiff ℝ ∞ A ∧
      (∀ z v, A z ((JH n) v) = (JH n) (A z v)) ∧
      (∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ 1 / 2) ∧
      (∃ C ≥ (0 : ℝ), ∀ (b : Bool) s,
        ‖A (s, if b then 1 else 0) - 1‖ ≤ C * Real.exp (-κ * |s|)) ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (U₁ b s : Mat n))) ∧
      (∀ b s, (U₁ b s : Mat n).realImage =
        (P b s).map (A (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b d, (W b d : Mat n).realImage = Q d b) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → U₁ b s = W b d) ∧
      (∀ b s, Ω.IsLagrangian ((U₁ b s : Mat n).realImage)) ∧
      (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes U₁) 4).IsFredholm ∧
      (stripConstantPrincipal scalarStripDiagonalPrincipal δ (stripUnitaryPairPlanes U₁) 4).index =
        (stripConstantPrincipal (stripEuclideanPrincipal n) δ P 4).index := by
  have hM (v w : H n) : ⟪v, w⟫ = Ω v ((JH n) w) := by
    change (inner ℂ v w).re = Ω v ((JH n) w)
    rw [← hMetric, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right, Complex.mul_im]
    simp
  obtain ⟨P₁, A, r, hr, hA, _, hPlane, hPLag, hEnd, hFred₁, hI, hComm, hSmall, hNear⟩ :=
    exists_fredholm_stripFrozenBoundary_index_with_edge_homotopy hΩ hM P Q hLag hQLag hProj
      hκ hC1 δ hδ hD
  have hDim : finrank ℝ (H n) = 2 * n := by
    rw [finrank_real_eq_two_mul_finrank_complex]
    simp
  have hPR (b : Bool) (s : ℝ) : finrank ℝ (P₁ b s) = n := by
    have h := (hPLag b s).two_mul_finrank
    change 2 * finrank ℝ (P₁ b s) = finrank ℝ (H n) at h
    omega
  have hIso (b : Bool) (s : ℝ) (x : H n) (hx : x ∈ P₁ b s) (y : H n) (hy : y ∈ P₁ b s) :
      (inner ℂ x y).im = 0 :=
    (hMetric x y).trans (SymplecticForm.isIsotropic_iff.mp (hPLag b s).isIsotropic x hx y hy)
  let basis := finBasis ℝ (H n)
  have hProj₁ (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection) := by
    let x (s : ℝ) (i : Fin (finrank ℝ (H n))) : H n :=
      A (s, if b then 1 else 0) ((P b s).starProjection (basis i))
    have hAs : ContDiff ℝ ∞ (fun s : ℝ ↦ A (s, if b then 1 else 0)) :=
      hA.comp (contDiff_id.prodMk contDiff_const)
    have hx (i : Fin (finrank ℝ (H n))) : ContDiff ℝ ∞ (fun s ↦ x s i) :=
      hAs.clm_apply ((hProj b).clm_apply contDiff_const)
    have hSpan (s : ℝ) : Submodule.span ℝ (range (x s)) = P₁ b s := by
      rw [hPlane b s]
      let K := (A (s, if b then 1 else 0)).toLinearMap ∘ₗ (P b s).starProjection.toLinearMap
      change Submodule.span ℝ (range (K ∘ basis)) = _
      rw [range_comp, ← Submodule.map_span, basis.span_eq, Submodule.map_top, LinearMap.range_comp,
        show (P b s).starProjection.toLinearMap.range = P b s from (P b s).range_starProjection]
    exact contDiff_starProjection_of_spanning (P₁ b) (hPR b) x hx hSpan
  have hT (b d : Bool) : ∀ᶠ s in stripAxisTail d, P₁ b s = Q d b := by
    cases d
    · exact (eventually_le_atBot (-r)).mono fun s hs ↦ hEnd b false s hs
    · exact (eventually_ge_atTop r).mono fun s hs ↦ hEnd b true s hs
  obtain ⟨U₁, W, R, hR, hUs, hUP, hW, hUW⟩ := exists_stripUnitaryFrames_of_plateau P₁ Q hProj₁ hPR hIso hT
  let e := stripEuclideanProductEquiv n
  have hF := stripConstantPrincipal_properties_of_constantFibreEquiv e (stripEuclideanPrincipal n)
    scalarStripDiagonalPrincipal (stripEuclideanProductEquiv_intertwines n) δ P₁ 4
  have hP' : (fun b s ↦ (P₁ b s).map e.toLinearMap) = stripUnitaryPairPlanes U₁ := by
    funext b s
    rw [← hUP b s]
    exact stripEuclideanProductEquiv_map_realImage (U₁ b s : Mat n)
  rw [hP'] at hF
  exact ⟨A, U₁, W, R, hR, hA, hComm, hSmall, hNear, hUs,
    fun b s ↦ (hUP b s).trans (hPlane b s), hW, hUW,
    fun b s ↦ (hUP b s).symm ▸ hPLag b s, hF.1.mp hFred₁, hF.2.1.trans hI⟩

/-- The two small complex corrections on the actual strip edges extend to one
continuous complex gauge across the compact square, equal to the identity on the chord edges. -/
theorem exists_stripCompactEdgeGauge {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (J₁ : V →L[ℝ] V) (A : ℝ × ℝ → V →L[ℝ] V) (hA : Continuous A)
    (hComm : ∀ z v, A z (J₁ v) = J₁ (A z v))
    (hSmall : ∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ 1 / 2)
    {κ N : ℝ} (hκ : 0 < κ)
    (hNear : ∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ N * Real.exp (-κ * |s|)) :
    ∃ B : C(ChordInterval × ChordInterval, V →L[ℝ] V),
      (∀ s (b : Bool), B (stripParameter s, if b then chordFinish else chordStart) =
        A (s, if b then 1 else 0)) ∧
      (∀ t, B (chordStart, t) = 1 ∧ B (chordFinish, t) = 1) ∧
      (∀ z v, B z (J₁ v) = J₁ (B z v)) ∧ (∀ z, (B z).IsInvertible) := by
  let f (b : Bool) (s : ℝ) := A (s, if b then 1 else 0)
  have hLim (b d : Bool) : Tendsto (f b) (stripAxisTail d) (𝓝 1) := by
    have habs : Tendsto (fun s : ℝ ↦ |s|) (stripAxisTail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ := (Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul N
    rw [mul_zero] at hρ
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hρ.eventually (Iio_mem_nhds hε)] with s hs
    rw [dist_eq_norm]
    exact (hNear b s).trans_lt hs
  choose L hL hL₀ hL₁ using fun b : Bool ↦ exists_stripAxisCompactification
    (f := f b) (hA.comp (continuous_id.prodMk continuous_const)) (hLim b false) (hLim b true)
  have hLn (b : Bool) (t : ChordInterval) : ‖L b t - 1‖ ≤ 1 / 2 := by
    obtain ⟨r, rfl⟩ := stripParameterHomeomorph.surjective t
    induction r using EReal.rec with
    | bot => rw [stripParameterHomeomorph_bot, hL₀ b]; norm_num
    | coe s =>
      rw [stripParameterHomeomorph_coe, hL]
      exact hSmall b s
    | top => rw [stripParameterHomeomorph_top, hL₁ b]; norm_num
  have hLC (b : Bool) (t : ChordInterval) (v : V) : L b t (J₁ v) = J₁ (L b t v) := by
    obtain ⟨r, rfl⟩ := stripParameterHomeomorph.surjective t
    induction r using EReal.rec with
    | bot => rw [stripParameterHomeomorph_bot, hL₀ b]; rfl
    | coe s =>
      rw [stripParameterHomeomorph_coe, hL]
      exact hComm _ _
    | top => rw [stripParameterHomeomorph_top, hL₁ b]; rfl
  let B₀ (q : ChordInterval × ChordInterval) : V →L[ℝ] V :=
    1 + (1 - (q.2 : ℝ)) • (L false q.1 - 1) + (q.2 : ℝ) • (L true q.1 - 1)
  have ht : Continuous (fun q : ChordInterval × ChordInterval ↦ (q.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  let B : C(ChordInterval × ChordInterval, V →L[ℝ] V) :=
    ⟨B₀, (continuous_const.add ((continuous_const.sub ht).smul
      (((L false).continuous.comp continuous_fst).sub continuous_const))).add
        (ht.smul (((L true).continuous.comp continuous_fst).sub continuous_const))⟩
  refine ⟨B, ?_, ?_, ?_, ?_⟩
  · intro s b
    change B₀ (stripParameter s, if b then chordFinish else chordStart) = f b s
    cases b <;> simp [B₀, chordStart, chordFinish, hL]
  · intro t
    change B₀ (chordStart, t) = 1 ∧ B₀ (chordFinish, t) = 1
    dsimp only [B₀]
    rw [hL₀ false, hL₀ true, hL₁ false, hL₁ true]
    simp
  · intro q v
    change B₀ q (J₁ v) = J₁ (B₀ q v)
    simp [B₀, hLC]
  · intro q
    have hNear : ‖B q - 1‖ ≤ 1 / 2 := by
      have hEq : B q - 1 = (1 - (q.2 : ℝ)) • (L false q.1 - 1) +
          (q.2 : ℝ) • (L true q.1 - 1) := by
        change B₀ q - 1 = _
        dsimp only [B₀]
        abel
      rw [hEq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr q.2.property.2), abs_of_nonneg q.2.property.1]
      calc
        _ ≤ (1 - (q.2 : ℝ)) * (1 / 2) + (q.2 : ℝ) * (1 / 2) := add_le_add
          (mul_le_mul_of_nonneg_left (hLn false q.1) (sub_nonneg.mpr q.2.property.2))
          (mul_le_mul_of_nonneg_left (hLn true q.1) q.2.property.1)
        _ = _ := by ring
    let T : V →L[ℝ] V := 1
    have hI : T.IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ V, rfl⟩
    have hIn : T.inverse = T := ContinuousLinearMap.inverse_equiv (ContinuousLinearEquiv.refl ℝ V)
    have hInvNorm : ‖T.inverse‖ ≤ 1 := by rw [hIn]; exact ContinuousLinearMap.norm_id_le
    exact hI.of_mul_norm_sub_lt hInvNorm
      (by change 1 * ‖B q - 1‖ < 1; rw [one_mul]; exact hNear.trans_lt (by norm_num))


section ActualStrip

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Xₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "ωₛ" => sphereProductForm (Dart E)
local notation "Jₛ" => potentialProductStructure (Dart E)
local notation "L" X:max => V2.decoratedLabels G X
local notation "pair₀" => roundGraphHeightPairData G φ
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)
local notation "rankₛ" => Fintype.card (Dart E)

/-- Euclidean coordinates at the same weight as the actual rounded strip.
The cap end comparison records the literal compactified frame differential. -/
theorem exists_roundGraphStrip_endProjectors {δ : ℝ} (hW : HeightWeightFacts G φ δ)
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) ωₛ)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (X Y : Option V2.Label)
    (input output : HamiltonianChord (pair X Y) (L X) (L Y))
    (u : Strip (pair X Y) input output) :
    let u₀ := HeightGraphStripMap.ofStrip G X Y u
    let w := heightGraphStripStraightenedMap G X Y φ u₀
    ∀ (T : StripProductTransport w)
      (_ : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix),
      ∃ (e : Fibre ≃L[ℝ] H rankₛ)
        (ψ : Bool → PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) Xₛ Fibre ∞)
        (hψ : ∀ d, (if d then input else output).val chordStart ∈ (ψ d).source)
        (c : Bool → StripTransverseModel Fibre) (κ : ℝ),
        ∃ (hEnd : ∀ (d : Bool) t, w (edge d, t) = (if d then input else output).val chordStart),
          let Ω := (StripProductTransport.modelSymplecticForm w).transport e.toLinearEquiv
          let C := fun d ↦ (roundGraphRotationChartEquiv G φ u₀ T (ψ d)
            (edge d, stripTransportMidpoint) ((hEnd d stripTransportMidpoint).symm ▸ hψ d)).symm.trans e
          let P := fun b s ↦ (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
          let Q := fun d b ↦ ((c d).planes b 0).map (C d).toLinearMap
          (∀ v, e (StripProductTransport.modelStructure (u := w) v) =
            stripEuclideanPrincipal rankₛ (e v)) ∧
          Ω.Compatible (JH rankₛ) ∧ (∀ v w, (inner ℂ v w).im = Ω v w) ∧
          (∀ d, (ψ d) ((if d then input else output).val chordStart) = 0) ∧
          (∀ d, (ψ d).toOpenPartialHomeomorph.IsImage (L X) (c d).lowerPlane) ∧
          (∀ d, (ψ d).toOpenPartialHomeomorph.IsImage (chordFlow (pair₀ X Y) 0 1 ⁻¹' (L Y)) (c d).upperPlane) ∧
          (∀ d, (Jₛ).chartPushforward (ψ d).toOpenPartialHomeomorph 0 = (c d).principal 0) ∧
          (∀ d v, C d ((c d).principal 0 v) = stripEuclideanPrincipal rankₛ (C d v)) ∧
          (∀ b s, Ω.IsLagrangian (P b s)) ∧ (∀ d b, Ω.IsLagrangian (Q d b)) ∧
          (∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection)) ∧
          (∀ d, Disjoint (Q d false) (Q d true)) ∧
          (∀ d, (pairOperator (JH rankₛ) (Q d false) (Q d true) δ).IsInvertible) ∧
          0 < κ ∧ ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in stripAxisTail d,
            ‖(P b s).starProjection - (Q d b).starProjection‖ +
              ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|) := by
  intro u₀ w T hCert
  obtain ⟨γ, hγ, hRef⟩ := hW.2.2.2.2.2.2.1 pair hH hRound
  choose ψ hψ c hZero hEnd hLower hUpper hCentre hInv hProfile using
    fun d ↦ hRef X Y input output u d
  let κ := γ / 2
  have hκ : 0 < κ := half_pos hγ
  have hκγ : κ < γ := half_lt_self hγ
  let I := roundGraphSpatialReferenceComplex G φ u₀ T
  let Ω₀ := StripProductTransport.modelSymplecticForm w
  have hComp : Ω₀.Compatible I := roundGraphSpatialReferenceComplex_compatible G φ u₀ T
  have hJ : I.toLinearMap.toContinuousLinearMap = StripProductTransport.modelStructure (u := w) :=
    roundGraphSpatialReferenceComplex_matrix G φ u₀ T
  have hDim : finrank ℝ Fibre = 2 * rankₛ := by
    rw [Module.finrank_pi_fintype]
    simp [Nat.mul_comm]
  obtain ⟨e, hEi, hEω⟩ := exists_compatible_euclidean_complex_equiv hComp hDim
  let Ω := Ω₀.transport e.toLinearEquiv
  let J₁ := stripEuclideanPrincipal rankₛ
  have hE (v : Fibre) : e (StripProductTransport.modelStructure (u := w) v) = J₁ (e v) := by
    rw [← hJ]
    change e (I v) = (JH rankₛ) (e v)
    simpa only [AlmostComplexStructure.ofComplexModule_apply] using hEi v
  have hI₁ : I.transport e.toLinearEquiv = JH rankₛ := by
    apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
    apply ContinuousLinearMap.ext
    intro x
    change (I.transport e.toLinearEquiv) x = (JH rankₛ) x
    rw [AlmostComplexStructure.transport_apply]
    change e (I (e.symm x)) = (JH rankₛ) x
    rw [AlmostComplexStructure.ofComplexModule_apply, hEi, e.apply_symm_apply]
  have hΩ : Ω.Compatible (JH rankₛ) := by
    rw [← hI₁]
    exact hComp.transport e.toLinearEquiv
  have hMetric (x y : H rankₛ) : (inner ℂ x y).im = Ω x y := by
    rw [show Ω x y = Ω₀ (e.symm x) (e.symm y) from SymplecticForm.transport_apply _ _ _ _,
      ← hEω, e.apply_symm_apply, e.apply_symm_apply]
  let K (d : Bool) := roundGraphRotationChartEquiv G φ u₀ T (ψ d)
    (edge d, stripTransportMidpoint) ((hEnd d stripTransportMidpoint).symm ▸ hψ d)
  let C (d : Bool) := (K d).symm.trans e
  let P := fun b s ↦ (roundGraphSpatialPlanes G φ u₀ T b s).map e.toLinearMap
  let Q := fun d b ↦ ((c d).planes b 0).map (C d).toLinearMap
  have hC (d : Bool) (x : Fibre) : C d ((c d).principal 0 x) = J₁ (C d x) := by
    have hzero : (ψ d) (w (edge d, stripTransportMidpoint)) = 0 := by
      rw [hEnd d, hZero d]
    have h := roundGraphRotationChartEquiv_center_intertwines G φ u₀ T (ψ d)
      (edge d, stripTransportMidpoint) ((hEnd d stripTransportMidpoint).symm ▸ hψ d)
      hzero (c d) (hCentre d) ((K d).symm x)
    change K d (StripProductTransport.modelStructure (u := w) ((K d).symm x)) =
      (c d).principal 0 (K d ((K d).symm x)) at h
    rw [ContinuousLinearEquiv.apply_symm_apply] at h
    have he : (K d).symm ((c d).principal 0 x) =
        StripProductTransport.modelStructure (u := w) ((K d).symm x) := by
      rw [← h, ContinuousLinearEquiv.symm_apply_apply]
    change e ((K d).symm ((c d).principal 0 x)) = J₁ (e ((K d).symm x))
    rw [he, hE]
  have hLag (b : Bool) (s : ℝ) : Ω.IsLagrangian (P b s) :=
    (roundGraphSpatialPlanes_isLagrangian G φ u₀ T b s).map_transport
  have hRank (b : Bool) (s : ℝ) : finrank ℝ (P b s) = rankₛ := by
    have h := (hLag b s).two_mul_finrank
    rw [← e.toLinearEquiv.finrank_eq, hDim] at h
    omega
  have hProj (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection) := by
    obtain ⟨k, f, hfs, hf⟩ := exists_roundGraphSpatialTraceSpan G φ u₀ T b
    refine contDiff_starProjection_of_spanning (P b) (hRank b)
      (fun s i ↦ e (f i s)) (fun i ↦ e.contDiff.comp (hfs i)) ?_
    intro s
    change Submodule.span ℝ (range (e ∘ fun i ↦ f i s)) = _
    rw [range_comp]
    change Submodule.span ℝ (e.toLinearMap '' range (fun i ↦ f i s)) = _
    rw [← Submodule.map_span, hf s]
  have hC1 (b d : Bool) : ∃ B ≥ (0 : ℝ), ∀ᶠ s in stripAxisTail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|) := by
    have habs : Tendsto (fun s : ℝ ↦ |s|) (stripAxisTail d) atTop := by
      cases d
      · exact tendsto_abs_atBot_atTop
      · exact tendsto_abs_atTop_atTop
    have hρ : Tendsto (fun s : ℝ ↦ Real.exp (-κ * |s|)) (stripAxisTail d) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (habs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))
    obtain ⟨B, hB, hBtail⟩ := hProfile d κ hκ hκγ
    obtain ⟨N, hN, hNtail⟩ :=
      (exists_roundGraphSpatial_projection_end_C1 G φ u₀ T e (ψ d) hCert d (hEnd d) (hψ d)
        (hZero d) (c d) (hLower d) (hUpper d) (hCentre d) hρ
        (Eventually.of_forall fun s ↦ Real.exp_nonneg (-κ * |s|)) hB hBtail b
        ((hEnd d stripTransportMidpoint).symm ▸ hψ d)).estimate
    exact ⟨N, hN.le, hNtail⟩
  have hQLag (d b : Bool) : Ω.IsLagrangian (Q d b) := by
    have hQR := (Submodule.equivMapOfInjective (C d).toLinearMap (C d).injective ((c d).planes b 0)).finrank_eq
    have hDimQ : 2 * finrank ℝ (Q d b) = finrank ℝ (H rankₛ) := by
      change 2 * finrank ℝ (((c d).planes b 0).map (C d).toLinearMap) = finrank ℝ (H rankₛ)
      rw [← hQR, ← (C d).toLinearEquiv.finrank_eq]
      cases b
      · exact (c d).lowerLagrangian.two_mul_finrank
      · exact (c d).upperLagrangian.two_mul_finrank
    have hLim : Tendsto (fun s ↦ (P b s).starProjection) (stripAxisTail d) (𝓝 (Q d b).starProjection) := by
      obtain ⟨N, _, hN⟩ := hC1 b d
      have hs : Tendsto (fun s : ℝ ↦ |s|) (stripAxisTail d) atTop := by
        cases d
        · exact tendsto_abs_atBot_atTop
        · exact tendsto_abs_atTop_atTop
      have hρ := (Real.tendsto_exp_atBot.comp (hs.const_mul_atTop_of_neg (neg_lt_zero.mpr hκ))).const_mul N
      rw [mul_zero] at hρ
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [hN, hρ.eventually (Iio_mem_nhds hε)] with s h₁ h₂
      rw [dist_eq_norm]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans h₁).trans_lt h₂
    cases d
    · exact isLagrangian_of_starProjection_tendsto Ω (P b) (Q false b) hDimQ (ℓ := atBot)
        (Eventually.of_forall fun s ↦ hLag b s) hLim
    · exact isLagrangian_of_starProjection_tendsto Ω (P b) (Q true b) hDimQ (ℓ := atTop)
        (Eventually.of_forall fun s ↦ hLag b s) hLim
  have hTrans (d : Bool) : Disjoint (Q d false) (Q d true) :=
    Submodule.disjoint_map (C d).injective (c d).transverse
  have hInvQ (d : Bool) : (pairOperator (JH rankₛ) (Q d false) (Q d true) δ).IsInvertible := by
    have h := (stripConstantPrincipal_properties_of_constantFibreEquiv (C d)
      ((c d).principal 0) J₁ (hC d) δ (c d).planes 4).2.2.mp (hInv d)
    have hEq : (fun b s ↦ ((c d).planes b s).map (C d).toLinearMap) =
        (fun b _ ↦ if b then Q d true else Q d false) := by
      funext b s
      cases b <;> rfl
    rwa [hEq] at h
  exact ⟨e, ψ, hψ, c, κ, hEnd, hE, hΩ, hMetric, hZero, hLower, hUpper, hCentre,
    hC, hLag, hQLag, hProj, hTrans, hInvQ, hκ, hC1⟩

end ActualStrip

end JainFirst.Unconditional.Polygon.Index
