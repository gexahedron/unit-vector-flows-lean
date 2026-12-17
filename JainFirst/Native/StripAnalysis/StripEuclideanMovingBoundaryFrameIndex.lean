module

public import JainFirst.Native.StripAnalysis.StripFrozenBoundaryComplexGauge
public import JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripEuclideanProductCoordinates
public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripPlaneProjection
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
import all JainFirst.Native.StripAnalysis.StripProjectedEndFrame
public import JainFirst.Native.StripAnalysis.StripCommonPlanePairIndex
import all JainFirst.Native.StripAnalysis.StripUnitaryPairIndex

/-!
# Actual frame operators for moving Lagrangian boundaries

Freezing the limiting planes and choosing unitary boundary frames preserves the
integer index of the completed operator. The witnesses below retain the actual
complex gauge and the exact boundary-plane identities; no index comparison is
included among the geometric hypotheses.
-/

public noncomputable section

open Complex Filter Function Matrix Matrix.UnitaryGroup Module Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local notation "Mat" n:max => Matrix (Fin n) (Fin n) ℂ
local notation "Pt" => ℝ × ℝ
local notation "tail" d:max => ite (d = true) (atTop : Filter ℝ) atBot
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- A unitary frame of the actual Euclidean boundary planes gives the literal
product-coordinate operator on the same weight, with the same integer index. -/
theorem stripUnitaryPairOperator_properties_of_boundaryFrames {n : ℕ}
    (P : Bool → ℝ → Submodule ℝ (H (n + 1))) (A : Bool → ℝ → U (n + 1))
    (hAP : ∀ b s, (A b s : Mat (n + 1)).realImage = P b s) (δ : ℝ) :
    ((stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).IsFredholm ↔
      (stripUnitaryPairOperator A δ).IsFredholm) ∧
    (stripUnitaryPairOperator A δ).index =
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).index ∧
    ((stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).IsInvertible ↔
      (stripUnitaryPairOperator A δ).IsInvertible) := by
  let e := stripEuclideanProductEquiv (n + 1)
  have h := stripConstantPrincipal_properties_of_constantFibreEquiv e
    (stripEuclideanPrincipal (n + 1)) scalarStripDiagonalPrincipal
    (stripEuclideanProductEquiv_intertwines (n + 1)) δ P 4
  have hP : (fun b s ↦ (P b s).map e.toLinearMap) = stripUnitaryPairPlanes A := by
    funext b s
    rw [← hAP b s]
    exact stripEuclideanProductEquiv_map_realImage (A b s : Mat (n + 1))
  rw [hP] at h
  exact h

/-- The two genuine transverse endpoint planes remain transverse after the
lower unitary frame is normalized to the real coordinate plane. -/
theorem stripUnitaryPair_end_transverse_of_boundaryFrames {n : ℕ}
    (Q : Bool → Submodule ℝ (H (n + 1))) (W : Bool → U (n + 1))
    (hWQ : ∀ b, (W b : Mat (n + 1)).realImage = Q b)
    (hTrans : Disjoint (Q false) (Q true)) :
    Disjoint (realSubspace (Fin (n + 1)))
      (((W false)⁻¹ * W true : U (n + 1)) : Mat (n + 1)).realImage := by
  let e := stripEuclideanProductEquiv (n + 1)
  let U₀ := W false
  let U₁ := W true
  have hTrans0 : Disjoint ((Q false).map e.toLinearMap) ((Q true).map e.toLinearMap) :=
    Submodule.disjoint_map e.injective hTrans
  have hW (b : Bool) : (Q b).map e.toLinearMap =
      (stripRealProduct (n + 1)).map (stripMatrixOperator (W b : Mat (n + 1))).toLinearMap := by
    rw [← hWQ b]
    exact stripEuclideanProductEquiv_map_realImage (W b : Mat (n + 1))
  rw [hW false, hW true] at hTrans0
  obtain ⟨g, hg⟩ := stripMatrixOperator_isInvertible ((U₀⁻¹ : U (n + 1)) : Mat (n + 1))
    (UnitaryGroup.det_isUnit U₀⁻¹).ne_zero
  have hi : Injective (stripMatrixOperator ((U₀⁻¹ : U (n + 1)) : Mat (n + 1))) := by
    rw [← hg]
    exact g.injective
  let L := (stripMatrixOperator ((U₀⁻¹ : U (n + 1)) : Mat (n + 1))).toLinearMap
  let p := stripRealProduct (n + 1)
  have hTrans1 : Disjoint
      ((p.map (stripMatrixOperator (W false : Mat (n + 1))).toLinearMap).map L)
      ((p.map (stripMatrixOperator (W true : Mat (n + 1))).toLinearMap).map L) :=
    Submodule.disjoint_map hi hTrans0
  unfold L p at hTrans1
  rw [← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul,
    ← Submodule.map_comp, ← ContinuousLinearMap.toLinearMap_comp, ← stripMatrixOperator_mul] at hTrans1
  change Disjoint ((stripRealProduct (n + 1)).map
    (stripMatrixOperator (((U₀⁻¹ * U₀ : U (n + 1))) : Mat (n + 1))).toLinearMap)
    ((stripRealProduct (n + 1)).map
      (stripMatrixOperator (((U₀⁻¹ * U₁ : U (n + 1))) : Mat (n + 1))).toLinearMap) at hTrans1
  rw [inv_mul_cancel, UnitaryGroup.one_val, stripMatrixOperator_one,
    show (ContinuousLinearMap.id ℝ (Fin (n + 1) → ℂ)).toLinearMap = LinearMap.id from rfl,
    Submodule.map_id] at hTrans1
  exact disjoint_realImage_of_disjoint_stripProduct _ hTrans1

/-- Freeze a moving Lagrangian boundary and choose smooth unitary frames while
retaining the actual operator's Fredholm property and integer index. The
freezing gauge converges to the identity on both boundary edges. -/
theorem exists_stripEuclidean_movingBoundary_frame_index {n : ℕ}
    (σ : SymplecticForm (H (n + 1)))
    (hσ : ∀ x y, (inner ℂ x y).im = σ x y)
    (hCompat : σ.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (P : Bool → ℝ → Submodule ℝ (H (n + 1)))
    (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
    (hLag : ∀ b s, σ.IsLagrangian (P b s))
    (hQLag : ∀ d b, σ.IsLagrangian (Q d b))
    (hProj : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    {κ : ℝ} (hκ : 0 < κ)
    (hC1 : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hFred : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).IsFredholm) :
    ∃ (A : Pt → H (n + 1) →L[ℝ] H (n + 1))
      (U₁ : Bool → ℝ → U (n + 1)) (W : Bool → Bool → U (n + 1)) (R N : ℝ),
      0 < R ∧ 0 ≤ N ∧ ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
      (∀ z x, A z (Complex.I • x) = Complex.I • A z x) ∧
      (∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ N * Real.exp (-κ * |s|)) ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (U₁ b s : Mat (n + 1)))) ∧
      (∀ b s, (U₁ b s : Mat (n + 1)).realImage =
        (P b s).map (A (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b d, (W b d : Mat (n + 1)).realImage = Q d b) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → U₁ b s = W b d) ∧
      (stripUnitaryPairOperator U₁ δ).IsFredholm ∧
      (stripUnitaryPairOperator U₁ δ).index =
        (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).index := by
  classical
  let E := H (n + 1)
  let J := AlmostComplexStructure.ofComplexModule E
  have hM (v w : E) : ⟪v, w⟫ = σ v (J w) := by
    change (inner ℂ v w).re = σ v (J w)
    rw [← hσ, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right, Complex.mul_im]
    simp
  obtain ⟨P₁, A, r, hr, hA, hInvA, hAJ, hPlane, hPLag, hEnd, hFred₁, hI, N, hN, hNear⟩ :=
    exists_fredholm_stripFrozenBoundary_index_with_complexGauge hCompat hM P Q hLag hQLag hProj
      hκ hC1 δ hδ hFred
  have hDim : finrank ℝ E = 2 * (n + 1) := by
    rw [finrank_real_eq_two_mul_finrank_complex]
    simp [E]
  have hPR (b : Bool) (s : ℝ) : finrank ℝ (P₁ b s) = n + 1 := by
    have h := (hPLag b s).two_mul_finrank
    change 2 * finrank ℝ (P₁ b s) = finrank ℝ E at h
    omega
  have hIso (b : Bool) (s : ℝ) (x : E) (hx : x ∈ P₁ b s) (y : E) (hy : y ∈ P₁ b s) :
      (inner ℂ x y).im = 0 :=
    (hσ x y).trans (SymplecticForm.isIsotropic_iff.mp (hPLag b s).isIsotropic x hx y hy)
  let basis := finBasis ℝ E
  have hProj₁ (b : Bool) : ContDiff ℝ ∞ (fun s ↦ (P₁ b s).starProjection) := by
    let x (s : ℝ) (i : Fin (finrank ℝ E)) : E :=
      A (s, if b then 1 else 0) ((P b s).starProjection (basis i))
    have hAs : ContDiff ℝ ∞ (fun s : ℝ ↦ A (s, if b then 1 else 0)) :=
      hA.comp (contDiff_id.prodMk contDiff_const)
    have hx (i : Fin (finrank ℝ E)) : ContDiff ℝ ∞ (fun s ↦ x s i) :=
      hAs.clm_apply ((hProj b).clm_apply contDiff_const)
    have hSpan (s : ℝ) : Submodule.span ℝ (range (x s)) = P₁ b s := by
      rw [hPlane b s]
      let M := (A (s, if b then 1 else 0)).toLinearMap ∘ₗ (P b s).starProjection.toLinearMap
      change Submodule.span ℝ (range (M ∘ basis)) = _
      rw [range_comp, ← Submodule.map_span, basis.span_eq, Submodule.map_top, LinearMap.range_comp,
        show (P b s).starProjection.toLinearMap.range = P b s from (P b s).range_starProjection]
    exact contDiff_starProjection_of_spanning (P₁ b) (hPR b) x hx hSpan
  have hT (b d : Bool) : ∀ᶠ s in stripAxisTail d, P₁ b s = Q d b := by
    cases d
    · exact (eventually_le_atBot (-r)).mono fun s hs ↦ hEnd b false s hs
    · exact (eventually_ge_atTop r).mono fun s hs ↦ hEnd b true s hs
  obtain ⟨U₁, W, R, hR, hUs, hUP, hW, hUW⟩ :=
    exists_stripUnitaryFrames_of_plateau P₁ Q hProj₁ hPR hIso hT
  have hF := stripUnitaryPairOperator_properties_of_boundaryFrames P₁ U₁ hUP δ
  have hComplex (z : Pt) (x : H (n + 1)) : A z (Complex.I • x) = Complex.I • A z x := by
    have h := hAJ z x
    change A z (J x) = J (A z x) at h
    simpa only [J, AlmostComplexStructure.ofComplexModule_apply] using h
  exact ⟨A, U₁, W, R, N, hR, hN, hA, hInvA, hComplex, hNear, hUs,
    fun b s ↦ (hUP b s).trans (hPlane b s), hW, hUW, hF.1.mp hFred₁, hF.2.1.trans hI⟩

end JainFirst.Native.StripAnalysis
