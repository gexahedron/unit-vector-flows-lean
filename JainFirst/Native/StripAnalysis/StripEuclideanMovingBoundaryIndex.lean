module

public import JainFirst.Native.StripAnalysis.StripEuclideanPlateauIndex
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripFrozenBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripPlaneProjection
public import JainFirst.Native.StripAnalysis.StripProjectorLimit
import all JainFirst.Native.StripAnalysis.StripProjectedEndFrame

/-! An actual Lagrangian boundary field with exponential endpoint jets has the diagonal index and the two physical end signs. -/

public noncomputable section

open Complex Filter Function Matrix Module Set TauCeti
open scoped ContDiff ENNReal Matrix.Norms.Elementwise RealInnerProductSpace Topology

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5600000

local notation "H" n:max => (EuclideanSpace ℂ (Fin n))
local notation "U" n:max => (Matrix.unitaryGroup (Fin n) ℂ)
local notation "Mat" n:max => (Matrix (Fin n) (Fin n) ℂ)
local notation "Pt" => (ℝ × ℝ)
local notation "tail" d:max => ((ite (d = true) (atTop : Filter ℝ) atBot))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- On the native completed operator, genuine projector decay can be cut off by
a complex gauge tending to the identity. The two resulting constant end frames
give both the finite modal index and its oriented determinant parity. -/
theorem exists_index_stripEuclidean_of_movingBoundary {n : ℕ}
    (σ : SymplecticForm (H (n + 1)))
    (hσ : ∀ x y, (inner ℂ x y).im = σ x y)
    (hCompat : σ.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))))
    (P : Bool → ℝ → Submodule ℝ (H (n + 1))) (Q : Bool → Bool → Submodule ℝ (H (n + 1)))
    (hLag : ∀ b s, σ.IsLagrangian (P b s))
    (hQLag : ∀ d b, σ.IsLagrangian (Q d b))
    (hProj : ∀ b, ContDiff ℝ ∞ (fun s ↦ (P b s).starProjection))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    {κ : ℝ} (hκ : 0 < κ)
    (hC1 : ∀ b d, ∃ B ≥ (0 : ℝ), ∀ᶠ s in tail d,
      ‖(P b s).starProjection - (Q d b).starProjection‖ +
        ‖deriv (fun r ↦ (P b r).starProjection) s‖ ≤ B * Real.exp (-κ * |s|))
    {ε δ : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < ε →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun b _ ↦ Q d b) 4).IsInvertible)
    (hFred : (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4).IsFredholm) :
    let D := stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P 4
    ∃ (A : Pt → H (n + 1) →L[ℝ] H (n + 1))
      (U₁ : Bool → ℝ → U (n + 1)) (W : Bool → Bool → U (n + 1)) (R N : ℝ),
      0 < R ∧ 0 ≤ N ∧ ContDiff ℝ ∞ A ∧ (∀ z, (A z).IsInvertible) ∧
      (∀ (b : Bool) s, ‖A (s, if b then 1 else 0) - 1‖ ≤ N * Real.exp (-κ * |s|)) ∧
      (∀ b, ContDiff ℝ ∞ (fun s ↦ (U₁ b s : Mat (n + 1)))) ∧
      (∀ b s, (U₁ b s : Mat (n + 1)).realImage =
        (P b s).map (A (s, if b then 1 else 0)).toLinearMap) ∧
      (∀ b d, (W b d : Mat (n + 1)).realImage = Q d b) ∧
      (∀ b (d : Bool) s, (if d then R ≤ s else s ≤ -R) → U₁ b s = W b d) ∧
      (∃ (q : Bool → Fin (n + 1) → ℝ) (m k : Fin (n + 1) → ℤ),
        D.index = ∑ i, (⌊-(q false i + m i * (2 * Real.pi)) / Real.pi⌋ -
          ⌊-(q true i + k i * (2 * Real.pi)) / Real.pi⌋)) ∧
      (Even D.index ↔
        0 < ((((W false false)⁻¹ * W true false : U (n + 1)) : Mat (n + 1)).map Complex.im).det *
            ((((W false true)⁻¹ * W true true : U (n + 1)) : Mat (n + 1)).map Complex.im).det) := by
  classical
  let E := H (n + 1)
  let J := AlmostComplexStructure.ofComplexModule E
  have hM (v w : E) : ⟪v, w⟫ = σ v (J w) := by
    change (inner ℂ v w).re = σ v (J w)
    rw [← hσ, AlmostComplexStructure.ofComplexModule_apply, inner_smul_right, Complex.mul_im]
    simp
  obtain ⟨P₁, A, r, hr, hA, hInvA, hPlane, hPLag, hEnd, hFred₁, hI, N, hN, hNear⟩ :=
    exists_fredholm_stripFrozenBoundary_index_with_asymptoticGauge hCompat hM P Q hLag hQLag hProj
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
  obtain ⟨U₁, W, R, hR, hUs, hUP, hW, hUW, hIndex, hParity⟩ :=
    exists_index_stripEuclidean_of_boundaryPlateau P₁ Q hProj₁ hPR hIso hT hTrans hδ hδε hInv hFred₁
  rw [hI] at hIndex hParity
  exact ⟨A, U₁, W, R, N, hR, hN, hA, hInvA, hNear, hUs,
    fun b s ↦ (hUP b s).trans (hPlane b s), hW, hUW, hIndex, hParity⟩

end JainFirst.Native.StripAnalysis

