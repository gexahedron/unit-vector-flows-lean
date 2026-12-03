module

public import JainFirst.Pairwise.MixedStageCobordismRelativeCommonRound
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeIndexComparison
public import JainFirst.Pairwise.CobordismFixedBoundaryReweightSection
public import JainFirst.Pairwise.CobordismFixedBoundaryActualTranslation

/-!
# The actual weighted fixed-boundary derivative in the exact topological round model

The known actual variable-principal comparison is applied to the fixed
compatible round pair in the same original physical frame. Reweighting
retains its native nonlinear section and exact centre symbol, so the
resulting integer really is the index of its Fréchet derivative, not of
a substitute section or a separately chosen carrier.
-/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace NativeInterface.V2 Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 180000


variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "Pt" => ℝ × ℝ
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "side" b:max => (ite (b = true) chordFinish chordStart)
local notation "mid" => stripTransportMidpoint
local notation "actualInclusion" D:max => cobordismFixedBoundary_fullAmbientInclusion D

local instance mixedStageCobordismRelativeNativeRoundSectionExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

/-- The nonautonomous native Fredholm comparison produces the actual weighted
section with the same integer as the exact fixed round principal used by
the determinant readout. This does not assume the actual J was round. -/
theorem exists_mixedStageCobordismRelativeNativeRoundSection {A : StripData (nativeForm D)}
    {L₀ L₁ : Set (Xₘ D)} {input output : HamiltonianChord A L₀ L₁}
    (u : Strip A input output) (hZero : ∀ t x, A.hamiltonian (t,x) = 0)
    (F : CobordismFixedBoundaryAmbientFrame (actualInclusion D) u.map)
    (hσ : (nativeForm D).IsNondegenerate)
    (hCommon : ∀ (q : Square) (x y : Rₘ D), (nativeForm D).eval₂ (u.map q) (F.frame q x) (F.frame q y) =
      (nativeForm D).eval₂ (u.map (mid,mid)) x y)
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (h₀ : ∀ s, u.map (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u.map (s,chordFinish) ∈ range j₁)
    {r : ℝ} (hr : 0 < r) (hFace : ∀ b t, u.map (side b,t) = u.map (side b,mid))
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) (u.map (side b,mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|)))
    (p₀ : Bool → N₀) (p₁ : Bool → N₁)
    (hp₀ : ∀ b : Bool, j₀ (p₀ b) = u.map (side b,mid)) (hp₁ : ∀ b : Bool, j₁ (p₁ b) = u.map (side b,mid))
    (hTrans : ∀ b, Disjoint (mfderiv I₀ (Iₘ D) j₀ (p₀ b)).range (mfderiv I₁ (Iₘ D) j₁ (p₁ b)).range) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u.map F.frame h₀ h₁
    let J := (mixedStageCobordismRelativeCommonRound D F).toLinearMap.toContinuousLinearMap
    ∃ (T : CobordismFixedBoundaryCompactTube (actualInclusion D) j₀ j₁ u.map F.matrix)
      (C₀ : CobordismFixedBoundarySpatialSectionData A T 0 P) (ε : ℝ), 0 < ε ∧
      ∀ δ : ℝ, 0 ≤ δ → δ < ε →
        ∃ C : CobordismFixedBoundarySpatialSectionData A T δ P,
          C.centreSymbol = C₀.centreSymbol ∧ C.S.map 0 = u.map ∧
          HasFDerivAt C.sectionMap C.linearization 0 ∧
          (fderiv ℝ C.sectionMap 0).IsFredholm ∧ (stripConstantPrincipal J δ P 4).IsFredholm ∧
          (fderiv ℝ C.sectionMap 0).index = (stripConstantPrincipal J δ P 4).index := by
  intro P J
  let x (b : Bool) := u.map (side (!b),mid)
  have hRead' (b : Bool) : CobordismFixedBoundaryEndReadoutJets (Iₘ D) (stripMap u.map) (x b) b r := by
    cases b
    · exact hRead true
    · exact hRead false
  obtain ⟨T⟩ := exists_cobordismFixedBoundary_compactNativeTube (actualInclusion D) j₀ j₁ u.map F.matrix F.frame F.matrix_eq h₀ h₁
  obtain ⟨K,hK,hBd⟩ := exists_cobordismFixedBoundary_boundedMatrixDerivative F.matrix F.matrix_smooth hr.le hF
  obtain ⟨B,_,hB⟩ := exists_cobordismFixedBoundary_boundedActualFeatures (actualInclusion D) u.map F u.smooth hr.le hRead' hK hBd
  obtain ⟨C₀⟩ := exists_cobordismFixedBoundary_actualSpatialSection u hZero F T h₀ h₁ B hB 0 le_rfl
  have hForm : hσ.symplecticFormAt (u.map (mid,mid)) = mixedStageCobordismRelativeCommonForm D F := by
    apply SymplecticForm.toBilinForm_injective
    apply LinearMap.ext
    intro a
    apply LinearMap.ext
    intro b
    change hσ.symplecticFormAt (u.map (mid,mid)) a b = mixedStageCobordismRelativeCommonForm D F a b
    calc
      _ = (nativeForm D).eval₂ (u.map (mid,mid)) a b := SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hσ _ _ _
      _ = (nativeForm D).eval₂ (u.map (mid,mid)) (F.frame (mid,mid) a) (F.frame (mid,mid) b) :=
        (hCommon (mid,mid) a b).symm
      _ = _ := (mixedStageCobordismRelativeCommonForm_eval D F hCommon (mid,mid) a b).symm
  have hCompat : (hσ.symplecticFormAt (u.map (mid,mid))).Compatible (mixedStageCobordismRelativeCommonRound D F) := by
    rw [hForm]
    exact mixedStageCobordismRelativeCommonForm_roundCompatible D F
  obtain ⟨ε,hε,hCompare⟩ := exists_cobordismFixedBoundary_actualNative_index_eq_constant
    (E := Rₘ D) (A := A) (u := u.map) (F := F)
    h₀ h₁ C₀ hσ hCommon hL₀ hL₁ u.smooth hr hFace hRead hF p₀ p₁ hp₀ hp₁ hTrans
    (mixedStageCobordismRelativeCommonRound D F) hCompat
  refine ⟨T,C₀,ε,hε, fun δ hδ hδε ↦ ?_⟩
  obtain ⟨C,hSymbol,_,_,_⟩ := C₀.exists_reweight δ hδ
  obtain ⟨hFred,hRound,hIndex⟩ := hCompare δ (by rwa [abs_of_nonneg hδ])
  have hEq : fderiv ℝ C.sectionMap 0 = stripJetOperator δ P 4 C₀.centreSymbol := by
    rw [C.section_hasFDerivAt_zero.fderiv, C.linearization_eq_centreSymbol, hSymbol]
  have hFredC : (fderiv ℝ C.sectionMap 0).IsFredholm := by
    rw [hEq]
    exact hFred
  have hIndexC : (fderiv ℝ C.sectionMap 0).index = (stripConstantPrincipal J δ P 4).index := by
    rw [hEq]
    exact hIndex
  exact ⟨C,hSymbol,C.centre,C.section_hasFDerivAt_zero,hFredC,hRound,hIndexC⟩

end JainFirst.Pairwise
