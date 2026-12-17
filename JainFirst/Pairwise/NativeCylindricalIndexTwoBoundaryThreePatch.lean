module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryMiddleSymbol
public import JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
public import JainFirst.Native.StripAnalysis.StripThreePieceDefect
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseTargetCutoff
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseReverseDefect
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseKernelCut
public import JainFirst.Native.StripAnalysis.StripSmoothWeightSplice
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTraceChart
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTraceSplice
import all JainFirst.Floer.V4.PairExistence.SpatialChordSpliceCompatibility
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceThreeFrames
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly

/-! The three cutoff-weighted maps on the actual noncompact cylindrical
strip. The two exterior maps are the original constant alignments; the
middle is the inverse of the computed full moving frame, on exactly the
trace planes determined by the common physical chart. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block JainFirst.StripGluing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

variable {E H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "PlaneField" => (Bool → ℝ → Submodule ℝ E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Symbol" => (Lp (E × E × E →L[ℝ] E) ∞ ν)

local instance threePatchFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The noncompact cylindrical preglue has the genuine source and target
patch maps on its literal trace fields. The only geometry used is the
actual direct frame and the proved physical common-plane readback. -/
theorem exists_cylindricalSplice_threeFibreMaps
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) {R : ℝ} (hR : 16 ≤ R)
    (hPlane : ∀ side s, |s| ≤ R/2 →
      DirectSplice.tracePlanes ψ S T eL eR B R side s =
        (B side).comap (DirectSplice.movingFrame ψ S T eL eR R (s,(if side then (1 : ℝ) else 0))).toLinearMap)
    (hJ : ContDiffOn ℝ ∞ (DirectSplice.movingFrame ψ S T eL eR R)
      (spatialSpliceFramePatch R 1 ∩ closedStrip))
    (hInv : ∀ z ∈ spatialSpliceFramePatch R 1 ∩ closedStrip,
      (DirectSplice.movingFrame ψ S T eL eR R z).IsInvertible)
    {M₀ M₁ M₂ M₃ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃)
    (hBv : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖spatialSpliceToWholeFrame eL eR (DirectSplice.movingFrame ψ S T eL eR R) i z‖ ≤ M₀)
    (hBd : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖fderiv ℝ (spatialSpliceToWholeFrame eL eR (DirectSplice.movingFrame ψ S T eL eR R) i) z‖ ≤ M₁)
    (hCv : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖spatialSpliceFromWholeFrame eL eR (DirectSplice.movingFrame ψ S T eL eR R) i z‖ ≤ M₂)
    (hCd : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖fderiv ℝ (spatialSpliceFromWholeFrame eL eR (DirectSplice.movingFrame ψ S T eL eR R) i) z‖ ≤ M₃)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    let J := DirectSplice.movingFrame ψ S T eL eR R
    let _U := spatialSpliceFramePatch R
    let P' := spatialSpliceModelPlanes P Q B R
    let Q' := DirectSplice.tracePlanes ψ S T eL eR B R
    ∃ (b : ∀ i, StripFibreMap (P' i) Q') (c : ∀ i, StripFibreMap Q' (P' i)),
      (∀ i, (b i).toFun = fun z ↦ threeStripSourceWeight R i z.1 • spatialSpliceToWholeFrame eL eR J i z) ∧
      (∀ i, (c i).toFun = fun z ↦ threeStripTargetWeight R i z.1 • spatialSpliceFromWholeFrame eL eR J i z) ∧
      (∀ᵐ z ∂ν, ∀ v : E, ∑ i, (b i).toFun z ((c i).toFun z v) = v) ∧
      ∀ i, ‖(b i).sourceMap 0 p‖ ≤ M₀+M₁+(64*cutoffDerivativeBound)*M₀ ∧
        ‖(c i).targetMap p‖ ≤ M₂ := by
  dsimp only
  let J := DirectSplice.movingFrame ψ S T eL eR R
  let U := spatialSpliceFramePatch R
  let P' := spatialSpliceModelPlanes P Q B R
  let Q' := DirectSplice.tracePlanes ψ S T eL eR B R
  have hPos : 0 < R := by linarith
  have hb (i : Fin 3) : ContDiffOn ℝ ∞ (spatialSpliceToWholeFrame eL eR J i) (U i ∩ closedStrip) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hJ.clm_inverse hInv
    · exact contDiffOn_const
  have hc (i : Fin 3) : ContDiffOn ℝ ∞ (spatialSpliceFromWholeFrame eL eR J i) (U i ∩ closedStrip) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hJ
    · exact contDiffOn_const
  have hTrace (i : Fin 3) (side : Bool) (s : ℝ) (hs : (s,(if side then (1 : ℝ) else 0)) ∈ U i) :
      (∀ x, spatialSpliceToWholeFrame eL eR J i (s,(if side then (1 : ℝ) else 0)) x ∈ Q' side s ↔ x ∈ P' i side s) ∧
      (∀ x, spatialSpliceFromWholeFrame eL eR J i (s,(if side then (1 : ℝ) else 0)) x ∈ P' i side s ↔ x ∈ Q' side s) := by
    fin_cases i
    · change s < -R/16 at hs
      have hneg : s ≤ -1 := by linarith
      have hQ : Q' side s = (P side (s+R)).comap eL.toLinearMap := by
        change DirectSplice.tracePlanes ψ S T eL eR B R side s = _
        rw [DirectSplice.tracePlanes,ite_eq_left hneg]
      rw [hQ]
      exact ⟨fun x ↦ by change eL (eL.symm x) ∈ P side (s+R) ↔ _; rw [eL.apply_symm_apply]; rfl,
        fun x ↦ Iff.rfl⟩
    · change |s| < 7*R/16 at hs
      have hs' : |s| ≤ R/2 := by linarith
      have hz : (s,(if side then (1 : ℝ) else 0)) ∈ closedStrip := by cases side <;> norm_num [closedStrip]
      have hj := hInv (s,(if side then (1 : ℝ) else 0)) ⟨by exact hs,hz⟩
      have hQ : Q' side s = (B side).comap (J (s,(if side then (1 : ℝ) else 0))).toLinearMap := hPlane side s hs'
      rw [hQ]
      exact ⟨fun x ↦ by change J (s,(if side then (1 : ℝ) else 0)) ((J (s,(if side then (1 : ℝ) else 0))).inverse x) ∈ B side ↔ x ∈ B side
                        rw [clm_apply_inverse_apply_of_isInvertible hj],
        fun x ↦ Iff.rfl⟩
    · change R/16 < s at hs
      have hpos : 1 ≤ s := by linarith
      have hQ : Q' side s = (Q side (s-R)).comap eR.toLinearMap := by
        change DirectSplice.tracePlanes ψ S T eL eR B R side s = _
        rw [DirectSplice.tracePlanes,ite_eq_right (by linarith : ¬ s ≤ -1),ite_eq_left hpos]
      rw [hQ]
      exact ⟨fun x ↦ by change eR (eR.symm x) ∈ Q side (s-R) ↔ _; rw [eR.apply_symm_apply]; rfl,
        fun x ↦ Iff.rfl⟩
  have hBmap (i : Fin 3) (s : ℝ) :
      ((s,0) ∈ U i → MapsTo (spatialSpliceToWholeFrame eL eR J i (s,0)) (P' i false s) (Q' false s)) ∧
      ((s,1) ∈ U i → MapsTo (spatialSpliceToWholeFrame eL eR J i (s,1)) (P' i true s) (Q' true s)) :=
    ⟨fun h x hx ↦ ((hTrace i false s h).1 x).2 hx,fun h x hx ↦ ((hTrace i true s h).1 x).2 hx⟩
  have hCmap (i : Fin 3) (s : ℝ) :
      ((s,0) ∈ U i → MapsTo (spatialSpliceFromWholeFrame eL eR J i (s,0)) (Q' false s) (P' i false s)) ∧
      ((s,1) ∈ U i → MapsTo (spatialSpliceFromWholeFrame eL eR J i (s,1)) (Q' true s) (P' i true s)) :=
    ⟨fun h x hx ↦ ((hTrace i false s h).2 x).2 hx,fun h x hx ↦ ((hTrace i true s h).2 x).2 hx⟩
  have hRight (i : Fin 3) (z : Point) (hz : z ∈ U i ∩ closedStrip) (x : E) :
      spatialSpliceToWholeFrame eL eR J i z (spatialSpliceFromWholeFrame eL eR J i z x) = x := by
    fin_cases i
    · exact eL.symm_apply_apply x
    · exact clm_inverse_apply_apply_of_isInvertible (hInv z hz) x
    · exact eR.symm_apply_apply x
  exact exists_threeStripFibreMaps (by linarith : 1 ≤ R) P' Q' U
    (isOpen_spatialSpliceFramePatch R) (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hPos)
    (spatialSpliceToWholeFrame eL eR J) (spatialSpliceFromWholeFrame eL eR J)
    hb hc hBmap hCmap hRight hM₀ hM₁ hM₂ hM₃ hBv hBd hCv hCd p

/-- For the original cylindrical section, the exterior O(R^-2) slope
defects and middle actual J/K defect combine with the genuine O(R^-1)
source cutoff commutator on the same completed source/target maps. -/
theorem cylindricalSplice_threePatchCutoffDefects
    {R : ℝ} (hR : 0 < R)
    (Q' : PlaneField) (P' : Fin 3 → PlaneField) (shift : Fin 3 → ℝ)
    (eL eR : E ≃L[ℝ] E) (Γ : Point → (E →L[ℝ] E))
    (A : Symbol) (M : Fin 3 → Symbol) (δ : ℝ)
    (B : ∀ i, StripFibreMap (P' i) Q')
    (hB : ∀ i, (B i).toFun = fun z ↦ threeStripSourceWeight R i z.1 • spatialSpliceToWholeFrame eL eR Γ i z)
    (hΓ : ContDiffOn ℝ ∞ Γ (spatialSpliceFramePatch R 1 ∩ closedStrip))
    (hΓinv : ∀ z ∈ spatialSpliceFramePatch R 1 ∩ closedStrip, (Γ z).IsInvertible)
    {C εL εM εR : ℝ} (hC : 0 ≤ C) (hεL : 0 ≤ εL) (hεM : 0 ≤ εM) (hεR : 0 ≤ εR)
    (hBound : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖spatialSpliceToWholeFrame eL eR Γ i z‖ ≤ C)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v)
    (hDefect : ∀ i, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp
          (stripFibreJetField (spatialSpliceToWholeFrame eL eR Γ i) z) -
        (spatialSpliceToWholeFrame eL eR Γ i z).comp (M i (z+(shift i,0)))‖ ≤ ![εL,εM,εR] i) :
    ∀ i, ∀ᵐ z ∂ν, ‖(stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField (B i).toFun z) -
      ((B i).toFun z).comp (M i (z+(shift i,0)))‖ ≤ ![εL,εM,εR] i + (64*cutoffDerivativeBound/R)*C := by
  have hA' : ∀ᵐ z ∂ν, ∀ v : E, stripSmoothWeightSpliceSymbol A δ z (0,v,0) = v := by
    filter_upwards [stripSmoothWeightSpliceSymbol_ae A δ,hA] with z hWeight hAz v
    rw [hWeight,hAz,smul_zero,sub_zero]
  have hε (i : Fin 3) : (0 : ℝ) ≤ ![εL,εM,εR] i := by
    fin_cases i
    · exact hεL
    · exact hεM
    · exact hεR
  have hF (i : Fin 3) : ContDiffOn ℝ ∞ (spatialSpliceToWholeFrame eL eR Γ i)
      (spatialSpliceFramePatch R i ∩ closedStrip) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hΓ.clm_inverse hΓinv
    · exact contDiffOn_const
  intro i
  exact norm_threeStripSource_cutoff_symbol_defect hR i (B i) (spatialSpliceFramePatch R i)
    (isOpen_spatialSpliceFramePatch R i) (spatialSpliceToWholeFrame eL eR Γ i) (hB i)
    (tsupport_threeStripSourceWeight_subset_spatialSpliceFramePatch hR i) (hF i)
    (stripSmoothWeightSpliceSymbol A δ) (M i) (shift i) (hε i) hC (hBound i) hA' (hDefect i)


omit [FiniteDimensional ℝ E] in
/-- The pre-cutoff three-patch estimates come from the two exact
directional exterior comparisons and the one exact smooth-weight
stationary middle comparison, all applied to the same actual raw
coefficient. The middle holds its same weight term at every point. -/
theorem cylindricalSplice_threeLocalSymbolDefects
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace E]
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (eL eR : E ≃L[ℝ] E) (Γ : Point → (E →L[ℝ] E))
    (Λ : Z × E → E) (J : ℝ × E → (E →L[ℝ] E)) (q : Point → ℝ × (Z × (Point →L[ℝ] Z)))
    (A N₀ N₁ M₁ : Symbol) {ε C : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (hLeft : ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R 0 →
      (A z).comp (stripFibreJetField (fun _ : Point ↦ eL.symm.toContinuousLinearMap) z) =
        eL.symm.toContinuousLinearMap.comp (N₀ (z+(R,0))))
    (hRight : ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R 2 →
      (A z).comp (stripFibreJetField (fun _ : Point ↦ eR.symm.toContinuousLinearMap) z) =
        eR.symm.toContinuousLinearMap.comp (N₁ (z+(-R,0))))
    (hRawMiddle : ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R 1 → ∀ j : E × E × E,
      A z j = j.2.1 + (TimedCoefficients.timedCentreModel Λ J (q z)).1 j.2.2 +
        (TimedCoefficients.timedCentreModel Λ J (q z)).2.1 j.1)
    (hM : ∀ᵐ z ∂ν, ∀ j : E × E × E, M₁ z j = j.2.1 + J (z.2,0) j.2.2 -
      stripWeightLogDerivative δ z.1 • j.1)
    (hCompare : ∀ z ∈ spatialSpliceFramePatch R 1, z ∈ openStrip →
      let m := TimedCoefficients.timedCentreModel Λ J (q z)
      dist m (J (z.2,0),0,1,0) ≤ ε ∧
        (Γ z).inverse = m.2.2.1 ∧ fderiv ℝ (fun w : Point ↦ (Γ w).inverse) z = m.2.2.2 ∧
        ‖J (z.2,0)‖ ≤ C) :
    let M : Fin 3 → Symbol := ![stripDirectionalSymbol N₀ (-δ),M₁,stripDirectionalSymbol N₁ δ]
    let shift : Fin 3 → ℝ := ![R,0,-R]
    let Err : Fin 3 → ℝ :=
      ![(δ/(R/16)^2)*‖eL.symm.toContinuousLinearMap‖,
        (6+3*C)*ε,(δ/(R/16)^2)*‖eR.symm.toContinuousLinearMap‖]
    ∀ i, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp
          (stripFibreJetField (spatialSpliceToWholeFrame eL eR Γ i) z) -
        (spatialSpliceToWholeFrame eL eR Γ i z).comp (M i (z+(shift i,0)))‖ ≤ Err i := by
  intro M shift Err i
  fin_cases i
  · have hDist (z : Point) (hz : z ∈ spatialSpliceFramePatch R 0) :
        R/16 ≤ |z.1| ∧ -δ = if 0 ≤ z.1 then δ else -δ := by
      change z.1 < -R/16 at hz
      have hs : z.1 < 0 := by linarith
      exact ⟨by rw [abs_of_neg hs]; linarith,by rw [ite_eq_right hs.not_ge]⟩
    exact norm_exteriorCentreSymbol_weightedSlope_le eL A N₀ (spatialSpliceFramePatch R 0)
      (-δ) R hδ hR hDist hLeft
  · have hOut : spatialSpliceToWholeFrame eL eR Γ 1 = (fun z : Point ↦ (Γ z).inverse) := rfl
    have hShift : shift 1 = 0 := rfl
    have hMod : M 1 = M₁ := rfl
    have hErr : Err 1 = (6+3*C)*ε := rfl
    change ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R 1 →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp
          (stripFibreJetField (spatialSpliceToWholeFrame eL eR Γ 1) z) -
        (spatialSpliceToWholeFrame eL eR Γ 1 z).comp (M 1 (z+(shift 1,0)))‖ ≤ Err 1
    rw [hOut,hShift,hMod,hErr]
    simpa only [Prod.mk_zero_zero,add_zero] using
      ae_middleCentreSymbol_weightedDefect Λ J q (fun z : Point ↦ (Γ z).inverse) (spatialSpliceFramePatch R 1)
        A M₁ δ hε₀ hε₁ hC hRawMiddle hM hCompare
  · have hDist (z : Point) (hz : z ∈ spatialSpliceFramePatch R 2) :
        R/16 ≤ |z.1| ∧ δ = if 0 ≤ z.1 then δ else -δ := by
      change R/16 < z.1 at hz
      have hs : 0 ≤ z.1 := by linarith
      exact ⟨by simpa only [abs_of_nonneg hs] using hz.le,by rw [ite_eq_left hs]⟩
    exact norm_exteriorCentreSymbol_weightedSlope_le eR A N₁ (spatialSpliceFramePatch R 2)
      δ (-R) hδ hR hDist hRight


section OriginalTrace
variable {W B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] [I.Boundaryless]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(ChordInterval × ChordInterval,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (h₀ : ∀ t, u₀ (t,chordStart) ∈ range j₀) (h₁ : ∀ t, u₀ (t,chordFinish) ∈ range j₁)
  (k₀ : ∀ t, v₀ (t,chordStart) ∈ range j₀) (k₁ : ∀ t, v₀ (t,chordFinish) ∈ range j₁)
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ u₀ Fr₀.frame h₀ h₁))
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ
    (cobordismFixedBoundaryTracePlanes j₀ j₁ v₀ Fr₁.frame k₀ k₁))

omit [BoundarylessManifold I M] [I.Boundaryless] in
/-- The actual selected cylindrical trace planes on the growing middle
patch are the original physical planes pulled back by this very frame,
including throughout both plateau overlaps. -/
theorem cylindricalSplice_growingTrace_eq_common_comap
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E) (ℓ w : ℝ)
    (hFlat : ∀ b, ψ.toOpenPartialHomeomorph.IsImage (if b then range j₁ else range j₀) (B b))
    (hGeom : ∀ z ∈ Icc (-w) w ×ˢ Icc (0 : ℝ) 1,
      C₀.S.tube (z+(ℓ,0),0) ∈ ψ.source ∧ C₁.S.tube (z-(ℓ,0),0) ∈ ψ.source) :
    ∀ b s, |s| ≤ w →
      DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ b s =
        (B b).comap (DirectSplice.movingFrame ψ C₀.S C₁.S eL eR ℓ (s,(if b then (1 : ℝ) else 0))).toLinearMap := by
  intro b s hs
  have ht : (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by cases b <;> norm_num
  have hz := hGeom (s,(if b then (1 : ℝ) else 0)) ⟨abs_le.mp hs,ht⟩
  have hFlat' : ∀ b, ψ.toOpenPartialHomeomorph.IsImage
      (match b with | true => range j₁ | false => range j₀) (B b) := by
    intro b
    cases b <;> exact hFlat _
  apply DirectSplice.tracePlanes_eq_common_comap_of_same_chart ψ C₀.S C₁.S eL eR B ℓ b s
  · intro x
    have hsrc : C₀.S.tube ((s+ℓ,if b then (1 : ℝ) else 0),0) ∈ ψ.source := by
      simpa only [Prod.mk_add_mk,add_zero] using hz.1
    have h := original_weightedTube_chartFibre_mem_flat i j₀ j₁ u₀ Fr₀ T₀ h₀ h₁ C₀ ψ B hFlat' b (s+ℓ) hsrc x
    simpa only [DirectSplice.fibreJacobian,DirectSplice.traceSpliceTime,Prod.mk_add_mk,add_zero] using h
  · intro x
    have hsrc : C₁.S.tube ((s-ℓ,if b then (1 : ℝ) else 0),0) ∈ ψ.source := by
      simpa only [Prod.mk_sub_mk,sub_zero] using hz.2
    have h := original_weightedTube_chartFibre_mem_flat i j₀ j₁ v₀ Fr₁ T₁ k₀ k₁ C₁ ψ B hFlat' b (s-ℓ) hsrc x
    simpa only [DirectSplice.fibreJacobian,DirectSplice.traceSpliceTime,Prod.mk_sub_mk,sub_zero] using h

end OriginalTrace


open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

/-- The same original frame comparisons also control the backward
cutoff maps. Both formal jet inverses are obtained by differentiating
the identities of the literal frame germs; the target cutoff contributes
only its own O(R^-1) longitudinal product rule. -/
theorem cylindricalSplice_threePatchReverseDefects
    {R : ℝ} (hR : 0 < R)
    (Q' : PlaneField) (P' : Fin 3 → PlaneField) (shift : Fin 3 → ℝ)
    (eL eR : E ≃L[ℝ] E) (Γ : Point → (E →L[ℝ] E))
    (A : Symbol) (M : Fin 3 → Symbol) (δ : ℝ)
    (C : ∀ i, StripFibreMap Q' (P' i))
    (hC : ∀ i, (C i).toFun = fun z ↦ threeStripTargetWeight R i z.1 • spatialSpliceFromWholeFrame eL eR Γ i z)
    (hΓ : ContDiffOn ℝ ∞ Γ (spatialSpliceFramePatch R 1 ∩ closedStrip))
    (hΓinv : ∀ z ∈ spatialSpliceFramePatch R 1 ∩ closedStrip, (Γ z).IsInvertible)
    {C₂ C₃ ε : ℝ} (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃) (hε : 0 ≤ ε)
    (hBound : ∀ i, ∀ z ∈ spatialSpliceFramePatch R i ∩ openStrip,
      ‖spatialSpliceFromWholeFrame eL eR Γ i z‖ ≤ C₂ ∧
        ‖fderiv ℝ (spatialSpliceFromWholeFrame eL eR Γ i) z‖ ≤ C₃)
    (hM : ∀ i, ∀ᵐ z ∂ν, ∀ v : E, M i z (0,v,0) = v)
    (hDefect : ∀ i, ∀ᵐ z ∂ν, z ∈ spatialSpliceFramePatch R i →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp
          (stripFibreJetField (spatialSpliceToWholeFrame eL eR Γ i) z) -
        (spatialSpliceToWholeFrame eL eR Γ i z).comp (M i (z+(shift i,0)))‖ ≤ ε) :
    ∀ i, ∀ᵐ z ∂ν, ‖(M i (z+(shift i,0))).comp (stripFibreJetField (C i).toFun z) -
      ((C i).toFun z).comp (stripSmoothWeightSpliceSymbol A δ z)‖ ≤
      C₂*(ε*(C₂+C₃)) + (32*cutoffDerivativeBound/R)*C₂ := by
  let Out := spatialSpliceToWholeFrame eL eR Γ
  let In := spatialSpliceFromWholeFrame eL eR Γ
  let U := spatialSpliceFramePatch R
  have hOut (i : Fin 3) : ContDiffOn ℝ ∞ (Out i) (U i ∩ closedStrip) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hΓ.clm_inverse hΓinv
    · exact contDiffOn_const
  have hIn (i : Fin 3) : ContDiffOn ℝ ∞ (In i) (U i ∩ closedStrip) := by
    fin_cases i
    · exact contDiffOn_const
    · exact hΓ
    · exact contDiffOn_const
  have hInv (i : Fin 3) (z : Point) (hz : z ∈ U i ∩ closedStrip) :
      LeftInverse (Out i z) (In i z) ∧ LeftInverse (In i z) (Out i z) := by
    fin_cases i
    · exact ⟨eL.symm_apply_apply,eL.apply_symm_apply⟩
    · exact ⟨(hΓinv z hz).inverse_apply_self,(hΓinv z hz).self_apply_inverse⟩
    · exact ⟨eR.symm_apply_apply,eR.apply_symm_apply⟩
  intro i
  have hReverse : ∀ᵐ z ∂ν, z ∈ U i →
      ‖(M i (z+(shift i,0))).comp (stripFibreJetField (In i) z) -
        (In i z).comp (stripSmoothWeightSpliceSymbol A δ z)‖ ≤ C₂*(ε*(C₂+C₃)) := by
    filter_upwards [hDefect i,openStrip_ae] with z hf hz hzi
    have hn : U i ∩ openStrip ∈ 𝓝 z := inter_mem ((isOpen_spatialSpliceFramePatch R i).mem_nhds hzi)
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    have hc : U i ∩ closedStrip ∈ 𝓝 z := mem_of_superset hn
      (inter_subset_inter_right _ (fun _ hw ↦ Ioo_subset_Icc_self hw))
    have hn' : ∀ᶠ w in 𝓝 z, w ∈ U i ∩ openStrip := hn
    have hBoth : ∀ᶠ w in 𝓝 z, LeftInverse (Out i w) (In i w) ∧ LeftInverse (In i w) (Out i w) :=
      hn'.mono (fun w hw ↦ hInv i w ⟨hw.1,Ioo_subset_Icc_self hw.2⟩)
    exact norm_reverse_frameSymbol_defect_le
      (((hOut i z ⟨hzi,Ioo_subset_Icc_self hz⟩).contDiffAt hc).differentiableAt (by simp))
      (((hIn i z ⟨hzi,Ioo_subset_Icc_self hz⟩).contDiffAt hc).differentiableAt (by simp))
      (hBoth.mono fun _ hw ↦ hw.1) (hBoth.mono fun _ hw ↦ hw.2)
      (stripSmoothWeightSpliceSymbol A δ z) (M i (z+(shift i,0))) hε
      (hBound i z ⟨hzi,hz⟩).1 (hBound i z ⟨hzi,hz⟩).2 (hf hzi)
  have hShift := (measurePreserving_nativeStripShift (shift i)).quasiMeasurePreserving.tendsto_ae.eventually
    (hM i)
  exact norm_canonical_target_cutoff_symbol_defect hR i (C i) (In i) (hC i)
    (hIn i) (stripSmoothWeightSpliceSymbol A δ) (M i) (shift i)
    (by positivity) hC₂ (fun z hz ↦ (hBound i z hz).1) hShift hReverse


/-- The selected growing-weight derivative has no third kernel direction
when the same three actual cutoff maps have small reverse defects and
the two selected directional kernels are one-dimensional. This is a
real estimate of the original weighted kernel, not an index assumption
on the gluing family. -/
theorem cylindricalSplice_weightedKernel_finrank_le_two
    (P' : Fin 3 → PlaneField) (Q' : PlaneField) (shift : Fin 3 → ℝ)
    (A : Symbol) (M : Fin 3 → Symbol) (δ : ℝ)
    (B : ∀ i, StripFibreMap (shiftedStripPlanes (P' i) (shift i)) Q')
    (C : ∀ i, StripFibreMap Q' (shiftedStripPlanes (P' i) (shift i)))
    (Q : ∀ i, StripLp (E := E) 4 →L[ℝ] StripW1p 0 (P' i) 4)
    (hQ : ∀ i, (stripJetOperator 0 (P' i) 4 (M i)).comp (Q i) = ContinuousLinearMap.id ℝ _)
    (hA : ∀ᵐ z ∂ν, ∀ v : E, A z (0,v,0) = v)
    (hPart : ∀ᵐ z ∂ν, ∀ v : E, ∑ i, (B i).toFun z ((C i).toFun z v) = v)
    (hFinite : ∀ i, FiniteDimensional ℝ (stripJetOperator 0 (P' i) 4 (M i)).ker)
    (hRank : (∑ i, Module.finrank ℝ (stripJetOperator 0 (P' i) 4 (M i)).ker) ≤ 2)
    (ε : Fin 3 → ℝ) (hε : ∀ i, 0 ≤ ε i)
    (hReverse : ∀ i, ∀ᵐ z ∂ν,
      ‖(M i (z+(shift i,0))).comp (stripFibreJetField (C i).toFun z) -
        ((C i).toFun z).comp (stripSmoothWeightSpliceSymbol A δ z)‖ ≤ ε i)
    (hSmall : (∑ i, ‖nativeFibrePatch 4 (shift i) (B i)‖ * (‖Q i‖ * ε i)) ≤ 1/2) :
    let Dδ := stripJetOperator δ Q' 4 A
    FiniteDimensional ℝ Dδ.ker ∧ Module.finrank ℝ Dδ.ker ≤ 2 := by
  classical
  intro Dδ
  let L := stripSmoothWeightSpliceSymbol A δ
  let D₀ := stripJetOperator 0 Q' 4 L
  let G := stripWeightGauge δ 0 Q' 4
  let T := stripWeightTargetGauge (V := E) δ 4
  obtain ⟨F,hF⟩ := nativeKernel_cut_injective P' Q' shift B C L M Q hQ hPart ε hε hReverse hSmall
  have hG := stripJetOperator_smoothWeightSplice_gauge Q' 4 A δ hA
  have hh (x : Dδ.ker) : G x.val ∈ D₀.ker := by
    have he := DFunLike.congr_fun hG x.val
    change D₀ (G x.val) = T (Dδ x.val) at he
    rw [show Dδ x.val = 0 from x.property,map_zero] at he
    exact he
  let F₀ : Dδ.ker →ₗ[ℝ] D₀.ker :=
    ((G.toLinearEquiv.toLinearMap).comp Dδ.ker.subtype).codRestrict D₀.ker hh
  have hF₀ : Injective F₀ := by
    intro x y he
    apply Subtype.ext
    apply G.injective
    exact congrArg Subtype.val he
  let F₁ : Dδ.ker →ₗ[ℝ] (∀ i : Fin 3, (stripJetOperator 0 (P' i) 4 (M i)).ker) := F.comp F₀
  have hF₁ : Injective F₁ := hF.comp hF₀
  let : ∀ i, Module.Free ℝ (stripJetOperator 0 (P' i) 4 (M i)).ker :=
    fun i ↦ Module.Free.of_divisionRing ℝ (stripJetOperator 0 (P' i) 4 (M i)).ker
  let : ∀ i, FiniteDimensional ℝ (stripJetOperator 0 (P' i) 4 (M i)).ker := hFinite
  have hFin : FiniteDimensional ℝ Dδ.ker :=
    FiniteDimensional.of_injective (V₂ := ∀ i : Fin 3, (stripJetOperator 0 (P' i) 4 (M i)).ker) F₁ hF₁
  let : FiniteDimensional ℝ Dδ.ker := hFin
  have hrank : Module.finrank ℝ Dδ.ker ≤
      Module.finrank ℝ (∀ i : Fin 3, (stripJetOperator 0 (P' i) 4 (M i)).ker) :=
    LinearMap.finrank_le_finrank_of_injective hF₁
  refine ⟨hFin,hrank.trans ?_⟩
  rw [Module.finrank_pi_fintype]
  exact hRank

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_cylindricalSplice_threeFibreMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_cylindricalSplice_threeFibreMaps

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_threePatchCutoffDefects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_threePatchCutoffDefects

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_threeLocalSymbolDefects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_threeLocalSymbolDefects

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_growingTrace_eq_common_comap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_growingTrace_eq_common_comap

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_threePatchReverseDefects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_threePatchReverseDefects

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_weightedKernel_finrank_le_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.cylindricalSplice_weightedKernel_finrank_le_two
