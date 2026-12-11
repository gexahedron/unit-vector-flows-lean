module

public import JainFirst.Pairwise.NativeCylindricalOriginalSpectralEnds
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedGlobal
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmSignedTailActualDefect
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCoreModel
public import JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
public import JainFirst.Native.StripAnalysis.StripDirectionalGauge
import all JainFirst.Pairwise.CobordismFixedBoundaryMeasuredWeightFredholm
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndFrame
import all JainFirst.Pairwise.CobordismFixedBoundaryTimeEndReference
import all JainFirst.Analysis.BoundedOpenComposition

/-!
The actual original zero-H cylindrical section has a directional Fredholm
operator at every slope permitted by its retained spectral gaps. The same
two bounded end symbols are chosen before all slopes. The actual potential
and its true end potential are shifted by the same scalar. The compact
middle uses the production weight-zero parametrix and no new spectral cap.

All section, tube, physical-frame, brane, chord, gap, and onto inputs remain
literal. This does not convert a selected-family spectral certificate or
assert that a nonzero-Hamiltonian constant chord has zero limiting Hessian.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis
open NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000

local notation "Square" => ChordInterval × ChordInterval
local notation "Point" => ℝ × ℝ
local notation "side" b => ite (b = true) chordFinish chordStart
local notation "mid" => stripTransportMidpoint
local notation "tail" b => ite (b = true) (atTop : Filter ℝ) atBot
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M}
  {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix}
  {δ : ℝ}

local notation "Jet" => E × E × E
local notation "Endo" => E →L[ℝ] E
local notation "Symbol" => Lp (Jet →L[ℝ] E) ∞ ν
local notation "Jets" => CobordismFixedBoundarySpatialJets E W

/-- The literal original section supplies the whole directional operator.
The compact comparison model is auxiliary; the actual trace domain and
the original section whose surjectivity is used remain unchanged. -/
theorem exists_cobordismFixedBoundary_originalSpectralDirectional_rightInverse
    (h₀ : ∀ s, u (s, chordStart) ∈ range j₀)
    (h₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (C : CobordismFixedBoundarySpatialSectionData A T δ
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁))
    (hω : form.IsSymplectic)
    (hCommon : ∀ q v w, form.eval₂ (u q) (F.frame q v) (F.frame q w) =
      form.eval₂ (u (mid, mid)) v w)
    (hL₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hL₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) Floer.closedStrip)
    {r : ℝ} (hr : 0 < r)
    (hFace : ∀ b t, u (side b, t) = u (side b, mid))
    (hRead : ∀ b, CobordismFixedBoundaryEndReadoutJets I
      (stripMap u) (u (side b, mid)) (!b) r)
    (hF : ∀ b, CobordismFixedBoundaryMatrixProfile F.matrix b
      (fun s ↦ Real.exp (-r * |s|)))
    (p : Bool → N₀) (q : Bool → N₁)
    (hp : ∀ b, j₀ (p b) = u (side b, mid))
    (hq : ∀ b, j₁ (q b) = u (side b, mid))
    (g : Bool → HamiltonianChord A (range j₀) (range j₁))
    (hPoint : ∀ b, u (side b, mid) = (g b).val chordStart)
    (gap : Bool → ℝ) (hGap : ∀ b, δ < gap b)
    (hSpec : ∀ b, EndSpectralRealization A
      (cobordismFixedBoundary_embeddingBrane j₀)
      (cobordismFixedBoundary_embeddingBrane j₁)
      (fun _ x ↦ x) (g b) (gap b))
    (hOnto : Surjective C.linearization) :
    let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
    let Q (b : Bool) := cobordismFixedBoundary_framedEndpointPlanes
      (I₀ := I₀) (I₁ := I₁) F b j₀ j₁ (p b) (q b)
    ∃ B : Bool → Symbol,
      (∀ b, ∀ᵐ z ∂ν, ∀ v : Jet,
        B b z v = v.2.1 +
          (cobordismFixedBoundary_timeEndComplex A F b z.2)
            .toLinearMap.toContinuousLinearMap v.2.2) ∧
      (∀ b, ∀ᵐ z ∂ν, ∀ v : Jet,
        B b z v = v.2.1 +
          C.principal (cobordismFixedBoundary_limitBackground i u F b z.2, 0)
            v.2.2) ∧
      (∀ b a, |a| ≤ δ →
        (stripJetOperator 0 (Q b) 4 (stripDirectionalSymbol (B b) a)).IsInvertible) ∧
      ∀ a, |a| ≤ δ →
        (stripJetOperator 0 P 4 (stripDirectionalSymbol C.centreSymbol a)).IsFredholm ∧
        ∃ R : StripLp (E := E) 4 →L[ℝ] StripW1p 0 P 4,
          (stripJetOperator 0 P 4 (stripDirectionalSymbol C.centreSymbol a)).comp R =
            ContinuousLinearMap.id ℝ _ := by
  classical
  let _ : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁
  choose B hBTime hBActual hBInv using fun b ↦
    exists_cobordismFixedBoundary_originalSpectralDirectionalEnd C hω b
      (hFace b) (hF b).1 hL₀ hL₁ (g b) (hPoint b) (p b) (q b)
      (hp b) (hq b) (hGap b) (hSpec b)
  refine ⟨B, hBTime, hBActual, hBInv, ?_⟩
  let Q₀ (b : Bool) := (mfderiv I₀ I j₀ (p b)).range.map (F.frame (side b,mid)).symm.toLinearEquiv.toLinearMap
  let Q₁ (b : Bool) := (mfderiv I₁ I j₁ (q b)).range.map (F.frame (side b,mid)).symm.toLinearEquiv.toLinearMap
  let Q (d b : Bool) (_ : ℝ) := if b = true then Q₁ d else Q₀ d
  have hQF (d : Bool) :
      cobordismFixedBoundary_framedEndpointPlanes (I₀ := I₀) (I₁ := I₁) F d j₀ j₁ (p d) (q d) = Q d := by
    funext b s
    cases b <;> rfl
  let J := cobordismFixedBoundary_physicalComplex A F
  let Jp := stripAlmostComplexPrincipal J
  let J₀ (b : Bool) (z : Point) := C.principal (cobordismFixedBoundary_limitBackground i u F b z.2, 0)
  let S (z : Point) := fderiv ℝ (fun x : E ↦ C.zerothResidual (C.background z, x)) 0
  let actualForm := hω.isNondegenerate.symplecticFormAt (u (mid,mid))
  obtain ⟨hComp, hJ, hExact⟩ := cobordismFixedBoundary_actualCommonPrincipal C hω.isNondegenerate hCommon hu
  have hJpExact (z : Point) (hz : z ∈ Floer.closedStrip) : C.principal (C.background z, 0) = Jp z := hExact z hz
  have hLag (b : Bool) (s : ℝ) : actualForm.IsLagrangian (P b s) := by
    cases b
    · exact cobordismFixedBoundary_commonTracePlane_isLagrangian hω.isNondegenerate F hCommon j₀ hL₀
        (stripParameter s,chordStart) (h₀ (stripParameter s)).choose (h₀ (stripParameter s)).choose_spec
    · exact cobordismFixedBoundary_commonTracePlane_isLagrangian hω.isNondegenerate F hCommon j₁ hL₁
        (stripParameter s,chordFinish) (h₁ (stripParameter s)).choose (h₁ (stripParameter s)).choose_spec
  obtain ⟨ProjZero, Λ₀, hProjZero, hP₀, hQ₀, hRate₀⟩ :=
    exists_cobordismFixedBoundary_traceProjection_exp_limit i j₀ u F chordStart h₀ hu hr hFace hRead hF
  obtain ⟨ProjOne, Λ₁, hProjOne, hP₁, hQ₁, hRate₁⟩ :=
    exists_cobordismFixedBoundary_traceProjection_exp_limit i j₁ u F chordFinish h₁ hu hr hFace hRead hF
  let Proj (b : Bool) : ℝ → (E →L[ℝ] E) := if b then ProjOne else ProjZero
  let Λ (d b : Bool) : (E →L[ℝ] E) := if b then Λ₁ d else Λ₀ d
  have hProj (b : Bool) : ContDiff ℝ ∞ (Proj b) := by cases b <;> first | exact hProjZero | exact hProjOne
  have hP (b : Bool) (s : ℝ) : (Proj b s).range = P b s ∧ ∀ v ∈ P b s, Proj b s v = v := by
    cases b
    · exact hP₀ s _ (h₀ (stripParameter s)).choose_spec
    · exact hP₁ s _ (h₁ (stripParameter s)).choose_spec
  have hQ (d b : Bool) (s : ℝ) : (Λ d b).range = Q d b s ∧ ∀ v ∈ Q d b s, Λ d b v = v := by
    cases b
    · have hp' := (hp d).trans (hFace d chordStart).symm
      simpa only [Λ, Q, Bool.false_eq_true, ite_false, Q₀, fixedBoundary_measuredWeight_map_inverse_eq_comap,
        cobordismFixedBoundary_endFrame_eq d (hFace d) (hF d).1 chordStart] using hQ₀ d (p d) hp'
    · have hq' := (hq d).trans (hFace d chordFinish).symm
      simpa only [Λ, Q, ite_true, Q₁, fixedBoundary_measuredWeight_map_inverse_eq_comap,
        cobordismFixedBoundary_endFrame_eq d (hFace d) (hF d).1 chordFinish] using hQ₁ d (q d) hq'
  have hPi (b : Bool) (s : ℝ) (v : E) : Proj b s (Proj b s v) = Proj b s v := by
    apply (hP b s).2
    rw [← (hP b s).1]
    exact ⟨v, rfl⟩
  have hQi (d b : Bool) (v : E) : Λ d b (Λ d b v) = Λ d b v := by
    apply (hQ d b 0).2
    rw [← (hQ d b 0).1]
    exact ⟨v, rfl⟩
  have hDecay (d b : Bool) : ∃ K > (0 : ℝ), ∀ᶠ s in tail d,
      ‖Proj b s - Λ d b‖ + ‖deriv (Proj b) s‖ ≤ K * Real.exp (-r * |s|) := by
    cases b
    · exact hRate₀ d
    · exact hRate₁ d
  obtain ⟨⟨L, hL, hJL⟩, _, Cs, hCs, hSd⟩ :=
    exists_cobordismFixedBoundary_globalCoefficientBounds C hu hr hFace hRead hF
  have hJb : ∃ L ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖Jp z‖ ≤ L :=
    ⟨L, hL, fun z hz ↦ by
      rw [← hJpExact z (Ioo_subset_Icc_self hz)]
      exact hJL z hz⟩
  have hJc : ContinuousOn Jp Floer.openStrip :=
    hJ.continuousOn.mono (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hBackground : MapsTo (fun z : Point ↦ C.background z) Floer.closedStrip C.U :=
    fun z _ ↦ C.background_mem (subset_closure (mem_range_self z))
  have hCoefficient : ContinuousOn
      (fun b : Jets ↦ (C.principal (b, (0 : E)),
        fderiv ℝ (fun x : E ↦ C.zerothResidual (b, x)) 0)) C.U :=
    (contDiffOn_cobordismFixedBoundary_linearCoefficients C).continuousOn
  have hSc : ContinuousOn S Floer.closedStrip :=
    (hCoefficient.comp C.background.continuous.continuousOn hBackground).snd
  have hSBound (z : Point) (hz : z ∈ Floer.openStrip) : ‖S z‖ ≤ Cs :=
    (hSd z hz).trans (mul_le_of_le_one_right hCs
      (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (abs_nonneg _))))
  -- The true limiting zeroth coefficient vanishes by the exact zero-H
  -- tube/readout theorem, including its mixed derivatives. No conclusion
  -- about a Hamiltonian Hessian is inferred merely from a constant chord.
  have hEndZero (b : Bool) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      fderiv ℝ (fun v : E ↦ C.zerothResidual
        (cobordismFixedBoundary_limitBackground i u F b t, v)) 0 = 0 :=
    cobordismFixedBoundary_limitZerothResidual_fderiv_zero
      C b t ht (hFace b) (hF b).1
  obtain ⟨c, hCoreInv⟩ := exists_continuation_coreModel_of_one_actual_plane
    actualForm (J (0, 0)) (P false 0) (hComp (0, 0)) (hLag false 0)
  have hExactSymbol : ∀ᵐ z ∂ν, ∀ v : Jet,
      C.centreSymbol z v = v.2.1 + Jp z v.2.2 + S z v.1 := by
    filter_upwards [C.centreSymbol_ae, Floer.openStrip_ae] with z hz hzo v
    rw [hz, hExact z (Ioo_subset_Icc_self hzo)]
  have hLong : ∀ᵐ z ∂ν, ∀ v : E, C.centreSymbol z (0, v, 0) = v := by
    filter_upwards [hExactSymbol] with z hz v
    simp only [hz, map_zero, add_zero]
  have hShiftZero (M₀ : Symbol) : stripDirectionalSymbol M₀ 0 = M₀ := by
    apply Lp.ext
    filter_upwards [stripDirectionalSymbol_ae M₀ 0] with z hz
    apply ContinuousLinearMap.ext
    intro v
    simpa only [zero_smul, sub_zero] using hz v
  intro a ha
  let Sa (z : Point) : Endo := S z - a • ContinuousLinearMap.id ℝ E
  let Za (b : Bool) (z : Point) : Endo :=
    fderiv ℝ (fun v : E ↦ C.zerothResidual
      (cobordismFixedBoundary_limitBackground i u F b z.2, v)) 0 -
        a • ContinuousLinearMap.id ℝ E
  have hZa (b : Bool) (z : Point) (hz : z ∈ Floer.openStrip) :
      Za b z = -(a • ContinuousLinearMap.id ℝ E) := by
    change fderiv ℝ (fun v : E ↦ C.zerothResidual
      (cobordismFixedBoundary_limitBackground i u F b z.2, v)) 0 -
        a • ContinuousLinearMap.id ℝ E = _
    rw [hEndZero b z.2 hz, zero_sub]
  have hConst : ‖a • ContinuousLinearMap.id ℝ E‖ ≤ |a| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have hSa : ContinuousOn Sa Floer.closedStrip := hSc.sub continuousOn_const
  have hSab : ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖Sa z‖ ≤ K :=
    ⟨Cs + |a|, add_nonneg hCs (abs_nonneg _), fun z hz ↦
      (norm_sub_le _ _).trans (add_le_add (hSBound z hz) hConst)⟩
  have hShiftedSymbol : ∀ᵐ z ∂ν, ∀ v : Jet,
      stripDirectionalSymbol C.centreSymbol a z v =
        v.2.1 + Jp z v.2.2 + Sa z v.1 := by
    filter_upwards [stripDirectionalSymbol_ae C.centreSymbol a, hExactSymbol] with z hn ho v
    rw [hn, ho]
    simp only [Sa, sub_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply]
    abel
  have hEnds (b : Bool) :
      ∃ H : SignedContinuationTimeEndFrame b (if b then (0 : ℝ) else -0) r P Jp,
        ∃ K ≥ (0 : ℝ), ∀ z ∈
          ({z | H.depth < signedStripTailLength (!b) z} ∩ Floer.openStrip),
          ‖stripFibreCRCorrection H.intoModel H.principal Sa H.potential z‖ ≤
            K * Real.exp (-r * |z.1|) ∧
          ‖stripFibreCRCorrection H.outOfModel Jp H.potential Sa z‖ ≤
            K * Real.exp (-r * |z.1|) := by
    obtain ⟨hJ₀c, hJ₀b⟩ :=
      cobordismFixedBoundary_endPrincipal_continuous_bounded C b (hFace b) (hF b).1
    obtain ⟨D, _, hE⟩ := exists_cobordismFixedBoundary_actualCoefficients_exp_limit
      C hu b hr (hFace b) (hRead b) (hF b)
    have hCoeff (ε : ℝ) (hε : 0 < ε) : ∀ᶠ s in tail b, ∀ t ∈ Ioo (0 : ℝ) 1,
        ‖Jp (s, t) - J₀ b (s, t)‖ ≤ ε := by
      have hT := (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr b).const_mul D
      rw [mul_zero] at hT
      filter_upwards [hE, hT.eventually (Iic_mem_nhds hε)] with s hs hεs t ht
      change ‖Jp (s, t) -
        C.principal (cobordismFixedBoundary_limitBackground i u F b t, 0)‖ ≤ ε
      rw [← hJpExact (s, t) (Ioo_subset_Icc_self ht)]
      exact ((le_add_of_nonneg_right (norm_nonneg _)).trans (hs t ht)).trans hεs
    have hZac : ContinuousOn (Za b) Floer.openStrip :=
      (continuousOn_const : ContinuousOn
        (fun _ : Point ↦ -(a • ContinuousLinearMap.id ℝ E)) Floer.openStrip)
        .congr (fun z hz ↦ hZa b z hz)
    have hZab : ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖Za b z‖ ≤ K :=
      ⟨|a|, abs_nonneg _, fun z hz ↦ by rw [hZa b z hz, norm_neg]; exact hConst⟩
    let M₀ := stripDirectionalSymbol (B b) a
    have hM₀ : ∀ᵐ z ∂ν, ∀ v : Jet,
        M₀ z v = v.2.1 + J₀ b z v.2.2 + Za b z v.1 := by
      filter_upwards [stripDirectionalSymbol_ae (B b) a, hBActual b, Floer.openStrip_ae]
        with z hn ho hz v
      change stripDirectionalSymbol (B b) a z v = _
      rw [hn, ho, hZa b z hz]
      simp only [neg_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.id_apply]
      change v.2.1 + J₀ b z v.2.2 - a • v.1 =
        v.2.1 + J₀ b z v.2.2 + -(a • v.1)
      exact sub_eq_add_neg _ _
    have hMInv : (stripJetOperator 0 (Q b) 4
        (stripDirectionalSymbol M₀ (if b then (0 : ℝ) else -0))).IsInvertible := by
      simp only [neg_zero, ite_self, hShiftZero]
      rw [← hQF b]
      exact hBInv b a ha
    obtain ⟨H, _, hHZ, _⟩ := exists_signedContinuationTimeEndFrame
      b (if b then (0 : ℝ) else -0) 0 hr P (Q b) Jp (J₀ b) (Za b)
      Proj (Λ b) (fun d s ↦ (hP d s).1) (fun d s ↦ (hQ b d s).1)
      hPi (hQi b) hProj (hDecay b) hJc hJ₀c hZac hJb hJ₀b hCoeff M₀ hM₀ hMInv
    have hHZb : ∃ K ≥ (0 : ℝ), ∀ z ∈ Floer.openStrip, ‖H.potential z‖ ≤ K := by
      rw [hHZ]
      exact hZab
    refine ⟨H, H.covariantDefect_of_actualPotential Sa hJb hSab hHZb hCs ?_⟩
    intro z hz
    rw [hHZ, hZa b z hz.2]
    simpa only [Sa, sub_neg_eq_add, sub_add_cancel] using hSd z hz.2
  choose H K hK hCov using hEnds
  have hFred := continuation_isFredholm_of_exactSignedFrames
    0 le_rfl c (fun _ ↦ actualForm) P J Sa hJ (fun z _ ↦ hComp z) hLag
    Proj hProj (fun b s ↦ (hP b s).1) (stripDirectionalSymbol C.centreSymbol a)
    hShiftedSymbol hJb hSa hSab hr H (fun b ↦ ⟨K b, hK b, hCov b⟩) hCoreInv
  have hOntoSymbol : Surjective (stripJetOperator δ P 4 C.centreSymbol) := by
    rw [← C.linearization_eq_centreSymbol]
    exact hOnto
  exact ⟨hFred, exists_stripDirectional_rightInverse δ a ha P 4 (by norm_num)
    C.centreSymbol hLong hFred hOntoSymbol⟩

end JainFirst.Pairwise
