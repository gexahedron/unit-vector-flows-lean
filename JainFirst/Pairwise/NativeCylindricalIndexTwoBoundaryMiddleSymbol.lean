module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTimedCentre
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTimedCoefficients
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryGrowingJets
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! The retained raw full-strip coefficient agrees with the real
time-dependent middle model on its whole active growing chart,
including in both genuine exterior plateaux. The middle estimated
coefficient is therefore the derivative of the assembled equation. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))
local notation "Wide" => (Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1))
local notation "Band" => (Set.prod (Icc (-(7/4) : ℝ) (7/4)) (Icc (0 : ℝ) 1))
local notation "ds" => (((1,0) : Point))
local notation "dt" => (((0,1) : Point))
local instance middleSymbolFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ v₀ : C(Square,M)}
  {Fr₀ : CobordismFixedBoundaryAmbientFrame i u₀} {Fr₁ : CobordismFixedBoundaryAmbientFrame i v₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v₀ Fr₁.matrix}
  (C₀ : CobordismFixedBoundarySpatialSectionData A T₀ δ PL)
  (C₁ : CobordismFixedBoundarySpatialSectionData A T₁ δ PR)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (eL eR : E ≃L[ℝ] E)
  (ℓ : ℝ)


local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
set_option quotPrecheck false in
local notation "Φ" => ((fun p : Point × E ↦ DirectSplice.coordinate ψ S T eL eR ℓ p.1 p.2))
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)
local notation "Jet" => (E × E × E)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)

omit [I.Boundaryless] in
/-- The original middle finite coefficient equals the assembled literal
coefficient on every active displaced state in the growing chart. In
particular K is the derivative of this exact coefficient, not of a
different approximate splice. The hypotheses here are the outputs of
the retained neckTube geometry theorem at the requested width. -/
theorem literalPiecewiseCoefficients_eq_timed_on_growing_chart
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Point → X) (R : Point → Y) (F₀ : X × E → E) (F₁ : Y × E → E)
    (ρ w : ℝ)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius ∩ ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius ∩ ball 0 T₁.radius))
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip)
    (m : Point →ᵇ (ℝ × ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ)))))
    (hM : EqOn m (GrowingJets.actualTimedJet L R ℓ) Band)
    (hΦ : ContDiffOn ℝ ∞ Φ ((Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1) ×ˢ ball 0 ρ))
    (hF : ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, ∀ v ∈ ball (0 : E) ρ,
      ContDiffAt ℝ ∞ (compactChordSplice F₀ F₁ eL eR) (spatialSpliceMiddleFeature L R ℓ z,v) ∧
      Φ (z,v) = compactChordSplice F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,v) ∧
      Φ (z,v) ∈ ψ.target ∧ (chartFibreFDeriv Φ z v).IsInvertible)
    (hLeft : ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, ∀ v ∈ ball (0 : E) ρ, z.1 ≤ -1 →
      (DirectSplice.fibreJacobian ψ S T ℓ z).1.IsInvertible ∧ C₀.S.tube (z+(ℓ,0),eL v) ∈ ψ.source)
    (hRight : ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, ∀ v ∈ ball (0 : E) ρ, 1 ≤ z.1 →
      (DirectSplice.fibreJacobian ψ S T ℓ z).2.IsInvertible ∧ C₁.S.tube (z-(ℓ,0),eR v) ∈ ψ.source) :
    let Λ := compactChordSplice F₀ F₁ eL eR
    let l := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₀.background ℓ
    let r := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₁.background (-ℓ)
    let G := literalPiecewiseCoefficient l m r (exteriorPrincipal eL C₀.principal)
      (TimedCoefficients.principal Λ Jc) (exteriorPrincipal eR C₁.principal)
    let Z := literalPiecewiseCoefficient l m r (exteriorZeroth eL C₀.zerothResidual)
      (TimedCoefficients.zeroth Λ Jc) (exteriorZeroth eR C₁.zerothResidual)
    ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, ∀ v ∈ ball (0 : E) ρ,
      G z v = TimedCoefficients.principal Λ Jc (GrowingJets.actualTimedJet L R ℓ z,v) ∧
      Z z v = TimedCoefficients.zeroth Λ Jc (GrowingJets.actualTimedJet L R ℓ z,v) := by
  intro Λ l r G Z z hz v hvρ
  let U := Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1
  let q := spatialSpliceMiddleFeature L R ℓ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hN := (hU.prod isOpen_ball).mem_nhds (show (z,v) ∈ U ×ˢ ball (0 : E) ρ from ⟨hz,hvρ⟩)
  have he : Φ =ᶠ[𝓝 (z,v)] fun p : Point × E ↦ Λ (q p.1,p.2) := by
    filter_upwards [hN] with p hp
    exact (hF p.1 hp.1 p.2 hp.2).2.1
  have hzC := Ioo_subset_Icc_self hz.2
  have hClosed : closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz.2)
      (fun _ hx ↦ Ioo_subset_Icc_self hx)
  have hqd := ((contDiffOn_spatialSpliceMiddleFeature L R ℓ hL hR z hzC).contDiffAt
    hClosed).differentiableAt (by simp)
  have ht := middleCoefficients_eq_darboux_of_featureGerm Λ Jc q Φ hqd
    ((hF z hz v hvρ).1.differentiableAt (by simp)) he
  have hRead : GrowingJets.actualTimedJet L R ℓ z = (z.2,q z,fderiv ℝ q z) := by
    rw [GrowingJets.actualTimedJet,fderivWithin_of_mem_nhds hClosed]
  rw [← hRead] at ht
  have hGeom := (hF z hz v hvρ).2.2
  have hp := ((hΦ _ ⟨hz,hvρ⟩).contDiffAt hN).differentiableAt (by simp)
  by_cases h0 : z.1 < -1
  · have hGerm := leftExterior_tubeGerm_on_open_patch ψ S T eL eR ℓ ρ U hU hLeft hz hvρ h0
    have hSlots := retainedExteriorCoefficients_eq_darboux_of_tubeGerm C₀ hu ψ Φ ℓ eL hz.2
      (hRad₀ hvρ).1 (hRad₀ hvρ).2 hp hGeom.1 hGeom.2 hGerm
    exact ⟨by simpa only [G,l,r,shiftedCoefficientBackground_apply,literalPiecewiseCoefficient,ite_eq_left h0] using hSlots.1.trans ht.1.symm,
      by simpa only [Z,l,r,shiftedCoefficientBackground_apply,literalPiecewiseCoefficient,ite_eq_left h0] using hSlots.2.trans ht.2.symm⟩
  · by_cases h1 : 1 < z.1
    · have hGerm := rightExterior_tubeGerm_on_open_patch ψ S T eL eR ℓ ρ U hU hRight hz hvρ h1
      have hGerm' : (fun p : Point × E ↦ C₁.S.tube (p.1+(-ℓ,0),eR p.2)) =ᶠ[𝓝 (z,v)] ψ.symm ∘ Φ := by
        simpa only [Prod.mk_sub_mk,Prod.mk_add_mk,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
          add_zero,sub_zero,sub_eq_add_neg,Prod.neg_mk,neg_zero] using hGerm
      have hSlots := retainedExteriorCoefficients_eq_darboux_of_tubeGerm C₁ hv ψ Φ (-ℓ) eR hz.2
        (hRad₁ hvρ).1 (hRad₁ hvρ).2 hp hGeom.1 hGeom.2 hGerm'
      exact ⟨by simpa only [G,l,r,shiftedCoefficientBackground_apply,literalPiecewiseCoefficient,ite_eq_right h0,ite_eq_left h1] using hSlots.1.trans ht.1.symm,
        by simpa only [Z,l,r,shiftedCoefficientBackground_apply,literalPiecewiseCoefficient,ite_eq_right h0,ite_eq_left h1] using hSlots.2.trans ht.2.symm⟩
    · have hzBand : z ∈ Band :=
        ⟨⟨by linarith [not_lt.mp h0],by linarith [not_lt.mp h1]⟩,hzC⟩
      simp only [G,Z,literalPiecewiseCoefficient,ite_eq_right h0,ite_eq_right h1,hM hzBand,and_self]

omit [FiniteDimensional ℝ E] in
/-- Passing from the exact displaced identities to the actual raw symbol
differentiates the same zeroth residual on an open fibre germ. Thus all
three completed raw slots are the real timed centre model on this patch. -/
theorem rawCentreSymbol_eq_timed_on_patch
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace E]
    (Λ : Z × E → E) (J : ℝ × E → E →L[ℝ] E)
    (q : Point → ℝ × (Z × (Point →L[ℝ] Z)))
    (G : Point → E → E →L[ℝ] E) (F : Point → E → E) (U : Set Point)
    (M₀ : Symbol) {ρ : ℝ} (hρ : 0 < ρ)
    (hSymbol : ∀ᵐ z ∂ν, ∀ j : Jet,
      M₀ z j = j.2.1 + G z 0 j.2.2 + fderiv ℝ (F z) 0 j.1)
    (hGerm : ∀ z ∈ U, ∀ x ∈ ball (0 : E) ρ,
      G z x = TimedCoefficients.principal Λ J (q z,x) ∧
      F z x = TimedCoefficients.zeroth Λ J (q z,x))
    (hDiff : ∀ z ∈ U, DifferentiableAt ℝ (TimedCoefficients.zeroth Λ J) (q z,0)) :
    ∀ᵐ z ∂ν, z ∈ U → ∀ j : Jet,
      M₀ z j = j.2.1 + (TimedCoefficients.timedCentreModel Λ J (q z)).1 j.2.2 +
        (TimedCoefficients.timedCentreModel Λ J (q z)).2.1 j.1 := by
  filter_upwards [hSymbol] with z hA hz j
  have he : F z =ᶠ[𝓝 (0 : E)] fun v ↦ TimedCoefficients.zeroth Λ J (q z,v) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hρ)] with v hv
    exact (hGerm z hz v hv).2
  rw [hA,(hGerm z hz 0 (mem_ball_self hρ)).1,he.fderiv_eq,
    (hasFDerivAt_fiberDerivative _ (hDiff z hz)).fderiv]
  rfl


omit [I.Boundaryless] [BoundarylessManifold I M] in
/-- The measured middle inverse-frame jet is the derivative of the actual
source patch map. This identity uses a germ of the original physical
moving frame, not only agreement at the centre or on the two edges. -/
theorem inverseMovingFrame_eq_timedCentreJet
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace E]
    (Λ : Z × E → E) (J : ℝ × E → E →L[ℝ] E)
    (q : Point → Z) (z : Point)
    (hFr : (fun y : Point ↦ DirectSplice.movingFrame ψ S T eL eR ℓ y) =ᶠ[𝓝 z]
      fun y ↦ fiberDerivative Λ (q y,0))
    (hΦ : ContDiffAt ℝ ∞ Λ (q z,0))
    (hInv : (fiberDerivative Λ (q z,0)).IsInvertible)
    (hq : DifferentiableAt ℝ q z) :
    let M := TimedCoefficients.timedCentreModel Λ J (z.2,q z,fderiv ℝ q z)
    let B := fun y : Point ↦ (DirectSplice.movingFrame ψ S T eL eR ℓ y).inverse
    B z = M.2.2.1 ∧ fderiv ℝ B z = M.2.2.2 := by
  intro M B
  have hF : ContDiffAt ℝ ∞ (compactSpliceCentreFrame Λ) (q z) :=
    ((((hΦ.fderiv_right (m := ∞) (by simp)).comp (q z)
      (contDiffAt_id.prodMk contDiffAt_const)).clm_comp
        (contDiffAt_const (c := ContinuousLinearMap.inr ℝ Z E)))).clm_inverse hInv
  have hB : B =ᶠ[𝓝 z] compactSpliceCentreFrame Λ ∘ q := hFr.mono fun _ hy ↦
    congrArg ContinuousLinearMap.inverse hy
  exact ⟨hB.self_of_nhds,hB.fderiv_eq.trans (fderiv_comp z (hF.differentiableAt (by simp)) hq)⟩

/-- At the centre, both actual operators have the identical smooth
logarithmic weight term. This is a genuine small comparison on the
middle patch, including the derivative of its physical inverse frame,
and never compares the stationary operator with an unweighted surrogate. -/
theorem norm_middleCentreSymbol_weightedDefect
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Point → E →L[ℝ] E) (z : Point) (A M : (E × E × E) →L[ℝ] E)
    (J J₀ K : E →L[ℝ] E) (a : ℝ) {ε C : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (hA : ∀ j : E × E × E, A j = j.2.1+J j.2.2+(K-a • ContinuousLinearMap.id ℝ E) j.1)
    (hM : ∀ j : E × E × E, M j = j.2.1+J₀ j.2.2-a • j.1)
    (hJ : ‖J-J₀‖ ≤ ε) (hK : ‖K‖ ≤ ε) (hJ₀ : ‖J₀‖ ≤ C)
    (hB : ‖B z-ContinuousLinearMap.id ℝ E‖ ≤ ε) (hBd : ‖fderiv ℝ B z‖ ≤ ε) :
    ‖A.comp (stripFibreJetField B z)-(B z).comp M‖ ≤ (6+3*C)*ε := by
  have h0 : ∀ j : E × E × E, M j = j.2.1+J₀ j.2.2+
      ((0 : E →L[ℝ] E)-a • ContinuousLinearMap.id ℝ E) j.1 := by
    intro j
    rw [hM,zero_sub,neg_apply,smul_apply,ContinuousLinearMap.id_apply]
    abel
  have hD := OperatorProduct.norm_exterior_weighted_symbol_defect B z A M J J₀ K 0 a a hA h0
  simp only [sub_zero,sub_self,abs_zero,add_zero,norm_zero] at hD
  have hJ' : ‖J‖ ≤ 1+C := by
    calc
      ‖J‖ = ‖(J-J₀)+J₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖J-J₀‖+‖J₀‖ := norm_add_le _ _
      _ ≤ 1+C := add_le_add (hJ.trans hε₁) hJ₀
  have hB' : ‖B z‖ ≤ 2 := by
    calc
      ‖B z‖ = ‖(B z-ContinuousLinearMap.id ℝ E)+ContinuousLinearMap.id ℝ E‖ := by
        rw [sub_add_cancel]
      _ ≤ ‖B z-ContinuousLinearMap.id ℝ E‖+‖ContinuousLinearMap.id ℝ E‖ := norm_add_le _ _
      _ ≤ 1+1 := add_le_add (hB.trans hε₁) ContinuousLinearMap.norm_id_le
      _ = 2 := by norm_num
  apply hD.trans
  calc
    _ ≤ (1+(1+C))*ε+(ε+ε)*2+(2*C)*ε := by
      exact add_le_add (add_le_add
        (mul_le_mul (add_le_add_right hJ' 1) hBd (norm_nonneg (fderiv ℝ B z)) (by positivity))
        (mul_le_mul (add_le_add hJ hK) hB' (norm_nonneg _) (by positivity)))
        (mul_le_mul (mul_le_mul_of_nonneg_left hJ₀ (by norm_num)) hB (norm_nonneg _) (by positivity))
    _ = (6+3*C)*ε := by ring


omit [FiniteDimensional ℝ E] in
/-- The measured physical middle estimate applies to the actual raw
operator conjugated by the full selected smooth weight, ready for the
same three-piece comparison as the two genuine exterior symbols. -/
theorem ae_middleCentreSymbol_weightedDefect
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace E]
    (Λ : Z × E → E) (J : ℝ × E → E →L[ℝ] E)
    (q : Point → ℝ × (Z × (Point →L[ℝ] Z)))
    (B : Point → E →L[ℝ] E) (U : Set Point) (A M : Symbol) (δ : ℝ)
    {ε C : ℝ} (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (hRaw : ∀ᵐ z ∂ν, z ∈ U → ∀ j : Jet,
      A z j = j.2.1 + (TimedCoefficients.timedCentreModel Λ J (q z)).1 j.2.2 +
        (TimedCoefficients.timedCentreModel Λ J (q z)).2.1 j.1)
    (hM : ∀ᵐ z ∂ν, ∀ j : Jet, M z j = j.2.1 + J (z.2,0) j.2.2 -
      stripWeightLogDerivative δ z.1 • j.1)
    (hCompare : ∀ z ∈ U, z ∈ openStrip →
      let m := TimedCoefficients.timedCentreModel Λ J (q z)
      dist m (J (z.2,0),0,1,0) ≤ ε ∧
        B z = m.2.2.1 ∧ fderiv ℝ B z = m.2.2.2 ∧ ‖J (z.2,0)‖ ≤ C) :
    ∀ᵐ z ∂ν, z ∈ U →
      ‖(stripSmoothWeightSpliceSymbol A δ z).comp (stripFibreJetField B z) -
        (B z).comp (M z)‖ ≤ (6+3*C)*ε := by
  filter_upwards [hRaw,hM,stripSmoothWeightSpliceSymbol_ae A δ,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hA hMz hWeight hz hU
  let m := TimedCoefficients.timedCentreModel Λ J (q z)
  have hc := hCompare z hU hz
  have hd := hc.1
  change dist m (J (z.2,0),0,1,0) ≤ ε at hd
  rw [Prod.dist_eq,Prod.dist_eq,Prod.dist_eq] at hd
  obtain ⟨hJ,hRest⟩ := max_le_iff.mp hd
  obtain ⟨hK,hRest'⟩ := max_le_iff.mp hRest
  obtain ⟨hB,hBd⟩ := max_le_iff.mp hRest'
  have hBnorm : ‖B z-ContinuousLinearMap.id ℝ E‖ ≤ ε := by
    change ‖B z-(1 : E →L[ℝ] E)‖ ≤ ε
    rw [← dist_eq_norm, hc.2.1]
    exact hB
  have hDnorm : ‖fderiv ℝ B z‖ ≤ ε := by
    rw [hc.2.2.1]
    have h' : dist (m.2.2.2) (0 : Point →L[ℝ] (E →L[ℝ] E)) ≤ ε := hBd
    rw [@dist_eq_norm (Point →L[ℝ] (E →L[ℝ] E)) _ (m.2.2.2) 0, sub_zero] at h'
    exact h'
  apply norm_middleCentreSymbol_weightedDefect B z _ _ m.1 (J (z.2,0)) m.2.1
    (stripWeightLogDerivative δ z.1) hε₀ hε₁ hC _ hMz
    (by simpa only [dist_eq_norm] using hJ) (by simpa only [dist_zero_right] using hK) hc.2.2.2
    hBnorm hDnorm
  intro j
  rw [hWeight,hA hU,sub_apply,smul_apply,ContinuousLinearMap.id_apply,
    add_sub_assoc]


/-- The measured middle model reads the actual raw centre operator of
the original preglue equation. The only required chart data are the
computed geometric equalities and feature membership for that same
growing width; displaced smoothness and K differentiation follow from
the retained compact neck ball. -/
theorem certifiedNeck_rawCentreSymbol_eq_timed
    [CompleteSpace E]
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (a : C(Square,X)) (b : C(Square,Y))
    {F₀ : X × E → E} {F₁ : Y × E → E} {U₀ : Set (X × E)} {U₁ : Set (Y × E)}
    {r₀ r₁ rChart : ℝ} (N : CompactNeckBall a b F₀ F₁ U₀ U₁ eL eR r₀ r₁ rChart)
    (ρ w : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ N.radius)
    (hRad₀ : MapsTo eL (ball (0 : E) ρ) (ball 0 C₀.S.radius ∩ ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) ρ) (ball 0 C₁.S.radius ∩ ball 0 T₁.radius))
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    (L : Point → X) (R : Point → Y) (hL : ContDiffOn ℝ ∞ L closedStrip) (hR : ContDiffOn ℝ ∞ R closedStrip)
    (m : Point →ᵇ (ℝ × ((X × Y × ℝ) × (Point →L[ℝ] (X × Y × ℝ)))))
    (hM : EqOn m (GrowingJets.actualTimedJet L R ℓ) Band)
    (hFeat : ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, spatialSpliceMiddleFeature L R ℓ z ∈ N.features)
    (hΦ : ContDiffOn ℝ ∞ Φ ((Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1) ×ˢ ball 0 N.radius))
    (hCoord : ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, ∀ v ∈ ball (0 : E) N.radius,
      Φ (z,v) = compactChordSplice F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,v) ∧
      Φ (z,v) ∈ ψ.target ∧ (chartFibreFDeriv Φ z v).IsInvertible)
    (hLeft : ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, ∀ v ∈ ball (0 : E) N.radius, z.1 ≤ -1 →
      (DirectSplice.fibreJacobian ψ S T ℓ z).1.IsInvertible ∧ C₀.S.tube (z+(ℓ,0),eL v) ∈ ψ.source)
    (hRight : ∀ z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1, ∀ v ∈ ball (0 : E) N.radius, 1 ≤ z.1 →
      (DirectSplice.fibreJacobian ψ S T ℓ z).2.IsInvertible ∧ C₁.S.tube (z-(ℓ,0),eR v) ∈ ψ.source)
    (M₀ : Symbol)
    (hM₀ : ∀ᵐ z ∂ν, ∀ j : Jet,
      let Λ := compactChordSplice F₀ F₁ eL eR
      let l := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₀.background ℓ
      let r := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₁.background (-ℓ)
      let G := literalPiecewiseCoefficient l m r (exteriorPrincipal eL C₀.principal)
        (TimedCoefficients.principal Λ Jc) (exteriorPrincipal eR C₁.principal)
      let F := literalPiecewiseCoefficient l m r (exteriorZeroth eL C₀.zerothResidual)
        (TimedCoefficients.zeroth Λ Jc) (exteriorZeroth eR C₁.zerothResidual)
      M₀ z j = j.2.1 + G z 0 j.2.2 + fderiv ℝ (F z) 0 j.1) :
    let Λ := compactChordSplice F₀ F₁ eL eR
    let q := GrowingJets.actualTimedJet L R ℓ
    ∀ᵐ z ∂ν, z ∈ Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1 → ∀ j : Jet,
      M₀ z j = j.2.1 + (TimedCoefficients.timedCentreModel Λ Jc (q z)).1 j.2.2 +
        (TimedCoefficients.timedCentreModel Λ Jc (q z)).2.1 j.1 := by
  intro Λ q
  let U := Ioo (-w) w ×ˢ Ioo (0 : ℝ) 1
  let l := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₀.background ℓ
  let r := shiftedCoefficientBackground (X := CobordismFixedBoundarySpatialJets E W) C₁.background (-ℓ)
  let G := literalPiecewiseCoefficient l m r (exteriorPrincipal eL C₀.principal)
    (TimedCoefficients.principal Λ Jc) (exteriorPrincipal eR C₁.principal)
  let F := literalPiecewiseCoefficient l m r (exteriorZeroth eL C₀.zerothResidual)
    (TimedCoefficients.zeroth Λ Jc) (exteriorZeroth eR C₁.zerothResidual)
  have hRad : ball (0 : E) ρ ⊆ ball 0 N.radius := ball_subset_ball hr
  have hS (z : Point) (hz : z ∈ U) (x : E) (hx : x ∈ ball 0 N.radius) :
      ContDiffAt ℝ ∞ Λ (spatialSpliceMiddleFeature L R ℓ z,x) := by
    have hm : (spatialSpliceMiddleFeature L R ℓ z,x) ∈ N.features ×ˢ ball 0 N.radius := ⟨hFeat z hz,hx⟩
    exact (N.smooth _ hm).contDiffAt ((N.features_isOpen.prod isOpen_ball).mem_nhds hm)
  have hG := literalPiecewiseCoefficients_eq_timed_on_growing_chart C₀ C₁ ψ eL eR ℓ
    L R F₀ F₁ ρ w hRad₀ hRad₁ hu hv hL hR m hM (hΦ.mono (prod_mono_right hRad))
    (fun z hz x hx ↦ ⟨hS z hz x (hRad hx),hCoord z hz x (hRad hx)⟩)
    (fun z hz x hx ↦ hLeft z hz x (hRad hx)) (fun z hz x hx ↦ hRight z hz x (hRad hx))
  apply rawCentreSymbol_eq_timed_on_patch Λ Jc q G F U M₀ hρ hM₀ hG
  intro z hz
  have h0 := mem_ball_self (x := (0 : E)) N.radius_pos
  have hJ : ContDiffAt ℝ ∞ Jc (z.2,Λ ((q z).2.1,0)) := by
    have hZ := hCoord z hz 0 h0
    change ContDiffAt ℝ ∞ Jc (z.2,compactChordSplice F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,0))
    rw [← hZ.1]
    have hzJ : (z.2,Φ (z,0)) ∈ (univ : Set ℝ) ×ˢ ψ.target := ⟨mem_univ _,hZ.2.1⟩
    exact (contDiffOn_cobordismFixedBoundary_endComplex (A := A) ψ _ hzJ).contDiffAt
      ((isOpen_univ.prod ψ.open_target).mem_nhds hzJ)
  have hI := (N.displaced (q z).2.1 (hFeat z hz) 0 h0).2.2.2.2.2
  exact (TimedCoefficients.contDiffAt_timedCoefficients Λ Jc (p := (q z,(0 : E)))
    (hS z hz 0 h0) hJ hI).2.differentiableAt (by simp)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.literalPiecewiseCoefficients_eq_timed_on_growing_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.literalPiecewiseCoefficients_eq_timed_on_growing_chart

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.rawCentreSymbol_eq_timed_on_patch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.rawCentreSymbol_eq_timed_on_patch

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.inverseMovingFrame_eq_timedCentreJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.inverseMovingFrame_eq_timedCentreJet

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.norm_middleCentreSymbol_weightedDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.norm_middleCentreSymbol_weightedDefect

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.ae_middleCentreSymbol_weightedDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.ae_middleCentreSymbol_weightedDefect

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.certifiedNeck_rawCentreSymbol_eq_timed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.certifiedNeck_rawCentreSymbol_eq_timed
