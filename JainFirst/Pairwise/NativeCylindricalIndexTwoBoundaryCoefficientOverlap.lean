module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.CobordismFixedBoundarySpatialCoefficients
import all JainFirst.GluingSpliceComparison
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalCentreComparison
public import JainFirst.Pairwise.CobordismFixedBoundaryFiniteStateReadout
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! Native ambient and Darboux coefficient readings at every displaced
point. Equality of the physical tube germs supplies the three ambient
first-jet identities, so a finite partition on the buffer can preserve
both full coefficients (not only the centre residual or derivative). -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

local notation "Point" => ℝ × ℝ
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)

section CoefficientComparison

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The ambient left inverse on the same vertical tangent image cannot
depend on the choice of its extension off that image. -/
theorem ambient_leftReadback_eq_darbouxInverse
    (J : E →L[ℝ] E) (D : E →L[ℝ] W) (L : W →L[ℝ] E)
    (hJ : J.IsInvertible) (hL : LeftInverse L (D.comp J)) (v : E) :
    L (D v) = J.inverse v := by
  calc
    _ = L ((D.comp J) (J.inverse v)) := by
      rw [ContinuousLinearMap.comp_apply,hJ.self_apply_inverse]
    _ = _ := hL _

/-- Exact G/F overlap identity for the same displaced spatial-tube germ.
`Λ` is the retained ambient readout (already expressed in the common
source frame), `Φ` the middle Darboux readout. `ι` is the composition of
the actual inverse Darboux chart and the original ambient inclusion.
The three derivative slots are compared at the same `(z,v)`. -/
theorem coefficients_eq_of_ambient_darboux_germ
    (Λ : Point × E → W) (Φ : Point × E → E) (ι : E → W)
    (J : E →L[ℝ] E) (K : W →L[ℝ] W) (L : W →L[ℝ] E)
    (z : Point) (v : E)
    (hΦ : DifferentiableAt ℝ Φ (z,v)) (hι : DifferentiableAt ℝ ι (Φ (z,v)))
    (hGerm : Λ =ᶠ[𝓝 (z,v)] ι ∘ Φ)
    (hJ : ∀ a : E, K (fderiv ℝ ι (Φ (z,v)) a) = fderiv ℝ ι (Φ (z,v)) (J a))
    (hInv : (chartFibreFDeriv Φ z v).IsInvertible)
    (hL : LeftInverse L (chartFibreFDeriv Λ z v)) :
    (L.comp (K.comp (chartFibreFDeriv Λ z v)) =
      (chartFibreFDeriv Φ z v).inverse.comp (J.comp (chartFibreFDeriv Φ z v))) ∧
      L (spatialChartCRResidual Λ (fun _ ↦ K) ds dt z v) =
        (chartFibreFDeriv Φ z v).inverse (spatialChartCRResidual Φ (fun _ ↦ J) ds dt z v) := by
  let D := fderiv ℝ ι (Φ (z,v))
  let A := chartFibreFDeriv Φ z v
  have hDer : fderiv ℝ Λ (z,v) = D.comp (fderiv ℝ Φ (z,v)) :=
    hGerm.fderiv_eq.trans (hι.hasFDerivAt.comp (z,v) hΦ.hasFDerivAt).fderiv
  have hΛ : DifferentiableAt ℝ Λ (z,v) :=
    (hι.comp (z,v) hΦ).congr_of_eventuallyEq hGerm
  have hV : chartFibreFDeriv Λ z v = D.comp A := by
    rw [chartFibreFDeriv_eq_comp_inr hΛ,show A = chartFibreFDeriv Φ z v from rfl,
      chartFibreFDeriv_eq_comp_inr hΦ,hDer,ContinuousLinearMap.comp_assoc]
  have hRead : ∀ b : E, L (D b) = A.inverse b :=
    ambient_leftReadback_eq_darbouxInverse A D L hInv (hV ▸ hL)
  have hH (b : Point) : chartBaseFDeriv Λ z v b = D (chartBaseFDeriv Φ z v b) := by
    rw [chartBaseFDeriv_eq_comp_inl hΛ,chartBaseFDeriv_eq_comp_inl hΦ,
      hDer,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply]; rfl
  have hK (a : E) : K (D a) = D (J a) := hJ a
  constructor
  · ext a
    simp only [ContinuousLinearMap.comp_apply,hV]
    rw [hK,hRead]
  · unfold spatialChartCRResidual
    dsimp only
    rw [hH,hH,hK,← map_add,hRead]

end CoefficientComparison

section NativeChart

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form)
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W) (normalize : W → M)
  {O : Set W} (hO : IsOpen O) (hNormalize : ContMDiffOn 𝓘(ℝ,W) I ∞ normalize O)
  (hI : range i ⊆ O) (hLeft : LeftInverse normalize i)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
include hO hNormalize hI hLeft in
/-- The actual ambient normalized structure intertwines the actual
Darboux coefficient at every displaced point and original time. Only
the derivative of the same inverse chart and inclusion is used. -/
theorem ambientStructure_intertwines_actualDarboux
    (t : ℝ) {v : E} (hv : v ∈ ψ.target) (a : E) :
    spatialAmbientStructure i normalize A.complexStructure (t,i (ψ.symm v))
        (fderiv ℝ (i ∘ ψ.symm) v a) =
      fderiv ℝ (i ∘ ψ.symm) v (cobordismFixedBoundary_endComplex A ψ (t,v) a) := by
  let x := ψ.symm v
  have hx : x ∈ ψ.source := ψ.toPartialEquiv.map_target hv
  have hxv : ψ x = v := ψ.toPartialEquiv.right_inv hv
  let B := partialChartFrame ψ x hx
  let D := mfderiv I 𝓘(ℝ,W) i x
  let J := A.complexStructure.tangentEndomorphism (t,x)
  let J' := cobordismFixedBoundary_endComplex A ψ (t,v)
  have hi (b : E) : fderiv ℝ (i ∘ ψ.symm) v b = D (B.symm b) := by
    have hc := mfderiv_comp v (i.contMDiff.mdifferentiableAt (by simp))
      (ψ.symm.mdifferentiableAt (by simp) hv)
    rw [mfderiv_eq_fderiv] at hc
    have hh := DFunLike.congr_fun hc b
    change fderiv ℝ (i ∘ ψ.symm) v b =
      D (mfderiv 𝓘(ℝ,E) I ψ.symm v b) at hh
    have hb := partialChartFrame_symm_apply ψ x hx b
    change B.symm b = mfderiv 𝓘(ℝ,E) I ψ.symm (ψ x) b at hb
    rw [hxv] at hb
    exact hh.trans (congrArg D hb.symm)
  have hJ : J (B.symm a) = B.symm (J' a) := by
    apply B.injective
    rw [B.apply_symm_apply]
    have he := cobordismFixedBoundary_endComplex_derivative (A := A) ψ t hx (B.symm a)
    rw [hxv,← partialChartFrame_toContinuousLinearMap ψ x hx] at he
    change J' (B (B.symm a)) = B (J (B.symm a)) at he
    rw [B.apply_symm_apply] at he
    exact he.symm
  rw [hi a, hi (J' a), ← hJ]
  exact spatialAmbientStructure_apply_inclusion i normalize A.complexStructure hO i.contMDiff
    hNormalize (fun _ _ ↦ hI (mem_range_self _)) hLeft t x (B.symm a)

end NativeChart

section RetainedOverlap

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u₀ : C(ChordInterval × ChordInterval,M)} {Fr : CobordismFixedBoundaryAmbientFrame i u₀}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ Fr.matrix}

omit [I.Boundaryless] in
/-- The complete original retained exterior G/F pair agrees with the
middle Darboux G/F pair on the true buffered overlap, at each ACTUAL
displacement. The only overlap input is equality of the physical map
germs; the coefficients are compared by differentiation and the true
left inverse of the retained section, not assumed equal. -/
theorem retainedExteriorCoefficients_eq_darboux_of_tubeGerm
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞) (Φ : Point × E → E)
    (a : ℝ) (e : E ≃L[ℝ] E) {z : Point} {v : E}
    (hz : z ∈ openStrip) (hvS : e v ∈ ball 0 C.S.radius) (hvT : e v ∈ ball 0 T.radius)
    (hΦ : DifferentiableAt ℝ Φ (z,v)) (hTarget : Φ (z,v) ∈ ψ.target)
    (hInv : (chartFibreFDeriv Φ z v).IsInvertible)
    (he : (fun p : Point × E ↦ C.S.tube (p.1+(a,0),e p.2)) =ᶠ[𝓝 (z,v)] ψ.symm ∘ Φ) :
    let J := cobordismFixedBoundary_endComplex A ψ (z.2,Φ (z,v))
    let D := chartFibreFDeriv Φ z v
    exteriorPrincipal e C.principal (C.background (z+(a,0)),v) = D.inverse.comp (J.comp D) ∧
      exteriorZeroth e C.zerothResidual (C.background (z+(a,0)),v) =
        D.inverse (spatialChartCRResidual Φ (fun _ ↦ J) ds dt z v) := by
  intro J D
  let z' := z+(a,0)
  let χ := cobordismFixedBoundary_physicalFeatures i u₀ Fr.matrix
  let Λ := T.smoothReadout
  let p := (C.background z',e v)
  let q := cobordismFixedBoundary_valueFeature p
  let H := cobordismFixedBoundary_globalReadout Λ q
  let L := e.symm.toContinuousLinearMap.comp H
  let K := spatialAmbientStructure i C.normalize A.complexStructure (z.2,i (ψ.symm (Φ (z,v))))
  let Ξ (w : Point × E) := Λ (χ (w.1+(a,0)),e w.2)
  have hz'O : z' ∈ openStrip := by change (z+(a,0)).2 ∈ Ioo (0 : ℝ) 1; simpa using hz
  have hz'C : z' ∈ closedStrip := Ioo_subset_Icc_self hz'O
  have hz'N : closedStrip ∈ 𝓝 z' := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz'O) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hχ := ((contDiffOn_cobordismFixedBoundary_physicalFeatures i u₀ Fr hu z' hz'C).contDiffAt hz'N).differentiableAt (by simp)
  have hBg : C.background z' = (χ z',fderiv ℝ χ z') := by
    rw [C.background_exact z' hz'C,cobordismFixedBoundary_spatialJetAt,fderivWithin_of_mem_nhds hz'N]
  have hQ : q = (χ z',e v) := by
    simp only [q,p,cobordismFixedBoundary_valueFeature,hBg]
  have hQdom : q ∈ cobordismFixedBoundary_readoutDomain Λ :=
    (C.coefficientDomain ⟨C.background_mem (subset_closure (mem_range_self z')),hvS⟩).1
  have hΛ : DifferentiableAt ℝ Λ (χ z',e v) := T.readout_smooth.differentiable (by simp) _
  have h1 : HasFDerivAt (fun w : Point × E ↦ w.1+(a,0)) (ContinuousLinearMap.fst ℝ Point E) (z,v) :=
    hasFDerivAt_fst.add_const _
  have h2 : HasFDerivAt (fun w : Point × E ↦ e w.2)
      (e.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ Point E)) (z,v) :=
    e.toContinuousLinearMap.hasFDerivAt.comp _ hasFDerivAt_snd
  have hΞ := hΛ.hasFDerivAt.comp (z,v) ((hχ.hasFDerivAt.comp (z,v) h1).prodMk h2)
  change HasFDerivAt Ξ _ (z,v) at hΞ
  have hVert : chartFibreFDeriv Ξ z v = (fiberDerivative Λ q).comp e.toContinuousLinearMap := by
    rw [chartFibreFDeriv_eq_comp_inr hΞ.differentiableAt,hΞ.fderiv,hQ,fiberDerivative]
    ext b
    simp
  have hHorizontal (b : Point) : chartBaseFDeriv Ξ z v b = cobordismFixedBoundary_horizontal Λ p b := by
    rw [chartBaseFDeriv_eq_comp_inl hΞ.differentiableAt,hΞ.fderiv]
    simp [cobordismFixedBoundary_horizontal,cobordismFixedBoundary_valueFeature,p,hBg,χ]
  have hRead : LeftInverse L (chartFibreFDeriv Ξ z v) := by
    intro b
    rw [hVert]
    change e.symm (H (fiberDerivative Λ q (e b))) = b
    rw [cobordismFixedBoundary_globalReadout_left hQdom,e.symm_apply_apply]
  have hT (w : Point) (x : E) : C.S.tube (w,x) = T.tube ((stripParameter w.1,chordParameter w.2),x) := by
    rw [← C.S.compactTube_pullback,C.compactTube_eq]
  have hvNear : ∀ᶠ w : Point × E in 𝓝 (z,v), e w.2 ∈ ball (0 : E) T.radius :=
    (e.continuous.comp continuous_snd).continuousAt.eventually (isOpen_ball.mem_nhds hvT)
  have hEmb : Ξ =ᶠ[𝓝 (z,v)] (i ∘ ψ.symm) ∘ Φ := by
    filter_upwards [he,hvNear] with w hw hvw
    change Λ (χ (w.1+(a,0)),e w.2) = i (ψ.symm (Φ w))
    change C.S.tube (w.1+(a,0),e w.2) = ψ.symm (Φ w) at hw
    rw [← hw,hT]
    exact (T.exact_readout _ _ hvw).symm
  have hι : DifferentiableAt ℝ (i ∘ ψ.symm) (Φ (z,v)) :=
    ((i.contMDiff.contMDiffAt).comp _ ((ψ.symm.contMDiffOn _ hTarget).contMDiffAt
      (ψ.open_target.mem_nhds hTarget))).contDiffAt.differentiableAt (by simp)
  have hK (b : E) : K (fderiv ℝ (i ∘ ψ.symm) (Φ (z,v)) b) =
      fderiv ℝ (i ∘ ψ.symm) (Φ (z,v)) (J b) :=
    ambientStructure_intertwines_actualDarboux A ψ i C.normalize C.O_open C.normalize_smooth
      C.ambientInclusion C.normalize_left z.2 hTarget b
  have hc := coefficients_eq_of_ambient_darboux_germ Ξ Φ (i ∘ ψ.symm) J K L z v
    hΦ hι hEmb hK hInv hRead
  have hTimed : cobordismFixedBoundary_timedValue Λ p = (z.2,i (ψ.symm (Φ (z,v)))) := by
    rw [show p = (C.background z',e v) from rfl,C.finiteState_timedValue z' hz'C (e v) hvT,← hT]
    rw [show C.S.tube (z',e v) = ψ.symm (Φ (z,v)) from he.eq_of_nhds]
    simp only [z',Prod.snd_add,add_zero]
  constructor
  · rw [exteriorPrincipal,C.principal_eq]
    unfold cobordismFixedBoundary_principal
    rw [hTimed,← hc.1,hVert]
    simp only [L,K,p,q,H,ContinuousLinearMap.comp_assoc]
    rfl
  · rw [exteriorZeroth,C.zerothResidual_eq]
    unfold cobordismFixedBoundary_zerothResidual
    rw [hTimed,← hc.2]
    simp only [spatialChartCRResidual,hHorizontal,L,K,p,q,H,ContinuousLinearMap.comp_apply]
    rfl

omit [I.Boundaryless] in
/-- The selected original sections have zero zeroth residual at zero
on both translated exteriors. Alignment does not alter this literal
value, and no smallness premise is used. -/
theorem retainedExteriorZeroth_zero
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
    (a : ℝ) (e : E ≃L[ℝ] E) {z : Point} (hz : z ∈ closedStrip) :
    exteriorZeroth e C.zerothResidual (C.background (z+(a,0)),0) = 0 := by
  have hz' : z+(a,0) ∈ closedStrip := by
    change (z+(a,0)).2 ∈ Icc (0 : ℝ) 1
    simpa using hz
  have h := C.baseResidual_zero (z+(a,0)) hz'
  unfold exteriorZeroth
  rw [map_zero,C.zerothResidual_eq,h,map_zero]

end RetainedOverlap

section BufferedPhysicalOverlap

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
  (eL eR : E ≃L[ℝ] E) (ℓ r : ℝ)
local notation "Wide" => Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1)

/-- The selected left overlap has the exact physical equality of germs
needed by the coefficient comparison. It is the literal nonlinear tube
on the plateau and holds for every admissible displacement. -/
theorem leftExterior_tubeGerm_on_open_patch (U : Set Point) (hU : IsOpen U)
    (hL : ∀ w ∈ U, ∀ b ∈ ball (0 : E) r, w.1 ≤ -1 →
      (DirectSplice.fibreJacobian ψ S T ℓ w).1.IsInvertible ∧ S.tube (w+(ℓ,0),eL b) ∈ ψ.source)
    {z : Point} {v : E} (hz : z ∈ U) (hv : v ∈ ball 0 r) (hs : z.1 < -1) :
    (fun p : Point × E ↦ S.tube (p.1+(ℓ,0),eL p.2)) =ᶠ[𝓝 (z,v)] ψ.symm ∘ (fun p : Point × E ↦ DirectSplice.coordinate ψ S T eL eR ℓ p.1 p.2) := by
  have hW : IsOpen (U ×ˢ ball (0 : E) r) := hU.prod isOpen_ball
  have hN := hW.mem_nhds (show (z,v) ∈ U ×ˢ ball (0 : E) r from ⟨hz,hv⟩)
  have hNear : ∀ᶠ p : Point × E in 𝓝 (z,v), p.1.1 < -1 :=
    (continuous_fst.comp continuous_fst).continuousAt.eventually_lt continuousAt_const hs
  filter_upwards [hN,hNear] with w hw hsw
  have h := hL w.1 hw.1 w.2 hw.2 hsw.le
  change S.tube (w.1+(ℓ,0),eL w.2) = ψ.symm (DirectSplice.coordinate ψ S T eL eR ℓ w.1 w.2)
  rw [DirectSplice.coordinate_left_plateau ψ S T eL eR ℓ w.2 hsw.le h.1]
  exact (ψ.toPartialEquiv.left_inv h.2).symm

/-- The corresponding right buffered agreement uses the same fixed
chosen Darboux chart and the original right translated fibre. -/
theorem rightExterior_tubeGerm_on_open_patch (U : Set Point) (hU : IsOpen U)
    (hR : ∀ w ∈ U, ∀ b ∈ ball (0 : E) r, 1 ≤ w.1 →
      (DirectSplice.fibreJacobian ψ S T ℓ w).2.IsInvertible ∧ T.tube (w-(ℓ,0),eR b) ∈ ψ.source)
    {z : Point} {v : E} (hz : z ∈ U) (hv : v ∈ ball 0 r) (hs : 1 < z.1) :
    (fun p : Point × E ↦ T.tube (p.1-(ℓ,0),eR p.2)) =ᶠ[𝓝 (z,v)] ψ.symm ∘ (fun p : Point × E ↦ DirectSplice.coordinate ψ S T eL eR ℓ p.1 p.2) := by
  have hW : IsOpen (U ×ˢ ball (0 : E) r) := hU.prod isOpen_ball
  have hN := hW.mem_nhds (show (z,v) ∈ U ×ˢ ball (0 : E) r from ⟨hz,hv⟩)
  have hNear : ∀ᶠ p : Point × E in 𝓝 (z,v), 1 < p.1.1 :=
    continuousAt_const.eventually_lt (continuous_fst.comp continuous_fst).continuousAt hs
  filter_upwards [hN,hNear] with w hw hsw
  have h := hR w.1 hw.1 w.2 hw.2 hsw.le
  change T.tube (w.1-(ℓ,0),eR w.2) = ψ.symm (DirectSplice.coordinate ψ S T eL eR ℓ w.1 w.2)
  rw [DirectSplice.coordinate_right_plateau ψ S T eL eR ℓ w.2 hsw.le h.1]
  exact (ψ.toPartialEquiv.left_inv h.2).symm

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The actual two exterior zero Jacobians are the finite feature fibre
derivatives also at the time edges. The germs differentiate only in the
fibre, so no extension of a time-boundary derivative is assumed. -/
theorem fibreJacobian_eq_finiteFeature_readback
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Point → X) (R : Point → Y) (F₀ : X × E → E) (F₁ : Y × E → E)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hL : ∀ s x, x ∈ ball (0 : E) r₀ → F₀ (L s,x) = S.coordinateTube ψ (s,x))
    (hR : ∀ s x, x ∈ ball (0 : E) r₁ → F₁ (R s,x) = T.coordinateTube ψ (s,x))
    (z : Point)
    (hD₀ : DifferentiableAt ℝ F₀ (L (z+(ℓ,0)),0))
    (hD₁ : DifferentiableAt ℝ F₁ (R (z-(ℓ,0)),0)) :
    DirectSplice.fibreJacobian ψ S T ℓ z =
      (fiberDerivative F₀ (L (z+(ℓ,0)),0),fiberDerivative F₁ (R (z-(ℓ,0)),0)) := by
  let q := spatialSpliceMiddleFeature L R ℓ z
  have he₀ : (fun x : E ↦ S.coordinateTube ψ (z+(ℓ,0),x)) =ᶠ[𝓝 0]
      fun x : E ↦ F₀ (q.1,x) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₀)] with x hx
    exact (hL _ x hx).symm
  have he₁ : (fun x : E ↦ T.coordinateTube ψ (z-(ℓ,0),x)) =ᶠ[𝓝 0]
      fun x : E ↦ F₁ (q.2.1,x) := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr₁)] with x hx
    exact (hR _ x hx).symm
  exact Prod.ext (he₀.fderiv_eq.trans (hasFDerivAt_fiberDerivative F₀ hD₀).fderiv)
    (he₁.fderiv_eq.trans (hasFDerivAt_fiberDerivative F₁ hD₁).fderiv)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- Actual middle spatial coordinates are the finite feature splice of
both original readouts, including displaced (not just zero) points. The
fibre Jacobian alignment is derived by differentiating the exact original
readback on the same component balls. -/
theorem coordinate_eq_finiteFeature_readback
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Point → X) (R : Point → Y) (F₀ : X × E → E) (F₁ : Y × E → E)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hL : ∀ s x, x ∈ ball (0 : E) r₀ → F₀ (L s,x) = S.coordinateTube ψ (s,x))
    (hR : ∀ s x, x ∈ ball (0 : E) r₁ → F₁ (R s,x) = T.coordinateTube ψ (s,x))
    (z : Point) (v : E)
    (hD₀ : DifferentiableAt ℝ F₀ (L (z+(ℓ,0)),0))
    (hD₁ : DifferentiableAt ℝ F₁ (R (z-(ℓ,0)),0))
    (h₀ : (compactChordSpliceLeft F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,v)).2 ∈ ball 0 r₀)
    (h₁ : (compactChordSpliceRight F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,v)).2 ∈ ball 0 r₁) :
    DirectSplice.coordinate ψ S T eL eR ℓ z v =
      compactChordSplice F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,v) := by
  let q := spatialSpliceMiddleFeature L R ℓ z
  have he := fibreJacobian_eq_finiteFeature_readback ψ S T ℓ L R F₀ F₁ hr₀ hr₁ hL hR z hD₀ hD₁
  have hK₀ := congrArg Prod.fst he
  have hK₁ := congrArg Prod.snd he
  have hJ : DirectSplice.movingFrame ψ S T eL eR ℓ z =
      compactChordSpliceJacobian F₀ F₁ eL eR q := by
    unfold DirectSplice.movingFrame
    rw [hK₀,hK₁,StripGluing.cutoff_neg]
    rfl
  unfold DirectSplice.coordinate
  dsimp only
  rw [hK₀,hK₁,hJ,StripGluing.cutoff_neg]
  change q.2.2 • S.coordinateTube ψ (z+(ℓ,0),(compactChordSpliceLeft F₀ F₁ eL eR (q,v)).2) +
    (1-q.2.2) • T.coordinateTube ψ (z-(ℓ,0),(compactChordSpliceRight F₀ F₁ eL eR (q,v)).2) = _
  rw [← hL _ _ h₀,← hR _ _ h₁]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The selected middle feature identity on the valid displacement ball
is usable as an equality of germs at every active open-strip point. Hence
all first derivative comparisons are at the actual displaced tube. -/
theorem finiteFeature_coordinate_germ_on_buffer
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L : Point → X) (R : Point → Y) (F₀ : X × E → E) (F₁ : Y × E → E)
    {r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (hr₁ : 0 < r₁)
    (hL : ∀ s x, x ∈ ball (0 : E) r₀ → F₀ (L s,x) = S.coordinateTube ψ (s,x))
    (hR : ∀ s x, x ∈ ball (0 : E) r₁ → F₁ (R s,x) = T.coordinateTube ψ (s,x))
    (hD₀ : ∀ z ∈ Wide, DifferentiableAt ℝ F₀ (L (z+(ℓ,0)),0))
    (hD₁ : ∀ z ∈ Wide, DifferentiableAt ℝ F₁ (R (z-(ℓ,0)),0))
    (hFibre : ∀ z ∈ Wide, ∀ v ∈ ball (0 : E) r,
      (compactChordSpliceLeft F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,v)).2 ∈ ball 0 r₀ ∧
      (compactChordSpliceRight F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ z,v)).2 ∈ ball 0 r₁)
    {z : Point} {v : E} (hz : z ∈ Wide) (hv : v ∈ ball 0 r) :
    (fun p : Point × E ↦ DirectSplice.coordinate ψ S T eL eR ℓ p.1 p.2) =ᶠ[𝓝 (z,v)]
      (fun p ↦ compactChordSplice F₀ F₁ eL eR (spatialSpliceMiddleFeature L R ℓ p.1,p.2)) := by
  have hW : IsOpen (Wide ×ˢ ball (0 : E) r) := (isOpen_Ioo.prod isOpen_Ioo).prod isOpen_ball
  have hN := hW.mem_nhds (show (z,v) ∈ Wide ×ˢ ball (0 : E) r from ⟨hz,hv⟩)
  filter_upwards [hN] with w hw
  exact coordinate_eq_finiteFeature_readback ψ S T eL eR ℓ L R F₀ F₁ hr₀ hr₁ hL hR w.1 w.2
    (hD₀ w.1 hw.1) (hD₁ w.1 hw.1) (hFibre w.1 hw.1 w.2 hw.2).1 (hFibre w.1 hw.1 w.2 hw.2).2

end BufferedPhysicalOverlap

section MiddleReadout

variable {Z E : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A finite-feature representation of the actual Darboux tube on a
neighbourhood determines all its ordinary first jets. This transfers the
middle finite coefficients to the same G/F used by the exterior lemma. -/
theorem middleCoefficients_eq_darboux_of_featureGerm
    (Λ : Z × E → E) (J : ℝ × E → E →L[ℝ] E)
    (q : Point → Z) (Φ : Point × E → E) {z : Point} {v : E}
    (hq : DifferentiableAt ℝ q z) (hΛ : DifferentiableAt ℝ Λ (q z,v))
    (he : Φ =ᶠ[𝓝 (z,v)] (fun p ↦ Λ (q p.1,p.2))) :
    let J₀ := J (z.2,Φ (z,v))
    let V := chartFibreFDeriv Φ z v
    TimedCoefficients.principal Λ J ((z.2,q z,fderiv ℝ q z),v) = V.inverse.comp (J₀.comp V) ∧
      TimedCoefficients.zeroth Λ J ((z.2,q z,fderiv ℝ q z),v) =
        V.inverse (spatialChartCRResidual Φ (fun _ ↦ J₀) ds dt z v) := by
  intro J₀ V
  let P (p : Point × E) := Λ (q p.1,p.2)
  have hP : DifferentiableAt ℝ P (z,v) :=
    hΛ.comp (z,v) ((hq.comp (z,v) differentiableAt_fst).prodMk differentiableAt_snd)
  have hΦ := hP.congr_of_eventuallyEq he
  have hV : chartFibreFDeriv P z v = V := by
    rw [chartFibreFDeriv_eq_comp_inr hP,show V = chartFibreFDeriv Φ z v from rfl,
      chartFibreFDeriv_eq_comp_inr hΦ,he.fderiv_eq]
  have hH : chartBaseFDeriv P z v = chartBaseFDeriv Φ z v := by
    rw [chartBaseFDeriv_eq_comp_inl hP,chartBaseFDeriv_eq_comp_inl hΦ,he.fderiv_eq]
  have hJ : J (z.2,P (z,v)) = J₀ :=
    congrArg (fun x ↦ J (z.2,x)) he.eq_of_nhds.symm
  have h := TimedCoefficients.timedCoefficients_eq_actual Λ J q hΛ hq
  change _ = (chartFibreFDeriv P z v).inverse.comp
    ((J (z.2,P (z,v))).comp (chartFibreFDeriv P z v)) ∧
    _ = (chartFibreFDeriv P z v).inverse
      (spatialChartCRResidual P (fun y ↦ J (z.2,y)) ds dt z v) at h
  rw [hV,hJ] at h
  refine ⟨h.1,h.2.trans ?_⟩
  unfold spatialChartCRResidual
  dsimp only
  rw [hH,hJ]

omit [FiniteDimensional ℝ E] in
/-- At zero displacement the finite middle zeroth coefficient is
literally the original coordinate source, in the computed frame. The
germ is the equality of the actual zero tube with the original preglue. -/
theorem middleZeroth_eq_actualCentreOffset
    (Λ : Z × E → E) (J : ℝ × E → E →L[ℝ] E)
    (q : Point → Z) (Φ : Point × E → E) (source : Point → E) (G : E →L[ℝ] E)
    {z : Point} (hq : DifferentiableAt ℝ q z) (hΛ : DifferentiableAt ℝ Λ (q z,0))
    (hFeature : Φ =ᶠ[𝓝 (z,(0 : E))] (fun p ↦ Λ (q p.1,p.2)))
    (hBase : (fun p ↦ Φ (p,(0 : E))) =ᶠ[𝓝 z] source)
    (hG : chartFibreFDeriv Φ z 0 = G) :
    TimedCoefficients.zeroth Λ J ((z.2,q z,fderiv ℝ q z),0) = G.inverse
      (fderiv ℝ source z ds + J (z.2,source z) (fderiv ℝ source z dt)) := by
  have h := (middleCoefficients_eq_darboux_of_featureGerm Λ J q Φ hq hΛ hFeature).2
  change _ = (chartFibreFDeriv Φ z 0).inverse
    (spatialChartCRResidual Φ (fun _ ↦ J (z.2,Φ (z,0))) ds dt z 0) at h
  rw [h,hG]
  unfold spatialChartCRResidual chartBaseFDeriv
  rw [hBase.fderiv_eq,hBase.eq_of_nhds]

end MiddleReadout

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.coefficients_eq_of_ambient_darboux_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.coefficients_eq_of_ambient_darboux_germ

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retainedExteriorCoefficients_eq_darboux_of_tubeGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.retainedExteriorCoefficients_eq_darboux_of_tubeGerm

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.fibreJacobian_eq_finiteFeature_readback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.fibreJacobian_eq_finiteFeature_readback

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.middleCoefficients_eq_darboux_of_featureGerm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.middleCoefficients_eq_darboux_of_featureGerm

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.middleZeroth_eq_actualCentreOffset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.middleZeroth_eq_actualCentreOffset
