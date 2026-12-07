module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryMiddleCoefficientData
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryCoefficientAssembly
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryOffset

/-! Assemble the coefficient section on the literal retained cylindrical
preglue. Both exterior section data, their clocks and frames, the
computed finite middle chart and actual zero-state residual all remain
fixed. No stationary solution is assumed at the preglued centre. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5900000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "Wide" => Set.prod (Ioo (-2 : ℝ) 2) (Ioo (0 : ℝ) 1)
local notation "Band" => Set.prod (Icc (-(7/4) : ℝ) (7/4)) (Icc (0 : ℝ) 1)
local notation "ds" => ((1,0) : Point)
local notation "dt" => ((0,1) : Point)
local instance sectionFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E W Z H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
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
  (ℓ : ℝ) (B : Bool → Submodule ℝ E)

local notation "P" => DirectSplice.tracePlanes ψ C₀.S C₁.S eL eR B ℓ
set_option quotPrecheck false in
local notation "Φ" => (fun p : Point × E ↦ DirectSplice.coordinate ψ C₀.S C₁.S eL eR ℓ p.1 p.2)
local notation "Γ" => DirectSplice.movingFrame ψ C₀.S C₁.S eL eR ℓ
local notation "Dom" => StripW1p δ P 4
local notation "Target" => StripLp (E := E) 4
local notation "Erect" => E →L[ℝ] E

omit [I.Boundaryless] in
/-- The non-solution section of the retained preglue on its actual
completed trace carrier. The middle model is the physical G/F pair
computed by `exists_retainedMiddleCoefficientData`. Both literal
exterior coefficients and their displaced overlap identities are
constructed here from the retained original sections. -/
theorem exists_retainedCylindricalSplice_completedEquation
    (S : SpatialStripTube I (M := M) δ P)
    (hTube : S.tube = DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u₀) closedStrip)
    (hv : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap v₀) closedStrip)
    (hRad₀ : MapsTo eL (ball (0 : E) S.radius) (ball 0 C₀.S.radius ∩ ball 0 T₀.radius))
    (hRad₁ : MapsTo eR (ball (0 : E) S.radius) (ball 0 C₁.S.radius ∩ ball 0 T₁.radius))
    (hL : ∀ w ∈ Wide, ∀ b ∈ ball (0 : E) S.radius, w.1 ≤ -1 →
      (DirectSplice.fibreJacobian ψ C₀.S C₁.S ℓ w).1.IsInvertible ∧ C₀.S.tube (w+(ℓ,0),eL b) ∈ ψ.source)
    (hR : ∀ w ∈ Wide, ∀ b ∈ ball (0 : E) S.radius, 1 ≤ w.1 →
      (DirectSplice.fibreJacobian ψ C₀.S C₁.S ℓ w).2.IsInvertible ∧ C₁.S.tube (w-(ℓ,0),eR b) ∈ ψ.source)
    (hZeroChart : ∀ z ∈ openStrip, z.1 ∈ Icc (-1 : ℝ) 1 →
      C₀.S.tube (z+(ℓ,0),0) ∈ ψ.source ∧ C₁.S.tube (z-(ℓ,0),0) ∈ ψ.source)
    (hΦ : ContDiffOn ℝ ∞ Φ (Wide ×ˢ ball 0 S.radius))
    (m : Point →ᵇ Z) {U : Set Z} (hU : IsOpen U) (hm : m ∈ boundedCompositionDomain U)
    (G : Z × E → Erect) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius)) (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hMiddle : ∀ z ∈ openStrip, z.1 ∈ Icc (-(7/4) : ℝ) (7/4) → ∀ v ∈ ball (0 : E) S.radius,
      let V := chartFibreFDeriv Φ z v
      let J₀ := cobordismFixedBoundary_endComplex A ψ (z.2,Φ (z,v))
      Φ (z,v) ∈ ψ.target ∧ V.IsInvertible ∧
      G (m z,v) = V.inverse.comp (J₀.comp V) ∧
      F (m z,v) = V.inverse (spatialChartCRResidual Φ (fun _ ↦ J₀) ds dt z v))
    (offset : Target)
    (hOffset : (offset : Point → E) =ᵐ[ν]
      DirectResidual.movingWeightedOffset A ψ (fun z ↦ Φ (z,(0 : E))) Γ δ) :
    let l := shiftedCoefficientBackground C₀.background ℓ
    let r := shiftedCoefficientBackground C₁.background (-ℓ)
    let J := literalPiecewiseCoefficient l m r (exteriorPrincipal eL C₀.principal) G (exteriorPrincipal eR C₁.principal)
    let K := literalPiecewiseCoefficient l m r (exteriorZeroth eL C₀.zerothResidual) F (exteriorZeroth eR C₁.zerothResidual)
    ∃ B₀ : Dom → Target, ∃ D : Dom →L[ℝ] Target,
      S.tube = DirectSplice.tube ψ C₀.S C₁.S eL eR ℓ ∧ B₀ 0 = offset ∧ ContDiffOn ℝ ∞ B₀ S.region ∧ HasFDerivAt B₀ D 0 ∧
      (∀ b : Dom, D b =ᵐ[ν] fun z ↦ (b.val z).2.1 + J z 0 (b.val z).2.2 +
        fderiv ℝ (K z) 0 (b.val z).1) ∧
      (∀ b ∈ S.region, B₀ b =ᵐ[ν] fun z ↦ (b.val z).2.1 +
        J z (S.fullBoundedValue b z) (b.val z).2.2 + Real.exp (δ*|z.1|) • K z (S.fullBoundedValue b z)) ∧
      ∃ M₀ : Lp (E × E × E →L[ℝ] E) ∞ ν,
        D = stripJetOperator δ P 4 M₀ ∧
        (∀ᵐ z ∂ν, ∀ j : E × E × E,
          M₀ z j = j.2.1 + J z 0 j.2.2 + fderiv ℝ (K z) 0 j.1) ∧
        ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) S.radius,
          let β := stitchedCoefficientBackground l m r
          stitchedCoefficient (exteriorPrincipal eL C₀.principal) G
            (exteriorPrincipal eR C₁.principal) (β z,v) = J z v ∧
          stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) F
            (exteriorZeroth eR C₁.zerothResidual) (β z,v) = K z v := by
  intro l r J K
  let _ : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ (Point →L[ℝ] CobordismFixedBoundaryFeatures E W) := ContinuousLinearMap.finiteDimensional
  let _ : ProperSpace (CobordismFixedBoundarySpatialJets E W) :=
    FiniteDimensional.proper ℝ (CobordismFixedBoundarySpatialJets E W)
  let _ : ProperSpace E := FiniteDimensional.proper ℝ E
  have hL₀ := exteriorCoefficients_contDiffOn eL C₀.principal C₀.zerothResidual
    (fun z hz ↦ (hRad₀ hz).1) C₀.principal_smooth C₀.zerothResidual_smooth
  have hL₁ := exteriorCoefficients_contDiffOn eR C₁.principal C₁.zerothResidual
    (fun z hz ↦ (hRad₁ hz).1) C₁.principal_smooth C₁.zerothResidual_smooth
  have hWide (z : Point) (hz : z ∈ openStrip) (hs : z.1 ∈ Ioo (-(7/4) : ℝ) (7/4)) : z ∈ Wide :=
    ⟨⟨by linarith [hs.1],by linarith [hs.2]⟩,hz⟩
  have hLM (z : Point) (hz : z ∈ openStrip) (hs : z.1 < -1)
      (hband : z.1 ∈ Ioo (-(7/4) : ℝ) (7/4)) (x : E) (hx : x ∈ ball 0 S.radius) :
      G (m z,x) = exteriorPrincipal eL C₀.principal (l z,x) ∧
        F (m z,x) = exteriorZeroth eL C₀.zerothResidual (l z,x) := by
    have hw := hWide z hz hband
    have hMid := hMiddle z hz (Ioo_subset_Icc_self hband) x hx
    have hh : (z,x) ∈ Wide ×ˢ ball (0 : E) S.radius := ⟨hw,hx⟩
    have hD := ((hΦ _ hh).contDiffAt
      (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_ball).mem_nhds hh)).differentiableAt (by simp)
    have he := leftExterior_tubeGerm_on_open_patch ψ C₀.S C₁.S eL eR ℓ S.radius Wide
      (isOpen_Ioo.prod isOpen_Ioo) hL hw hx hs
    have hCoeff := retainedExteriorCoefficients_eq_darboux_of_tubeGerm C₀ hu ψ Φ ℓ eL hz
      (hRad₀ hx).1 (hRad₀ hx).2 hD hMid.1 hMid.2.1 he
    exact ⟨hMid.2.2.1.trans hCoeff.1.symm,hMid.2.2.2.trans hCoeff.2.symm⟩
  have hRM (z : Point) (hz : z ∈ openStrip) (hs : 1 < z.1)
      (hband : z.1 ∈ Ioo (-(7/4) : ℝ) (7/4)) (x : E) (hx : x ∈ ball 0 S.radius) :
      G (m z,x) = exteriorPrincipal eR C₁.principal (r z,x) ∧
        F (m z,x) = exteriorZeroth eR C₁.zerothResidual (r z,x) := by
    have hw := hWide z hz hband
    have hMid := hMiddle z hz (Ioo_subset_Icc_self hband) x hx
    have hh : (z,x) ∈ Wide ×ˢ ball (0 : E) S.radius := ⟨hw,hx⟩
    have hD := ((hΦ _ hh).contDiffAt
      (((isOpen_Ioo.prod isOpen_Ioo).prod isOpen_ball).mem_nhds hh)).differentiableAt (by simp)
    have he := rightExterior_tubeGerm_on_open_patch ψ C₀.S C₁.S eL eR ℓ S.radius Wide
      (isOpen_Ioo.prod isOpen_Ioo) hR hw hx hs
    have he' : (fun p : Point × E ↦ C₁.S.tube (p.1+(-ℓ,0),eR p.2)) =ᶠ[𝓝 (z,x)] ψ.symm ∘ Φ := by
      have hNeg : -((ℓ,0) : Point) = ((-ℓ,0) : Point) := Prod.ext rfl (by change -(0 : ℝ) = 0; exact neg_zero)
      filter_upwards [he] with p hp
      change C₁.S.tube (p.1-(ℓ,0),eR p.2) = _ at hp
      rw [sub_eq_add_neg,hNeg] at hp
      exact hp
    have hCoeff := retainedExteriorCoefficients_eq_darboux_of_tubeGerm C₁ hv ψ Φ (-ℓ) eR hz
      (hRad₁ hx).1 (hRad₁ hx).2 hD hMid.1 hMid.2.1 he'
    exact ⟨hMid.2.2.1.trans hCoeff.1.symm,hMid.2.2.2.trans hCoeff.2.symm⟩
  have hM : ∀ᵐ z ∂ν, z ∈ Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1) →
      offset z = Real.exp (δ*|z.1|) • F (m z,0) := by
    filter_upwards [hOffset] with z hE hz
    have hzS : z.1 ∈ Icc (-(7/4) : ℝ) (7/4) := ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
    have hMid := hMiddle z hz.2 hzS 0 (mem_ball_self S.radius_pos)
    have hQ := hZeroChart z hz.2 hz.1
    have hV : chartFibreFDeriv Φ z 0 = Γ z :=
      (DirectSplice.hasFDerivAt_coordinate_zero ψ C₀.S C₁.S eL eR ℓ
        (Ioo_subset_Icc_self hz.2) hQ.1 hQ.2).fderiv
    rw [hE,DirectResidual.movingWeightedOffset,indicator_of_mem hz,hMid.2.2.2,hV]; rfl
  have hOut : ∀ᵐ z ∂ν, z ∉ Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1) → offset z = 0 := by
    filter_upwards [hOffset] with z hz h
    rw [hz,DirectResidual.movingWeightedOffset,indicator_of_notMem h]
  have he := literalPiecewiseCentreOffset_readback l m r (exteriorZeroth eL C₀.zerothResidual) F
    (exteriorZeroth eR C₁.zerothResidual) δ offset
    (fun z hz _ ↦ by simpa only [l,shiftedCoefficientBackground_apply] using
      retainedExteriorZeroth_zero C₀ ℓ eL (Ioo_subset_Icc_self hz))
    (fun z hz _ ↦ by simpa only [r,shiftedCoefficientBackground_apply] using
      retainedExteriorZeroth_zero C₁ (-ℓ) eR (Ioo_subset_Icc_self hz)) hM hOut
  have hAdL : l ∈ boundedCompositionDomain C₀.U := by
    change shiftedCoefficientBackground C₀.background ℓ ∈ boundedCompositionDomain C₀.U
    exact shiftedCoefficientBackground_admissible (X := CobordismFixedBoundarySpatialJets E W)
      C₀.background ℓ (U := C₀.U) C₀.background_mem
  have hAdR : r ∈ boundedCompositionDomain C₁.U := by
    change shiftedCoefficientBackground C₁.background (-ℓ) ∈ boundedCompositionDomain C₁.U
    exact shiftedCoefficientBackground_admissible (X := CobordismFixedBoundarySpatialJets E W)
      C₁.background (-ℓ) (U := C₁.U) C₁.background_mem
  obtain ⟨Smap,D,hEq⟩ := exists_literalPiecewise_spatialOffsetSection S l m r C₀.U_open hU C₁.U_open
    hAdL hm hAdR
    (exteriorPrincipal eL C₀.principal) G (exteriorPrincipal eR C₁.principal)
    (exteriorZeroth eL C₀.zerothResidual) F (exteriorZeroth eR C₁.zerothResidual)
    hL₀ ⟨hG,hF⟩ hL₁ hLM hRM offset he
  obtain ⟨h0,hSmooth,hD,hJet,hState,M₀,hOp,hSymbol⟩ := hEq
  refine ⟨Smap,D,hTube,h0,hSmooth,hD,hJet,hState,M₀,hOp,hSymbol,?_⟩
  intro z hz x hx
  exact ⟨stitchedCoefficient_eq_literalPiecewise l m r _ _ _ z x
    (fun h₀ h₁ ↦ (hLM z hz h₀ h₁ x hx).1) (fun h₀ h₁ ↦ (hRM z hz h₀ h₁ x hx).1),
    stitchedCoefficient_eq_literalPiecewise l m r _ _ _ z x
    (fun h₀ h₁ ↦ (hLM z hz h₀ h₁ x hx).2) (fun h₀ h₁ ↦ (hRM z hz h₀ h₁ x hx).2)⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retainedCylindricalSplice_completedEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.exists_retainedCylindricalSplice_completedEquation
