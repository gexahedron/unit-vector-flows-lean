module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSymbolContinuity
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardResidualTransport
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardResidualModel
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardSymbolContinuity

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Joint continuity of the literal completed nonlinear cylindrical
residual, pulled through the continuous gauge on the original phase
source. Exact background and offset are the only parameter fields,
with no arbitrary replacement by a similar solution. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualReadout JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.ForwardExactResidualModel

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 130000

attribute [local irreducible] ForwardExactResidualModel.equation

local instance forwardResidualFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => ((volume.restrict openStrip : Measure Point))

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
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
  (B : Bool → Submodule ℝ E)

local notation "S" => (C₀.S)
local notation "T" => (C₁.S)
local notation "left" => (cobordismFixedBoundary_physicalFeatures i u₀ Fr₀.matrix)
local notation "right" => (cobordismFixedBoundary_physicalFeatures i v₀ Fr₁.matrix)
local notation "Feat" => (CobordismFixedBoundaryFeatures E W)
local notation "PairFeature" => (Feat × Feat × ℝ)
local notation "TimedJet" => (ℝ × (PairFeature × (Point →L[ℝ] PairFeature)))
local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S T eL eR B ℓ)
local notation "Φ" ℓ:max => (DirectSplice.coordinate ψ S T eL eR ℓ)
local notation "Γ" ℓ:max => (DirectSplice.movingFrame ψ S T eL eR ℓ)
local notation "Dom" ℓ:max => (StripW1p δ (P ℓ) 4)
local notation "Target" => (StripLp (E := E) 4)
local notation "ClosedBuffer" => (Set.prod (Icc (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Middle" => (Set.prod (Ioo (-2 : ℝ) 2) (Icc (0 : ℝ) 1))
local notation "Window" => (Set.prod (Icc (-1 : ℝ) 1) (Ioo (0 : ℝ) 1))

local notation "Jet" => (E × E × E)
local notation "Raw" => (Lp Jet 4 ν)
local notation "Symbol" => (Lp (Jet →L[ℝ] E) (⊤ : ℝ≥0∞) ν)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)

private def cylDs : Raw →L[ℝ] Target :=
  (((ContinuousLinearMap.fst ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).compLpL 4 ν)

private def cylDt : Raw →L[ℝ] Target :=
  (((ContinuousLinearMap.snd ℝ E E).comp
    (ContinuousLinearMap.snd ℝ E (E × E))).compLpL 4 ν)

private def cylValue : Raw →L[ℝ] Target :=
  (ContinuousLinearMap.fst ℝ E (E × E)).compLpL 4 ν

/-- On one common fixed source set, the actual transported retained
equation is jointly continuous. The factored zeroth order term is
exactly its original weighted residual minus its own weighted centre
offset; one uses the SAME physical values from the moving gauge to
prove equality. No continuity of the chosen zeros is assumed. -/
theorem continuousOn_cylindrical_retainedEquation_of_exactBackground
    {α : Type} [TopologicalSpace α] (len : α → ℝ) {a₀ : α} (hδ : 0 ≤ δ)
    (Q : ContinuousWeightedSourceGaugeFamily (fun p ↦ P (len p)) a₀)
    (Ubase : SpatialStripTube I (M := M) δ (P (len a₀)))
    {F₀ F₁ : Feat × E → E} {ρ : ℝ} (hρ : 0 < ρ)
    (m : Q.neighborhood → Point →ᵇ TimedJet) (offset : Q.neighborhood → Target)
    (M₀ : Q.neighborhood → Symbol)
    (U : ∀ p : Q.neighborhood, SpatialStripTube I (M := M) δ (P (len p.val)))
    (E₀ : ∀ p : Q.neighborhood, Dom (len p.val) → Target)
    (D : ∀ p : Q.neighborhood, Dom (len p.val) →L[ℝ] Target)
    (hPack : ∀ p : Q.neighborhood, RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ (len p.val) ρ
      (U p) (m p) (offset p) (E₀ p) (D p) (M₀ p))
    (O : Set Whole) (hO : IsOpen O) (W₀ : Set Q.neighborhood) (K : Set (Dom (len a₀)))
    (h0 : ∀ p, (0 : Dom (len p.val)) ∈ (U p).region)
    (hOff : Continuous offset) :
    let Λ := compactChordSplice F₀ F₁ eL eR
    let G := stitchedCoefficient (exteriorPrincipal eL C₀.principal) (TimedCoefficients.principal Λ Jc)
      (exteriorPrincipal eR C₁.principal)
    let F := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual) (TimedCoefficients.zeroth Λ Jc)
      (exteriorZeroth eR C₁.zerothResidual)
    let βold (p : Q.neighborhood) : Point →ᵇ Whole := stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets)
      (shiftedCoefficientBackground (X := Jets) C₀.background (len p.val)) (m p)
      (shiftedCoefficientBackground (X := Jets) C₁.background (-(len p.val)))
    ContDiffOn ℝ ∞ G (O ×ˢ ball 0 ρ) → ContDiffOn ℝ ∞ F (O ×ˢ ball 0 ρ) →
    ∀ β : Q.neighborhood → Point →ᵇ Whole, (∀ p, EqOn (β p) (βold p) openStrip) →
    Continuous β → (∀ p, β p ∈ boundedCompositionDomain O) →
    (∀ p ∈ W₀, ∀ x ∈ K, ‖valueReader Q Ubase p x‖ < ρ) →
    (∀ p ∈ W₀, ∀ x ∈ K, (Q.gauge p).sourceEquiv δ hδ 4 x ∈ (U p).region) →
    ContinuousOn (fun p : Q.neighborhood × Dom (len a₀) ↦
      E₀ p.1 ((Q.gauge p.1).sourceEquiv δ hδ 4 p.2)) (W₀ ×ˢ K) := by
  intro Λ G F βold hG hF β hβRead hβ hRange hValue hRegion
  let : FiniteDimensional ℝ (E →L[ℝ] W) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] Feat) := ContinuousLinearMap.finiteDimensional
  let : FiniteDimensional ℝ (Point →L[ℝ] PairFeature) := ContinuousLinearMap.finiteDimensional
  let : ProperSpace Whole := FiniteDimensional.proper ℝ Whole
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let H := fiberHadamardFactor F
  have hH : ContDiffOn ℝ ∞ H (O ×ˢ ball (0 : E) ρ) :=
    contDiffOn_fiberHadamardFactor hO isOpen_ball (convex_ball _ _) (mem_ball_self hρ) hF
  let R : Q.neighborhood → Dom (len a₀) →L[ℝ] Raw := rawReader Q
  let V : Q.neighborhood → Dom (len a₀) →L[ℝ] (Point →ᵇ E) := valueReader Q Ubase
  let Ds : Q.neighborhood → Dom (len a₀) →L[ℝ] Target := fun p ↦ cylDs.comp (R p)
  let Dt : Q.neighborhood → Dom (len a₀) →L[ℝ] Target := fun p ↦ cylDt.comp (R p)
  let Dv : Q.neighborhood → Dom (len a₀) →L[ℝ] Target := fun p ↦ cylValue.comp (R p)
  let f : Q.neighborhood → Dom (len a₀) → Target :=
    equation β V Ds Dt Dv offset G H O ρ hG.continuousOn hH.continuousOn
  have hRaw : Continuous R := continuous_rawReader Q
  have hDsC : Continuous Ds := (continuous_const (y := cylDs)).clm_comp hRaw
  have hDtC : Continuous Dt := (continuous_const (y := cylDt)).clm_comp hRaw
  have hDvC : Continuous Dv := (continuous_const (y := cylValue)).clm_comp hRaw
  have hVC : Continuous V := continuous_valueReader Q Ubase
  have hOK (p : Q.neighborhood) (hp : p ∈ W₀) (x : Dom (len a₀)) (hx : x ∈ K) :
      forwardSymbolBoundedPair (X := Whole) (Y := E) (β p) (valueReader Q Ubase p x) ∈
        boundedCompositionDomain (O ×ˢ ball (0 : E) ρ) :=
    forwardSymbolBoundedPair_mem_domain (hRange p) (mem_ball_zero_iff.mpr (hValue p hp x hx))
  have hf := continuousOn_equation (A := Q.neighborhood) (X := Dom (len a₀)) (Z := Whole) (V := E)
    β V Ds Dt Dv offset G H O ρ hO hG hH W₀ K
    hβ.continuousOn hVC.continuousOn hDsC.continuousOn hDtC.continuousOn
    hDvC.continuousOn hOff.continuousOn hOK
  change ContinuousOn (fun p : Q.neighborhood × Dom (len a₀) ↦ f p.1 p.2) (W₀ ×ˢ K) at hf
  apply hf.congr
  rintro ⟨p,x⟩ hx
  let y := (Q.gauge p).sourceEquiv δ hδ 4 x
  have hy : y ∈ (U p).region := hRegion p hx.1 x hx.2
  obtain ⟨hRad,_,_,_,hZero,_,_,_,_,hState,_,_,hStitch⟩ := hPack p
  have hOffAE : (offset p : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (β p z,0) := by
    have hs := hState 0 (h0 p)
    rw [hZero] at hs
    filter_upwards [hs,Lp.coeFn_zero Jet 4 ν,openStrip_ae] with z hE hRaw0 hz
    have hF0 := (hStitch z hz 0 (mem_ball_self (U p).radius_pos)).2
    change F (βold p z,0) = _ at hF0
    have hRaw0' : ((0 : Dom (len p.val)).val : Point → Jet) z = 0 := by
      change ((0 : Raw) : Point → Jet) z = 0
      exact hRaw0
    rw [hE,hRaw0']
    simp [hβRead p hz, ← hF0]
  have hRR : rawReader Q p x = y.val := by rw [rawReader_eq Q hδ p]; rfl
  have hDs : cylDs (rawReader Q p x) =ᵐ[ν] fun z ↦ (y.val z).2.1 := by
    rw [hRR]
    exact ((ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL y.val
  have hDt : cylDt (rawReader Q p x) =ᵐ[ν] fun z ↦ (y.val z).2.2 := by
    rw [hRR]
    exact ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E))).coeFn_compLpL y.val
  have hD0 : cylValue (rawReader Q p x) =ᵐ[ν] fun z ↦ (y.val z).1 := by
    rw [hRR]
    exact (ContinuousLinearMap.fst ℝ E (E × E)).coeFn_compLpL y.val
  have hModel : f p x =ᵐ[ν] fun z ↦ offset p z + Ds p x z +
        G (β p z,V p x z) (Dt p x z) + H (β p z,V p x z) (Dv p x z) :=
    equation_ae β V Ds Dt Dv offset G H O ρ hG.continuousOn hH.continuousOn p x (hOK p hx.1 x hx.2)
  have hRead := valueReader_ae Q Ubase hδ p (U p) x
  apply Lp.ext
  filter_upwards [hModel,hState y hy,hRead,hDs,hDt,hD0,(U p).fullBoundedValue_ae y,hOffAE,openStrip_ae]
    with z hModelz hNative hReadz hDsz hDtz hD0z hξ hOffz hz
  let v := (U p).fullBoundedValue y z
  have hv : v ∈ ball (0 : E) (U p).radius := by
    rw [show v = (U p).fullBoundedValue y z from rfl,(U p).fullBoundedValue_apply]
    exact (U p).value_ball hy _
  have hv' : v ∈ ball (0 : E) ρ := hRad ▸ hv
  have hC := hStitch z hz v hv
  have hFv := sub_eq_fiberHadamardFactor_apply isOpen_ball
    (convex_ball (0 : E) ρ) (mem_ball_self hρ) hF (hRange p (subset_closure (mem_range_self z))) hv'
  have hMul : Real.exp (δ*|z.1|) * Real.exp (-δ*|z.1|) = 1 := by
    rw [← Real.exp_add,show δ*|z.1| + -δ*|z.1| = 0 by ring,Real.exp_zero]
  have hFac : H (β p z,v) (y.val z).1 = Real.exp (δ*|z.1|) • (F (β p z,v)-F (β p z,0)) := by
    change fiberHadamardFactor F (β p z,v) (y.val z).1 = _
    rw [hFv]
    change v = _ at hξ
    rw [hξ,map_smul,smul_smul,hMul,one_smul]
  change Ds p x z = (y.val z).2.1 at hDsz
  change Dt p x z = (y.val z).2.2 at hDtz
  change Dv p x z = (y.val z).1 at hD0z
  change E₀ p y z = f p x z
  rw [hNative,hModelz,show V p x z = v from hReadz.symm,hDsz,hDtz,hD0z,hOffz,hFac,smul_sub,← hC.1,← hC.2,
    hβRead p hz]
  abel

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuousOn_cylindrical_retainedEquation_of_exactBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.continuousOn_cylindrical_retainedEquation_of_exactBackground
