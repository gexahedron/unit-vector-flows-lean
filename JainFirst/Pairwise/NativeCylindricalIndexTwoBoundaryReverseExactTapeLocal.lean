module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedEquation
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhase
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseZero

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Adopt the reverse-recovered regional phase-zero strip in the
literal same forward tape. The Supply witness is indexed by the
original neck and is an equality with its chosen physical tube; it
does not merely assert that some forward family exists there. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
open JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations
open JainFirst.StripGluing
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 130000

local instance reverseExactTapeFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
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
local notation "a" => (cobordismFixedBoundaryFeature i u₀ Fr₀.matrix)
local notation "b" => (cobordismFixedBoundaryFeature i v₀ Fr₁.matrix)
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
local notation "Symbol" => (Lp (Jet →L[ℝ] E) ∞ ν)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)
local notation "Whole" => ((ℝ × ℝ) × Jets × TimedJet × Jets)
local notation "Jc" => (cobordismFixedBoundary_endComplex A ψ)



variable {L₀ L₁ : Set M} {input middle output : HamiltonianChord A L₀ L₁}
local notation "TubeOf" ℓ:max => (SpatialStripTube I (M := M) δ (P ℓ))
local notation "TubeMap" ℓ:max => (DirectSplice.tube ψ S T eL eR ℓ)

/-- Identification at one fixed member of the original retained family. -/
theorem reverse_fixedTape_map_eq
    (len : ℝ) (KL KR : InteriorPhaseTest E) (hδ : 0 ≤ δ)
    {F₀ F₁ : Feat × E → E} {ρ rad Mnorm Kvalue cap : ℝ}
    (hM : 0 ≤ Mnorm) (hK : 0 ≤ Kvalue) (hHalf : cap < ρ/2)
    (hSmall : 4*Mnorm*Kvalue*cap ≤ 1)
    (m : Point →ᵇ TimedJet) (off : Target) (M₀ : Symbol)
    (U : TubeOf len) (E₀ : Dom len → Target) (D : Dom len →L[ℝ] Target)
    (Sq : Target →L[ℝ] Dom len)
    (x : Dom len) (g w' : Strip A input output)
    (hPack : RetainedNeckEquationAt C₀ C₁ ψ eL eR B F₀ F₁ len ρ
      U m off E₀ D M₀)
    (hMap : g.map = U.map x)
    (hSq : D.comp Sq = ContinuousLinearMap.id ℝ Target)
    (hRange : Sq.range = (cylindricalPhysicalPhase (planes := P len) KL KR hδ len eL eR).ker)
    (hBound : ‖Sq‖ ≤ Mnorm)
    (hRem : ∀ y ∈ U.region, ‖U.fullBoundedValue y‖ < ρ/2 →
      ‖remainder E₀ D y‖ ≤ (2*Kvalue)*‖U.fullBoundedValue y‖*‖y‖)
    (hDefect : 2*Mnorm*‖off‖ ≤ rad)
    (hUnique : ∀ y ∈ closedBall (0 : Dom len) rad,
      cylindricalPhysicalPhase (planes := P len) KL KR hδ len eL eR y = 0 →
        E₀ y = 0 → y = x)
    (hPhysicalCoef : ∀ z ∈ openStrip, ∀ q ∈ ball (0 : E) U.radius,
      let β := stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets) (shiftedCoefficientBackground (X := Jets) C₀.background len)
        m (shiftedCoefficientBackground (X := Jets) C₁.background (-len))
      stitchedCoefficient (exteriorPrincipal eL C₀.principal)
        (TimedCoefficients.principal (compactChordSplice F₀ F₁ eL eR) Jc)
        (exteriorPrincipal eR C₁.principal) (β z,q) = U.pairPrincipalInFrame A z q ∧
      stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual)
        (TimedCoefficients.zeroth (compactChordSplice F₀ F₁ eL eR) Jc)
        (exteriorZeroth eR C₁.zerothResidual) (β z,q) = U.pairZerothResidualInFrame A z q)
    (y : Dom len) (hy : y ∈ U.region) (hyMap : U.map y = w'.map)
    (hyPhase : cylindricalPhysicalPhase (planes := P len) KL KR hδ len eL eR y = 0)
    (hyVal : ‖U.fullBoundedValue y‖ ≤ cap)
    (hySmooth : ContDiffOn ℝ ∞ (U.fullBoundedValue y : Point → E) closedStrip) :
    w'.map = g.map := by
  let β := stitchedCoefficientBackground (X := Jets) (Z := TimedJet) (Y := Jets) (shiftedCoefficientBackground (X := Jets) C₀.background len) m
    (shiftedCoefficientBackground (X := Jets) C₁.background (-len))
  let J (z : Point) (q : E) := stitchedCoefficient (exteriorPrincipal eL C₀.principal)
    (TimedCoefficients.principal (compactChordSplice F₀ F₁ eL eR) Jc)
    (exteriorPrincipal eR C₁.principal) (β z,q)
  let Z (z : Point) (q : E) := stitchedCoefficient (exteriorZeroth eL C₀.zerothResidual)
    (TimedCoefficients.zeroth (compactChordSplice F₀ F₁ eL eR) Jc)
    (exteriorZeroth eR C₁.zerothResidual) (β z,q)
  obtain ⟨_,_,_,_,hZeroAt,_,_,_,_,hState,_,_,hStitch⟩ := hPack
  have hEq : ∀ x ∈ (U).region, E₀ x =ᵐ[ν] fun z ↦
      (x.val z).2.1 + J z ((U).fullBoundedValue x z) (x.val z).2.2 +
      Real.exp (δ*|z.1|) • Z z ((U).fullBoundedValue x z) := by
    intro x0 hb
    filter_upwards [hState x0 hb,openStrip_ae] with z hE hz
    have hV : (U).fullBoundedValue x0 z ∈ ball (0:E) (U).radius := by
      rw [SpatialStripTube.fullBoundedValue_apply]
      exact (U).value_ball hb _
    obtain ⟨hJ,hZ⟩ := hStitch z hz _ hV
    change J z ((U).fullBoundedValue x0 z) = _ at hJ
    change Z z ((U).fullBoundedValue x0 z) = _ at hZ
    rw [hJ,hZ]
    exact hE
  have hyZero := retainedEquation_eq_zero_of_actualStrip (U) (E₀) J Z hEq (hPhysicalCoef)
    hδ w' y hy hyMap hySmooth
  obtain ⟨_,hyx⟩ := retainedEquation_identifies_valueSmall_sliceZero (U) (E₀) (D)
    (cylindricalPhysicalPhase (planes := P len) KL KR hδ len eL eR) (Sq)
    (hSq) (hRange) hM hK (hBound) off hZeroAt (hDefect) (hUnique)
    (fun z hz hV ↦ hRem z hz (hV.trans_lt hHalf)) hSmall y hy hyPhase hyZero hyVal
  exact hyMap.symm.trans ((congrArg (U).map hyx).trans (hMap).symm)

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly



/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.reverse_fixedTape_map_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.CoefficientAssembly.reverse_fixedTape_map_eq
