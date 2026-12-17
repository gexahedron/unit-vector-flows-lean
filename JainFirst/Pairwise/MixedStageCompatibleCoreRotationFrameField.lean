module

public import JainFirst.Pairwise.MixedStageCompatibleCoreRotationChartTransition
public import JainFirst.Floer.V4.PairExistence.StripProductTransportStructure
public import JainFirst.Native.StripAnalysis.GeometricTailFrame
import all JainFirst.Floer.V4.PairExistence.StationaryAdaptedCharts
import all JainFirst.Native.StripAnalysis.GeometricTailFrame
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.Strip
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! The literal mixed-stage chart transition and its inverse are smooth and
intertwine the actual round principal coefficients. -/

public noncomputable section

open Function Manifold Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise

open Floer Floer.V4 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 170000

variable {V E : Type} [Fintype E] (G : Graph V E)
  (axes : Dart E → Vec3)
  {stage : Finset E} (u : MixedStageCompatibleCoreMap G stage)
  (T : StripProductTransport (u.straightened axes))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "v" => u.straightened axes
local notation "A₀" => mixedStageRoundData axes
local notation "hσ" => (sphereProductForm_isSymplectic D)
local notation "J₀" => potentialProductStructure D
local notation "Q" z => (stripParameter (z : Point).1, chordParameter (z : Point).2)

variable (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
  𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2))
  (Dart E → UnitSphere) (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

/-- The literal fibre transition function on the cylindrical coordinates. -/
@[expose] def mixedStageCompatibleCoreRotationChartField (z : Point) : Fibre →L[ℝ] Fibre :=
  mixedStageCompatibleCoreRotationChartTransition G axes u ψ (mixedStageCompatibleCoreRotationChartParameter G axes u T (Q z))

/-- The transition is a genuine linear equivalence wherever the strip
point belongs to the actual chart source. -/
theorem mixedStageCompatibleCoreRotationChartField_eq_equiv {z : Point}
    (hz : stripMap v z ∈ ψ.source) :
    mixedStageCompatibleCoreRotationChartField G axes u T ψ z =
      ((T.tangentFromModel (Q z)).trans (partialChartFrame ψ (stripMap v z) hz)).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun a ↦ mixedStageCompatibleCoreRotationChartTransition_eq G axes u T ψ (Q z) hz a

theorem mixedStageCompatibleCoreRotationChartField_inverse {z : Point}
    (hz : stripMap v z ∈ ψ.source) :
    let K : Fibre →L[ℝ] Fibre := mixedStageCompatibleCoreRotationChartField G axes u T ψ z
    LeftInverse K.inverse K ∧ RightInverse K.inverse K := by
  let e := (T.tangentFromModel (Q z)).trans (partialChartFrame ψ (stripMap v z) hz)
  have h : mixedStageCompatibleCoreRotationChartField G axes u T ψ z = e.toContinuousLinearMap :=
    mixedStageCompatibleCoreRotationChartField_eq_equiv G axes u T ψ hz
  change LeftInverse (mixedStageCompatibleCoreRotationChartField G axes u T ψ z).inverse
    (mixedStageCompatibleCoreRotationChartField G axes u T ψ z) ∧ RightInverse
      (mixedStageCompatibleCoreRotationChartField G axes u T ψ z).inverse (mixedStageCompatibleCoreRotationChartField G axes u T ψ z)
  rw [h, ContinuousLinearMap.inverse_equiv]
  exact ⟨e.symm_apply_apply, e.apply_symm_apply⟩

/-- The direct and inverse transitions are smooth within the closed strip
on every part of the chosen end chart. -/
theorem mixedStageCompatibleCoreRotationChartField_smooth {U : Set Point}
    (hU : ∀ z ∈ U ∩ closedStrip, stripMap v z ∈ ψ.source) :
    let K : Point → Fibre →L[ℝ] Fibre := mixedStageCompatibleCoreRotationChartField G axes u T ψ
    ContDiffOn ℝ ∞ K (U ∩ closedStrip) ∧
      ContDiffOn ℝ ∞ (fun z ↦ (K z).inverse) (U ∩ closedStrip) := by
  let K := mixedStageCompatibleCoreRotationChartField G axes u T ψ
  let R := fun z : Point ↦ fun d : D ↦ ofLp (stripMap v z d : Vec3)
  let M := stripMap T.matrixMap
  let f := fun z : Point ↦ (R z, M z)
  have hu := u.straightened_smooth axes
  have hR : ContDiffOn ℝ ∞ R closedStrip := by
    apply contDiffOn_pi.2
    intro d
    have hd : ContMDiff Iₛ (𝓡 2) ∞ (fun q : P ↦ q d) := contMDiff_apply (i := d)
    exact ((contMDiff_unitSphere_raw.comp hd).comp_contMDiffOn hu).contDiffOn
  have hf : ContDiffOn ℝ ∞ f (U ∩ closedStrip) := (hR.prodMk T.matrixMap_smooth).mono inter_subset_right
  have hK : ContDiffOn ℝ ∞ K (U ∩ closedStrip) := by
    intro z hz
    have hRead : ContDiffAt ℝ ∞ (mixedStageCompatibleCoreRotationChartTransition G axes u ψ) (f z) :=
      contDiffAt_mixedStageCompatibleCoreRotationChartTransition G axes u T ψ (Q z) (hU z hz)
    exact hRead.comp_contDiffWithinAt z (hf z hz)
  refine ⟨hK, fun z hz ↦ ?_⟩
  have hInv : (K z).IsInvertible :=
    ⟨_, (mixedStageCompatibleCoreRotationChartField_eq_equiv G axes u T ψ (hU z hz)).symm⟩
  exact (hK z hz).clm_inverse hInv

/-- The actual field intertwines the constant round model with the
nonconstant coordinate representation of the round structure in the chart. -/
theorem mixedStageCompatibleCoreRotationChartField_intertwines
    {z : Point} (hψ : stripMap v z ∈ ψ.source) (a : Fibre) :
    let K : Fibre →L[ℝ] Fibre := mixedStageCompatibleCoreRotationChartField G axes u T ψ z
    stripEndChartPrincipal J₀ ψ (stripMap v) z (K a) =
      K (StripProductTransport.modelStructure (u := v) a) := by
  let q := Q z
  let x := v q
  let K := mixedStageCompatibleCoreRotationChartField G axes u T ψ z
  let C := partialChartFrame ψ x hψ
  let B := T.tangentFromModel q
  have hChart (b : Fibre) :
      stripEndChartPrincipal J₀ ψ (stripMap v) z (C b) = C ((J₀).toEndomorphism x b) := by
    change mfderiv Iₛ 𝓘(ℝ, Fibre) ψ (ψ.symm (ψ x))
      ((J₀).toEndomorphism (ψ.symm (ψ x)) (mfderiv 𝓘(ℝ, Fibre) Iₛ ψ.symm (ψ x) (C b))) = _
    erw [ψ.left_inv hψ, ← partialChartFrame_symm_apply ψ x hψ (C b),
      ← partialChartFrame_toContinuousLinearMap ψ x hψ, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  have hk (b : Fibre) : K b = C (B b) := mixedStageCompatibleCoreRotationChartTransition_eq G axes u T ψ q hψ b
  change stripEndChartPrincipal J₀ ψ (stripMap v) z (K a) =
    K (StripProductTransport.modelStructure (u := v) a)
  rw [hk, hk, hChart, T.tangentFromModel_intertwines]

end JainFirst.Pairwise
