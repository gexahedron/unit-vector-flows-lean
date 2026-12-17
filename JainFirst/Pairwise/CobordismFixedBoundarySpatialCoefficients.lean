module

public import JainFirst.Pairwise.CobordismFixedBoundarySpatialBackground
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure

/-!
# Smooth actual zero-H section coefficients on one common tube ball

The finite coefficient formulas use the derivatives of the genuine
ambient tube, the actual compatible family, and the same global inverse
of its vertical differential. Bounded actual first spatial features give
one common open coefficient domain for the maintained Sobolev section.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative spatialAmbientStructure contDiffOn_spatialAmbientStructure)
open JainFirst.Analysis (boundedCompositionDomain)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

/-- Drop only the spatial derivative feature before evaluating the actual tube. -/
def cobordismFixedBoundary_valueFeature (p : Jets × E) : Features × E := (p.1.1, p.2)

/-- The literal original time and ambient target value of the geometric tube. -/
def cobordismFixedBoundary_timedValue (Λ : Features × E → W) (p : Jets × E) : ℝ × W :=
  (p.1.1.1, Λ (cobordismFixedBoundary_valueFeature p))

/-- The actual derivative contributed by the physical base, before the
derivative of a Sobolev displacement is added. -/
def cobordismFixedBoundary_horizontal
    (Λ : Features × E → W) (p : Jets × E) (v : Point) : W :=
  fderiv ℝ Λ (cobordismFixedBoundary_valueFeature p) (p.1.2 v, 0)

/-- Open domain that permits both the genuine vertical inverse and the
ambient compatible structure. -/
def cobordismFixedBoundary_coefficientDomain (Λ : Features × E → W) (O : Set W) :
    Set (Jets × E) :=
  {p | cobordismFixedBoundary_valueFeature p ∈ cobordismFixedBoundary_readoutDomain Λ ∧
    Λ (cobordismFixedBoundary_valueFeature p) ∈ O}

/-- The true principal coefficient reads the native compatible structure
in the varying physical vertical frame. -/
def cobordismFixedBoundary_principal
    (Λ : Features × E → W) (J : ℝ × W → W →L[ℝ] W)
    (p : Jets × E) : E →L[ℝ] E :=
  let v := cobordismFixedBoundary_valueFeature p
  (cobordismFixedBoundary_globalReadout Λ v).comp
    ((J (cobordismFixedBoundary_timedValue Λ p)).comp (fiberDerivative Λ v))

/-- The genuine zero-H base residual in the same vertical reading. -/
def cobordismFixedBoundary_zerothResidual
    (Λ : Features × E → W) (J : ℝ × W → W →L[ℝ] W) (p : Jets × E) : E :=
  cobordismFixedBoundary_globalReadout Λ (cobordismFixedBoundary_valueFeature p)
    (cobordismFixedBoundary_horizontal Λ p ds +
      J (cobordismFixedBoundary_timedValue Λ p) (cobordismFixedBoundary_horizontal Λ p dt))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem contDiff_cobordismFixedBoundary_valueFeature :
    ContDiff ℝ ∞ (cobordismFixedBoundary_valueFeature (E := E) (W := W)) :=
  contDiff_fst.fst.prodMk contDiff_snd

theorem isOpen_cobordismFixedBoundary_coefficientDomain
    {Λ : Features × E → W} (hΛ : ContDiff ℝ ∞ Λ) {O : Set W} (hO : IsOpen O) :
    IsOpen (cobordismFixedBoundary_coefficientDomain Λ O) := by
  let V := cobordismFixedBoundary_valueFeature (E := E) (W := W)
  have hc : Continuous V := contDiff_cobordismFixedBoundary_valueFeature.continuous
  exact ((isOpen_cobordismFixedBoundary_readoutDomain hΛ).preimage hc).inter
    (hO.preimage (hΛ.continuous.comp hc))

/-- Both genuine coefficients are smooth on the exact common ambient domain. -/
theorem contDiffOn_cobordismFixedBoundary_coefficients
    {Λ : Features × E → W} (hΛ : ContDiff ℝ ∞ Λ) {O : Set W}
    {J : ℝ × W → W →L[ℝ] W} (hJ : ContDiffOn ℝ ∞ J (univ ×ˢ O)) :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_principal Λ J) (cobordismFixedBoundary_coefficientDomain Λ O) ∧
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_zerothResidual Λ J) (cobordismFixedBoundary_coefficientDomain Λ O) := by
  let V := cobordismFixedBoundary_valueFeature (E := E) (W := W)
  let D := cobordismFixedBoundary_coefficientDomain Λ O
  have hv := contDiff_cobordismFixedBoundary_valueFeature (E := E) (W := W)
  have hR : ContDiffOn ℝ ∞ (cobordismFixedBoundary_globalReadout Λ ∘ V) D :=
    (contDiffOn_cobordismFixedBoundary_globalReadout hΛ).comp hv.contDiffOn (fun _ hp ↦ hp.1)
  have hJ' : ContDiffOn ℝ ∞ (J ∘ cobordismFixedBoundary_timedValue Λ) D :=
    hJ.comp (contDiff_fst.fst.fst.prodMk (hΛ.comp hv)).contDiffOn (fun _ hp ↦ ⟨mem_univ _, hp.2⟩)
  have hV : ContDiff ℝ ∞ (fiberDerivative Λ ∘ V) :=
    (contDiff_cobordismFixedBoundary_fiberDerivative hΛ).comp hv
  have hH (v : Point) : ContDiff ℝ ∞ (fun p ↦ cobordismFixedBoundary_horizontal Λ p v) :=
    (((contDiff_infty_iff_fderiv.1 hΛ).2.comp hv)).clm_apply
      ((contDiff_fst.snd.clm_apply contDiff_const).prodMk contDiff_const)
  exact ⟨hR.clm_comp (hJ'.clm_comp hV.contDiffOn),
    hR.clm_apply ((hH ds).contDiffOn.add (hJ'.clm_apply (hH dt).contDiffOn))⟩

section Actual

variable {H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]

/-- At the actual curved tube, construct the compact background and one
common open coefficient domain. No independent bounds on the coefficients
or on the vertical inverse are required. -/
theorem exists_cobordismFixedBoundary_actualSpatialCoefficientDomain
    {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
    {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
    {u : C(Square, M)} (F : CobordismFixedBoundaryAmbientFrame i u)
    (T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix)
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (B : ℝ) (hB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (cobordismFixedBoundary_physicalFeatures i u F.matrix) closedStrip z‖ ≤ B)
    {O : Set W} (hO : IsOpen O) (hiO : range i ⊆ O) :
    ∃ (b : Point →ᵇ Jets) (U : Set Jets) (r : ℝ),
      (∀ z ∈ closedStrip, b z = cobordismFixedBoundary_spatialJetAt i u F.matrix z) ∧
      IsOpen U ∧ 0 < r ∧ r ≤ T.radius ∧ b ∈ boundedCompositionDomain U ∧
      U ×ˢ ball (0 : E) r ⊆ cobordismFixedBoundary_coefficientDomain T.smoothReadout O := by
  obtain ⟨b, hbC, hb, hbVal⟩ := exists_cobordismFixedBoundary_globalSpatialBackground i u F hu B hB
  have hc (p : Jets) (hp : p ∈ closure (range b)) :
      (p, (0 : E)) ∈ cobordismFixedBoundary_coefficientDomain T.smoothReadout O := by
    obtain ⟨q, hq⟩ := hbVal p hp
    have hz : (0 : E) ∈ ball 0 T.radius := mem_ball_self T.radius_pos
    change Injective (fiberDerivative T.smoothReadout (p.1, 0)) ∧ T.smoothReadout (p.1, 0) ∈ O
    rw [← hq]
    exact ⟨T.readout_deriv_injective q 0 hz,
      (T.exact_readout q 0 hz) ▸ hiO (mem_range_self (T.tube (q, 0)))⟩
  obtain ⟨U, r, hU, hr, hRange, hSub⟩ := exists_cobordismFixedBoundary_spatialCoefficientRadius
    b hbC (isOpen_cobordismFixedBoundary_coefficientDomain T.readout_smooth hO) hc
  exact ⟨b, U, min r T.radius, hb, hU, lt_min hr T.radius_pos, min_le_right _ _, hRange,
    (prod_mono le_rfl (ball_subset_ball (min_le_left _ _))).trans hSub⟩

end Actual
end JainFirst.Pairwise
