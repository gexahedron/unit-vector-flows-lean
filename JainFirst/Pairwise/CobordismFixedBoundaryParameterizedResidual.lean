module

public import JainFirst.Pairwise.CobordismFixedBoundarySupportedResidual
public import JainFirst.Floer.V4.PairExistence.SpatialAmbientStructureFamily
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.V4.PairExistence.SpatialAmbientStructure
import all JainFirst.NativeInterface.V2.Strips

/-!
# Actual original-chart coefficients for a jointly smooth normed parameter

The deformed data are read with the same fixed-boundary spatial jets,
principal transport, and original vertical inverse. A frozen parameter
uses exactly the checked physical centre readout, not a second choice
of a chart or a re-centered residual.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
set_option synthInstance.maxHeartbeats 75000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1, 0) : Point)
local notation "dt" => ((0, 1) : Point)

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {form : SmoothTwoForm I M} {A : StripData form} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Features" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

local instance parameterResidualFeaturesAddGroup : NormedAddCommGroup Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance parameterResidualFeaturesSpace : NormedSpace ℝ Features := by
  unfold CobordismFixedBoundaryFeatures
  infer_instance
local instance parameterResidualJetsAddGroup : NormedAddCommGroup Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance
local instance parameterResidualJetsSpace : NormedSpace ℝ Jets := by
  unfold CobordismFixedBoundarySpatialJets
  infer_instance

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

namespace CobordismFixedBoundarySpatialSectionData

section Coefficients

variable {u₀ : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u₀}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u₀ F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)
  (B : P → StripData form)

/-- Read the principal of the actual varying strip datum in the same chart. -/
def supportedParameterizedPrincipal (q : P × (Jets × E)) : E →L[ℝ] E :=
  cobordismFixedBoundary_principal T.smoothReadout
    (spatialAmbientStructure i C.normalize (B q.1).complexStructure) q.2

/-- Read the unfactored geometric residual of the actual varying datum. -/
def supportedParameterizedZerothResidual (q : P × (Jets × E)) : E :=
  cobordismFixedBoundary_zerothResidual T.smoothReadout
    (spatialAmbientStructure i C.normalize (B q.1).complexStructure) q.2

/-- Both coefficients retain the exact common ambient domain of the fixed
state chart, for the supplied jointly smooth family. -/
theorem supportedParameterizedCoefficients_smooth (hB : JointStripComplexSmooth (fun a ↦ (B a).complexStructure)) :
    ContDiffOn ℝ ∞ (C.supportedParameterizedPrincipal B) (univ ×ˢ (C.U ×ˢ ball (0 : E) C.S.radius)) ∧
    ContDiffOn ℝ ∞ (C.supportedParameterizedZerothResidual B) (univ ×ˢ (C.U ×ˢ ball (0 : E) C.S.radius)) := by
  let Λ := T.smoothReadout
  let D : Set (P × (Jets × E)) := univ ×ˢ (C.U ×ˢ ball (0 : E) C.S.radius)
  let V (p : P × (Jets × E)) := cobordismFixedBoundary_valueFeature p.2
  have hv : ContDiff ℝ ∞ V := contDiff_cobordismFixedBoundary_valueFeature.comp contDiff_snd
  have hD (p : P × (Jets × E)) (hp : p ∈ D) := C.coefficientDomain hp.2
  have hR : ContDiffOn ℝ ∞ (cobordismFixedBoundary_globalReadout Λ ∘ V) D :=
    (contDiffOn_cobordismFixedBoundary_globalReadout T.readout_smooth).comp hv.contDiffOn
      (fun p hp ↦ (hD p hp).1)
  have hJ := contDiffOn_spatialAmbientStructure_family i C.normalize _ hB C.O_open
    i.contMDiff C.normalize_smooth
  let q (p : P × (Jets × E)) : P × (ℝ × W) := (p.1, cobordismFixedBoundary_timedValue Λ p.2)
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk
    ((contDiff_fst.fst.fst.comp contDiff_snd).prodMk (T.readout_smooth.comp hv))
  have hJ' := hJ.comp hq.contDiffOn
    (show MapsTo q D (univ ×ˢ (univ ×ˢ C.O)) from
      fun p hp ↦ ⟨mem_univ _, mem_univ _, (hD p hp).2⟩)
  have hV : ContDiff ℝ ∞ (fiberDerivative Λ ∘ V) :=
    (contDiff_cobordismFixedBoundary_fiberDerivative T.readout_smooth).comp hv
  have hH (v : Point) : ContDiff ℝ ∞ (fun p : P × (Jets × E) ↦
      cobordismFixedBoundary_horizontal Λ p.2 v) :=
    (((contDiff_infty_iff_fderiv.1 T.readout_smooth).2.comp hv)).clm_apply
      (((contDiff_fst.snd.comp contDiff_snd).clm_apply contDiff_const).prodMk contDiff_const)
  exact ⟨hR.clm_comp (hJ'.clm_comp hV.contDiffOn),
    hR.clm_apply ((hH ds).contDiffOn.add (hJ'.clm_apply (hH dt).contDiffOn))⟩

omit [NormedSpace ℝ P] in
/-- Exact reference readout on the same recorded coefficients, not merely
an agreement on the zero set. -/
theorem supportedParameterizedZerothResidual_reference
    (hRef : ∀ q : ℝ × M, (B 0).complexStructure.tangentEndomorphism q = A.complexStructure.tangentEndomorphism q)
    (p : Jets × E) : C.supportedParameterizedZerothResidual B (0, p) = C.zerothResidual p := by
  rw [supportedParameterizedZerothResidual, C.zerothResidual_eq]
  unfold cobordismFixedBoundary_zerothResidual spatialAmbientStructure
  rw [hRef]

end Coefficients

section Actual

variable {L₀ L₁ : Set M} {input output : HamiltonianChord A L₀ L₁}
  (u : Strip A input output) {F : CobordismFixedBoundaryAmbientFrame i u.map}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F.matrix}
  (C : CobordismFixedBoundarySpatialSectionData A T δ planes)

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- The family reads the same unshifted physical residual at its centre
as the original native fixed-boundary chart, for each parameter. -/
theorem supportedParameterizedZerothResidual_eq_physical (B : P → StripData form) (a : P)
    (hZero : ∀ t y, (B a).hamiltonian (t, y) = 0) {z : Point} (hz : z ∈ openStrip) :
    C.supportedParameterizedZerothResidual B (a, C.background z, 0) =
      (F.frame (stripParameter z.1, chordParameter z.2)).symm (stripResidual (B a) u.map z) :=
  supportedZerothResidual_eq_physical u C (fun _ : ℝ ↦ B a) 0 hZero hz

end Actual

end CobordismFixedBoundarySpatialSectionData

end JainFirst.Pairwise
