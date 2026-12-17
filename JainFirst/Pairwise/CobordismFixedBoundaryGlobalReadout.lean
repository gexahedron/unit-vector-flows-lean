module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientLeftInverse
public import JainFirst.Pairwise.CobordismFixedBoundaryCompactTube
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-!
# A single bounded genuine readout on the compactified cobordism tube

The finite spatial coefficient features of the actual curved tube carry
one smooth reading operator. On any smaller closed ball it is bounded
uniformly on the entire compact square, including the actual ends.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer
open Floer.V4 (fiberDerivative)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

local notation "Square" => (ChordInterval × ChordInterval)

variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- Injection is an open condition for the actual ambient vertical
operators, by compressing near any one of them with its left inverse. -/
theorem isOpen_cobordismFixedBoundary_injectiveOperator :
    IsOpen {L : E →L[ℝ] W | Injective L} := by
  apply isOpen_iff_mem_nhds.2
  intro L hL
  obtain ⟨P, hP⟩ := ContinuousLinearMap.HasLeftInverse.of_injective_of_finiteDimensional
    (show Injective L from hL)
  have he : P.comp L = (ContinuousLinearEquiv.refl ℝ E).toContinuousLinearMap :=
    ContinuousLinearMap.ext hP
  have hi : (P.comp L).IsInvertible := ⟨ContinuousLinearEquiv.refl ℝ E, he.symm⟩
  have hc : Continuous (fun Q : E →L[ℝ] W ↦ P.comp Q) := continuous_const.clm_comp continuous_id
  have hn : ∀ᶠ B in 𝓝 L, (P.comp B).IsInvertible := hc.continuousAt.eventually hi.eventually_nhds
  filter_upwards [hn] with B hB
  exact fun a b hab ↦ hB.injective (congrArg P hab)

/-- Smoothness domain of the same inverse of the actual vertical
differential in the finite-dimensional feature coordinates. -/
def cobordismFixedBoundary_readoutDomain (F : CobordismFixedBoundaryFeatures E W × E → W) :
    Set (CobordismFixedBoundaryFeatures E W × E) :=
  {p | Injective (fiberDerivative F (p.1, p.2))}

/-- One fixed fibre readout, obtained from the true injective ambient
vertical differential, with no arbitrary extension on its image. -/
def cobordismFixedBoundary_globalReadout (F : CobordismFixedBoundaryFeatures E W × E → W)
    (p : CobordismFixedBoundaryFeatures E W × E) : W →L[ℝ] E :=
  cobordismFixedBoundary_smoothLeftInverse (fiberDerivative F (p.1, p.2))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
theorem contDiff_cobordismFixedBoundary_fiberDerivative
    {F : CobordismFixedBoundaryFeatures E W × E → W} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun p : CobordismFixedBoundaryFeatures E W × E ↦ fiberDerivative F p) := by
  unfold fiberDerivative
  exact ((contDiff_infty_iff_fderiv.1 hF).2.clm_comp contDiff_const)

theorem isOpen_cobordismFixedBoundary_readoutDomain
    {F : CobordismFixedBoundaryFeatures E W × E → W} (hF : ContDiff ℝ ∞ F) :
    IsOpen (cobordismFixedBoundary_readoutDomain F) :=
  isOpen_cobordismFixedBoundary_injectiveOperator.preimage (contDiff_cobordismFixedBoundary_fiberDerivative hF).continuous

theorem contDiffOn_cobordismFixedBoundary_globalReadout
    {F : CobordismFixedBoundaryFeatures E W × E → W} (hF : ContDiff ℝ ∞ F) :
    ContDiffOn ℝ ∞ (cobordismFixedBoundary_globalReadout F) (cobordismFixedBoundary_readoutDomain F) :=
  contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp
    (contDiff_cobordismFixedBoundary_fiberDerivative hF).contDiffOn (fun _ hp ↦ hp)

/-- On every point of the actual fibre ball, this single smooth readout
is precisely a left inverse of the physical vertical differential. -/
theorem cobordismFixedBoundary_globalReadout_left
    {F : CobordismFixedBoundaryFeatures E W × E → W}
    {p : CobordismFixedBoundaryFeatures E W × E} (hp : p ∈ cobordismFixedBoundary_readoutDomain F) :
    LeftInverse (cobordismFixedBoundary_globalReadout F p) (fiberDerivative F (p.1, p.2)) :=
  cobordismFixedBoundary_smoothLeftInverse_left _ hp

/-- Uniform bound on the same inverse over a compactified strip family
and smaller closed fibre ball. -/
theorem exists_cobordismFixedBoundary_globalReadout_bound
    {F : CobordismFixedBoundaryFeatures E W × E → W} (hF : ContDiff ℝ ∞ F)
    (feature : C(Square, CobordismFixedBoundaryFeatures E W)) {r : ℝ} (hr : 0 < r)
    (hInj : ∀ q v, v ∈ ball (0 : E) r → Injective (fiberDerivative F (feature q, v))) :
    ∃ B > (0 : ℝ), ∀ q v, v ∈ closedBall (0 : E) (r / 2) →
      ‖cobordismFixedBoundary_globalReadout F (feature q, v)‖ ≤ B := by
  let K := range feature ×ˢ closedBall (0 : E) (r / 2)
  have hK : IsCompact K := (isCompact_range feature.continuous).prod (isCompact_closedBall _ _)
  have hDom : K ⊆ cobordismFixedBoundary_readoutDomain F := by
    rintro ⟨a, v⟩ ⟨⟨q, rfl⟩, hv⟩
    exact hInj q v (closedBall_subset_ball (by linarith) hv)
  have hCont : ContinuousOn (fun p ↦ ‖cobordismFixedBoundary_globalReadout F p‖) K :=
    ((contDiffOn_cobordismFixedBoundary_globalReadout hF).continuousOn.mono hDom).norm
  obtain ⟨B, hB⟩ := (hK.image_of_continuousOn hCont).bddAbove
  refine ⟨max B 1, one_pos.trans_le (le_max_right _ _), fun q v hv ↦ ?_⟩
  have h : ‖cobordismFixedBoundary_globalReadout F (feature q, v)‖ ≤ B :=
    hB ⟨(feature q, v), ⟨mem_range_self q, hv⟩, rfl⟩
  exact h.trans (le_max_left _ _)

end JainFirst.Pairwise
