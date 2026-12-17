module

public import JainFirst.Pairwise.CobordismFixedBoundaryCommonPrincipal
public import JainFirst.Analysis.CompactCompatiblePrincipalPath
public import TauCeti.Geometry.Symplectic.AlmostComplex.Topology
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTimeEnd

/-!
# The actual compatible principal on the full compactified square

At compact points it has the same value feature as the actual native
coefficient. The principal is independent of the derivative feature, so a
zero derivative feature is used only to read this exact coefficient. The
full time path is retained on both compactified end faces.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Native.StripAnalysis
open Floer.V4 (stripTransportMidpoint fiberDerivative contDiffOn_spatialAmbientStructure)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option pp.rawOnError true

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "mid" => stripTransportMidpoint
local notation "side" b => ite (b = true) chordFinish chordStart

variable {E W H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
variable {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u : C(Square, M)} {F : CobordismFixedBoundaryAmbientFrame i u}
  {form : SmoothTwoForm I M} {A : StripData form}
  {T : CobordismFixedBoundaryCompactTube i j₀ j₁ u F.matrix} {δ : ℝ}
  {planes : Bool → ℝ → Submodule ℝ E}

local notation "Feature" => (CobordismFixedBoundaryFeatures E W)
local notation "Jets" => (CobordismFixedBoundarySpatialJets E W)

/-- The measured physical complex structure without removing either full end face. -/
def cobordismFixedBoundary_compactComplex
    (A : StripData form) (F : CobordismFixedBoundaryAmbientFrame i u) (q : Square) : AlmostComplexStructure E :=
  ((A.complexStructure.freezeSmooth q.2.val).almostComplexStructureAt (u q)).transport (F.frame q).symm.toLinearEquiv

/-- Both the topology and the symplectic structure of the original principal
are retained through compactification, in the literally selected frame. -/
theorem cobordismFixedBoundary_compactComplex_continuous_compatible
    (C : CobordismFixedBoundarySpatialSectionData A T δ planes) (hσ : form.IsNondegenerate)
    (hCommon : ∀ q v w, form.eval₂ (u q) (F.frame q v) (F.frame q w) = form.eval₂ (u (mid,mid)) v w) :
    Continuous (cobordismFixedBoundary_compactComplex A F) ∧
      ∀ q : Square, SymplecticForm.Compatible (V := E) (hσ.symplecticFormAt (u (mid,mid)))
        (cobordismFixedBoundary_compactComplex A F q) := by
  let Λ := T.smoothReadout
  let χ := cobordismFixedBoundaryFeature i u F.matrix
  let X (q : Square) : Jets × E := ((χ q, 0), 0)
  have hχ : Continuous χ := χ.continuous
  have hX : Continuous X := (hχ.prodMk continuous_const).prodMk continuous_const
  have hJ : ContDiffOn ℝ ∞ C.J (univ ×ˢ C.O) :=
    contDiffOn_spatialAmbientStructure i C.normalize A.complexStructure C.O_open i.contMDiff C.normalize_smooth
  have hD : MapsTo X univ (cobordismFixedBoundary_coefficientDomain Λ C.O) := by
    intro q _
    have he : Λ (χ q, 0) = i (u q) := by
      have H := (T.exact_readout q 0 (mem_ball_self T.radius_pos)).symm
      rwa [T.center_eq] at H
    constructor
    · change Injective (fiberDerivative Λ (χ q, 0))
      exact T.readout_deriv_injective q 0 (mem_ball_self T.radius_pos)
    · change Λ (χ q, 0) ∈ C.O
      rw [he]
      exact C.ambientInclusion (mem_range_self (u q))
  have hP : Continuous (fun q ↦ C.principal (X q)) := by
    rw [← continuousOn_univ]
    rw [C.principal_eq]
    exact ((contDiffOn_cobordismFixedBoundary_coefficients T.readout_smooth hJ).1.continuousOn).comp
      hX.continuousOn hD
  have he (q : Square) : C.principal (X q) =
      (cobordismFixedBoundary_compactComplex A F q).toLinearMap.toContinuousLinearMap := by
    apply ContinuousLinearMap.ext
    intro v
    rw [show C.principal (X q) v = _ from cobordismFixedBoundary_principal_of_compactFeature C q 0 v]
    change (F.frame q).symm (A.complexStructure.tangentEndomorphism (q.2.val, u q) (F.frame q v)) =
      (((A.complexStructure.freezeSmooth q.2.val).almostComplexStructureAt (u q)).transport
        (F.frame q).symm.toLinearEquiv) v
    rw [AlmostComplexStructure.transport_apply]
    exact congrArg (F.frame q).symm (fixedBoundary_frozen_native_apply A q.2.val (u q) (F.frame q v)).symm
  refine ⟨AlmostComplexStructure.continuous_iff.2 (hP.congr he), ?_⟩
  intro q
  let J := (A.complexStructure.freezeSmooth q.2.val).almostComplexStructureAt (u q)
  have hApply (v : TangentSpace I (u q)) : J v = A.complexStructure.tangentEndomorphism (q.2.val, u q) v :=
    fixedBoundary_frozen_native_apply A q.2.val (u q) v
  have H : (hσ.symplecticFormAt (u q)).Compatible J := by
    refine ((hσ.symplecticFormAt (u q)).compatible_iff J).mpr
      ⟨((hσ.symplecticFormAt (u q)).invariant_iff J).mpr ?_, ?_⟩
    · intro v w
      rw [hApply, hApply, hσ.symplecticFormAt_apply, hσ.symplecticFormAt_apply]
      exact A.invariant q.2.val (u q) v w
    · intro v hv
      rw [hApply, hσ.symplecticFormAt_apply]
      exact A.tame q.2.val (u q) v hv
  have H' := H.transport (F.frame q).symm.toLinearEquiv
  rw [cobordismFixedBoundary_transportedForm_eq_common hσ F hCommon q] at H'
  exact H'

end JainFirst.Pairwise
