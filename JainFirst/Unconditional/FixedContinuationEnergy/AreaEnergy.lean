module

public import JainFirst.Unconditional.FixedContinuationEnergy.Exhaust
public import JainFirst.Unconditional.FixedContinuationEnergy.AreaInterval
import all JainFirst.StripRelativeClassSmooth
import all JainFirst.Floer.ContinuationEnds
import all JainFirst.Pairwise.ContinuationFullWindowArea

/-! The area of the reparametrized strip retains the signed Hamiltonian
difference and curvature of the original datum, with no restriction on
its two full chord paths. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationEnergy

open Floer Floer.V4 Analysis NativeInterface.V2 ContinuationData ContinuationEndJets

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

local notation "Point" => ℝ × ℝ
local notation "Width" => Icc (0 : ℝ) 1
local notation "Square" => ChordInterval × ChordInterval
local notation "S" => Floer.closedStrip

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {low high : ChordInterval → Set M} {input output : C(ChordInterval, M)}

theorem area_extended
    (hω : form.IsNondegenerate) (u : ContinuationStrip D low high input output)
    (hu : ContMDiff 𝓘(ℝ, Point) I ∞ (extended u.map))
    {R : ℝ} {Hm Hp : ℝ → M → ℝ} (hends : D.CylindricalEnds R Hm Hp)
    (hHm : Continuous (uncurry Hm)) (hHp : Continuous (uncurry Hp)) :
    (∫ z in unitSquare, planeAreaDensity form.val (extended u.map) z) =
      u.energy - (continuationEndIntegral Hp input - continuationEndIntegral Hm output) +
        ∫ z in openStrip, D.curvature z (stripMap u.map z) := by
  have hc : ContinuousOn (planeAreaDensity form.val (extended u.map)) univ :=
    (form.isSmoothForm.of_le (by simp)).continuousOn_apply_mfderiv isOpen_univ
      (hu.contMDiffOn.of_le (by simp)) (1,0) (0,1)
  have hi : IntegrableOn (planeAreaDensity form.val (extended u.map)) unitSquare :=
    (hc.mono (subset_univ _)).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  apply tendsto_nhds_unique (integral_cut hi)
  apply (u.tendsto_integral_symplecticArea_full_windows_with_curvature hω hends hHm hHp
    cut_left cut_right).congr
  intro n
  exact (area_interval form u.map u.smooth (cut_positive n) (cut_small n)
    (sub_lt_self _ (cut_positive n))).symm

end JainFirst.Unconditional.FixedContinuationEnergy
