module

public import JainFirst.NativeInterface.PolygonEndLpRestriction
public import JainFirst.StripGluingWeightedEnergy
import all JainFirst.Floer.V4.PinnedEnds

/-! The original positive polygon weight makes the actual displacement
and both ordinary derivatives square-integrable on each cylindrical end. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.PolygonEndLocalization

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n}
  [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem memLp_two_polygonEnd_of_weightedJet (D : Perturbation (form := form) d)
    {S : SobolevData} (hS : S.Valid d) {δ : ℝ} (hδ : 0 < δ) (hC : CylindricalOnEnds D S δ)
    {F : Fin (n + 1) → ℂ → Submodule ℝ V} (v : PolygonW1p S d F 4)
    {ξ : ℂ → V} (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hRaw : (v.val : ℂ → V × V × V) =ᵐ[S.measure] weightedJet S d ξ) (i : Fin (n+1)) :
    let u := ξ ∘ (D.endChart i).toFun
    MemLp (fun z : Point ↦ (u z,fderiv ℝ u z (1,0),fderiv ℝ u z (0,1))) 2
      ((volume : Measure Point).restrict (endInterior i)) := by
  let a := D.endChart i
  let u := ξ ∘ a.toFun
  let f (z : Point) := (u z,fderiv ℝ u z (1,0),fderiv ℝ u z (0,1))
  let μ := (volume : Measure Point).restrict (endInterior i)
  let R := readEndLp D hS hC i 4 v.val
  have hRestrict : μ ≤ (volume : Measure Point).restrict openStrip :=
    Measure.restrict_mono (endInterior_subset_openStrip i) le_rfl
  have hM : MemLp (R : Point → V × V × V) 4 μ := (Lp.memLp R).mono_measure hRestrict
  have hRead := (Measure.absolutelyContinuous_of_le hRestrict).ae_eq (readEndLp_ae D hS hC i 4 v.val)
  have hEnd := measurePreserving_endMeasurableMap D hS hC i
  have hAC : S.measure.restrict (endImage a) ≪ S.measure :=
    Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hPull := hEnd.quasiMeasurePreserving.tendsto_ae.eventually (hAC.ae_eq hRaw)
  have hWeight : MemLp (fun z ↦ V4.sobolevEndMultiplier δ z • f z) 4 μ := by
    refine MemLp.ae_eq ?_ hM
    filter_upwards [hRead,hPull,ae_restrict_mem (isOpen_interior.measurableSet : MeasurableSet (endInterior i))]
      with z hz hRawZ hzi
    rw [indicator_of_mem hzi] at hz
    rw [endMeasurableMap_eq a hzi] at hRawZ
    refine hz.trans (hRawZ.trans ?_)
    have hSurf : d.surface ∈ 𝓝 (a.toFun z) :=
      mem_of_superset (isOpen_ball.mem_nhds (a.mapsTo_interior z hzi))
        (DiscBoundaryExpansion.openDisc_subset_surface d)
    have hA := (a.smooth.differentiableOn (by simp)).differentiableAt (mem_interior_iff_mem_nhds.1 hzi)
    have hG := (hξ.differentiableOn (by simp)).differentiableAt hSurf
    have hD := (hG.hasFDerivAt.comp z hA.hasFDerivAt).fderiv
    obtain ⟨h₁,h₂,_,h₃⟩ := hC i z hzi
    change weightedJet S d ξ (a.toFun z) = V4.sobolevEndMultiplier δ z • f z
    unfold weightedJet f V4.sobolevEndMultiplier
    rw [h₁,h₂,h₃,fderivWithin_of_mem_nhds hSurf,hD]
    rfl
  exact JainFirst.StripGluing.memLp_two_of_pinned_weight hδ
    (fun _ h ↦ ⟨mem_univ _, Ioo_subset_Icc_self (endInterior_subset_openStrip i h)⟩) hWeight

end JainFirst.NativeInterface.PolygonEndLocalization
