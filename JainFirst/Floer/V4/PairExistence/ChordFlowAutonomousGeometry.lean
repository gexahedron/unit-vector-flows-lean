module

public import JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
public import JainFirst.Native.BlockF2CommonDecay
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.StripCompactnessEnergy
import all JainFirst.StripEnergyClass
import all TauCeti.Geometry.Symplectic.Manifold.JHolomorphic
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Basic
import TauCeti.Topology.FiberBundle.Separation

/-!
# Autonomous holomorphic geometry of straightened native strips

If the moving-frame structure is a fixed smooth structure, every actual
straightened native strip solves the ordinary equation on the entire closed
strip. The finite geometric area and uniform convergence to the fixed chord
points are inherited from that exact strip.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace JainFirst.Floer.V4

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M] {form : SmoothTwoForm I M}
  {P : StripData form} (hform : form.IsSymplectic) {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁} (u : Strip P input output)

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "Hₛ" => 𝓘(ℝ, ℝ × ℝ)
local notation "v" => stripMap (Strip.map (chordFlowStraightenedStrip hform u))

private theorem closedStrip_eq_stripProduct : closedStrip = S := by
  ext z
  exact ⟨fun hz ↦ ⟨mem_univ _, hz⟩, fun hz ↦ hz.2⟩

/-- The actual pulled equation with a fixed structure holds up to both sides. -/
theorem chordFlowStraightened_cr_closed {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ t x (w : TangentSpace I x),
      chordFlowPulledStructure P hform.isNondegenerate x t w = J.toEndomorphism x w) :
    ∀ z ∈ S, mfderivWithin Hₛ I v S z (0, 1) = J (v z) (mfderivWithin Hₛ I v S z (1, 0)) := by
  let d := mfderivWithin Hₛ I v S
  have hs : ContMDiffOn Hₛ I ∞ v S := by
    rw [← closedStrip_eq_stripProduct]
    exact (chordFlowStraightenedStrip hform u).smooth
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hclose : S ⊆ closure openStrip := by
    rw [← closedStrip_eq_stripProduct]
    exact Native.Slice.Block.closedStrip_subset_closure
  have htan (w : ℝ × ℝ) : ContinuousOn (fun z ↦ TotalSpace.mk' E (v z) (d z w)) S := by
    let lift (z : ℝ × ℝ) := (tangentBundleModelSpaceHomeomorph Hₛ).symm (z, w)
    have hc : Continuous lift :=
      (tangentBundleModelSpaceHomeomorph Hₛ).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    exact ((hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
      le_rfl hS.uniqueMDiffOn).comp hc.continuousOn (fun _ hz ↦ hz)
  let f (z : ℝ × ℝ) := TotalSpace.mk' E (v z) (d z (0, 1))
  let g (z : ℝ × ℝ) := TotalSpace.mk' E (v z) (J (v z) (d z (1, 0)))
  have hg : ContinuousOn g S := by
    have h := (J.toEndomorphism.contMDiff.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn
      (hs.of_le (by simp))
    exact (h.clm_bundle_apply (contMDiffOn_zero_iff.2 (htan (1, 0)))).continuousOn
  have hsub : openStrip ⊆ S := fun z hz ↦ ⟨mem_univ _, Ioo_subset_Icc_self hz⟩
  have hf : EqOn f g openStrip := by
    intro z hz
    have hns : S ∈ 𝓝 z := prod_mem_nhds univ_mem (Icc_mem_nhds hz.1 hz.2)
    have hD : d z = mfderiv Hₛ I v z := mfderivWithin_of_mem_nhds hns
    have h := chordFlowStraightenedMap_equation hform.isNondegenerate u hz
    change Add.add (α := E) (mfderiv Hₛ I v z (1, 0))
      (chordFlowPulledStructure P hform.isNondegenerate (v z) z.2
        (mfderiv Hₛ I v z (0, 1))) = 0 at h
    rw [hJ, ← hD] at h
    let A := J.toEndomorphism (v z)
    have he : (A (d z (0, 1)) : E) = -(d z (1, 0) : E) := eq_neg_of_add_eq_zero_right h
    have hc := congrArg (fun x : E ↦ (A x : E)) he
    have hsq : (A (A (d z (0, 1))) : E) = -(d z (0, 1) : E) := J.apply_apply _ _
    have hneg : (A (-(d z (1, 0) : E)) : E) = -(A (d z (1, 0)) : E) :=
      map_neg A (d z (1, 0))
    exact congrArg (TotalSpace.mk' E (v z)) (neg_injective (hsq.symm.trans (hc.trans hneg)))
  intro z hz
  have h := hf.of_subset_closure (htan (0, 1)) hg hsub hclose hz
  exact congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) h

/-- The closed moving-frame map is genuinely pseudoholomorphic for the fixed
structure. -/
theorem chordFlowStraightened_isPseudoholomorphicOn {J : SmoothAlmostComplexStructure I M}
    (hJ : ∀ t x (w : TangentSpace I x),
      chordFlowPulledStructure P hform.isNondegenerate x t w = J.toEndomorphism x w) :
    IsPseudoholomorphicOn (SmoothAlmostComplexStructure.product ℝ) J v S := by
  intro z hz
  apply isPseudoholomorphicWithinAt_iff_isComplexLinearMap.mpr
  have hs : ContMDiffOn Hₛ I ∞ v S := by
    rw [← closedStrip_eq_stripProduct]
    exact (chordFlowStraightenedStrip hform u).smooth
  refine ⟨_, (hs.mdifferentiableOn (by simp) z hz).hasMFDerivWithinAt, ?_⟩
  rw [SmoothAlmostComplexStructure.product_almostComplexStructureAt]
  exact (isComplexLinearMap_stdComplexLine_iff
    (J := J.almostComplexStructureAt (v z)) (mfderivWithin Hₛ I v S z).toLinearMap).2
      (chordFlowStraightened_cr_closed hform u hJ z hz)

/-- The geometric area in the ordinary closed-strip theory is integrable for
the actual straightened native map. -/
theorem chordFlowStraightened_area_integrable :
    IntegrableOn (stripSymplecticAreaDensity form v) S := by
  have hv : (volume : Measure (ℝ × ℝ)).restrict S = volume.restrict openStrip := by
    exact restrict_openStrip_eq_closedStrip.symm
  rw [IntegrableOn, hv]
  apply u.finiteEnergy.congr
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  have hs : S ∈ 𝓝 z := prod_mem_nhds univ_mem (Icc_mem_nhds hz.1 hz.2)
  rw [stripSymplecticAreaDensity, mfderivWithin_of_mem_nhds hs,
    ← SmoothBundleForm.eval₂_apply]
  exact (chordFlowStraightenedMap_density P hform u hz).symm

/-- Both actual straightened ends converge uniformly to the corresponding
initial chord point along the entire closed width. -/
theorem chordFlowStraightened_tendsto_end (out : Bool) :
    Tendsto v ((if out then atBot else atTop) ×ˢ 𝓟 T)
      (𝓝 ((if out then output else input).val chordStart)) := by
  let u' := chordFlowStraightenedStrip hform u
  have hfin : ∀ ε > (0 : ℝ), ∀ᶠ s : ℝ in (if out then atBot else atTop), ∀ t ∈ T,
      dist (v (s, t)) ((if out then output else input).val chordStart) < ε := by
    intro ε hε
    let x := (if out then output else input).val chordStart
    obtain ⟨R, _, hR⟩ := u'.exists_end_mapsTo_of_isOpen out (K := T) isCompact_Icc
      (U := Metric.ball x ε) Metric.isOpen_ball (by
        intro t ht
        cases out <;> simpa only [Bool.false_eq_true, ite_false, ite_true,
          chordFlowStraightenedChord_apply, x] using Metric.mem_ball_self hε)
    cases out
    · exact (eventually_ge_atTop R).mono fun s hs t ht ↦ hR s t ht hs
    · exact (eventually_le_atBot (-R)).mono fun s hs t ht ↦ hR s t ht hs
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  exact eventually_prod_principal_iff.mpr (hfin ε hε)

end JainFirst.Floer.V4
