module

public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceFlow
public import JainFirst.Pairwise.TrineHeightStationaryPlanes
public import JainFirst.Pairwise.TrineSpatialReverseTrace
public import JainFirst.Pairwise.TrineSpatialSectionBoundaryAxes
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripBubble2Native
import all JainFirst.StripBubble2Higher
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.CompactStripShift
import TauCeti.Analysis.Complex.ReImTopology

/-!
# All physical chart jets from closed-strip value convergence

The homogeneous elliptic bootstrap applies to any original strip sequence
with compact first-gradient bounds, rather than only to an extracted
selected-profile structure. Hamiltonian straightening preserves the
original closed-strip value convergence, and the forward flow restores
every physical derivative on the same sequence.

This analytic step does not construct native recovery or a collar. The
separate C0-gradient theorem discharges its first-gradient premise.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "I₃" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "B" => trineArcBrane
local notation "hω" => isSymplectic_trineProductForm

local instance : IsManifold (B false).model ∞ (B false).carrier :=
  trineArcBrane_isManifold false
local instance : IsManifold (B true).model ∞ (B true).carrier :=
  trineArcBrane_isManifold true
local instance : (B false).model.Boundaryless := trineArcBrane_boundaryless false
local instance : (B true).model.Boundaryless := trineArcBrane_boundaryless true
local instance : CompactSpace (B false).carrier := trineArcBrane_compactSpace false
local instance : CompactSpace (B true).carrier := trineArcBrane_compactSpace true

/-- The actual reverse Hamiltonian time map preserves locally uniform
convergence on the entire closed strip, including its boundary edges. -/
theorem trineGluingCompact_straightened_convergence
    {D : StripData trineProductForm}
    {input output input' output' : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (v : Strip D input' output')
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v.complexMap atTop complexStrip) :
    TendstoLocallyUniformlyOn
      (fun n ↦ (chordFlowStraightenedStrip hω (u n)).complexMap)
      (chordFlowStraightenedStrip hω v).complexMap atTop complexStrip := by
  let F (q : ℝ × TrineProduct) := chordFlow D q.1 0 q.2
  have hFsm : ContMDiff ((𝓘(ℝ)).prod I₃) I₃ ∞ F :=
    (chordFlow_contMDiff D (hω).isNondegenerate).comp
      ((contMDiff_fst.prodMk contMDiff_const).prodMk contMDiff_snd)
  have hF : Continuous F := hFsm.continuous
  have hTime (z : ℂ) : Tendsto (fun q : ℕ × ℂ ↦ q.2.im)
      (atTop ×ˢ 𝓝[complexStrip] z) (𝓝 z.im) :=
    continuous_im.continuousWithinAt.tendsto.comp tendsto_snd
  have hPhysical (z : ℂ) (hz : z ∈ complexStrip) :
      Tendsto (fun q : ℕ × ℂ ↦ (u q.1).complexMap q.2)
        (atTop ×ˢ 𝓝[complexStrip] z) (𝓝 (v.complexMap z)) :=
    HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hval
      (v.complexMap_smooth.continuousOn z hz)
  have hTransformed : TendstoLocallyUniformlyOn
      (fun n z ↦ F (z.im, (u n).complexMap z))
      (fun z ↦ F (z.im, v.complexMap z)) atTop complexStrip := by
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.2
    intro z hz
    have hSource := (hF.tendsto (z.im, v.complexMap z)).comp
      ((hTime z).prodMk_nhds (hPhysical z hz))
    have hLimit := (hF.tendsto (z.im, v.complexMap z)).comp
      ((hTime z).prodMk_nhds
        ((v.complexMap_smooth.continuousOn z hz).tendsto.comp tendsto_snd))
    exact (hLimit.prodMk_nhds hSource).mono_right (nhds_le_uniformity _)
  have hReadback {i o : HamiltonianChord D globalTrine globalEquators}
      (w : Strip D i o) (z : ℂ) (hz : z ∈ complexStrip) :
      F (z.im, w.complexMap z) =
        (chordFlowStraightenedStrip hω w).complexMap z := by
    have h := congrArg (chordFlow D z.im 0)
      (chordFlowStraightenedStrip_complexMap_recover hω w hz)
    rw [chordFlow_trans D (hω).isNondegenerate, chordFlow_self] at h
    exact h.symm
  exact (hTransformed.congr (fun n z hz ↦ hReadback (u n) z hz)).congr_right
    (fun z hz ↦ hReadback v z hz)

private theorem gluingCompact_strip_thick : complexStrip ⊆ closure (interior complexStrip) := by
  let Ω : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  have hΩ : IsOpen Ω := isOpen_Ioo.preimage continuous_im
  have hΩS : Ω ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hClosure : closure Ω = complexStrip := by
    rw [show Ω = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    rfl
  calc
    complexStrip = closure Ω := hClosure.symm
    _ ⊆ closure (interior complexStrip) := closure_mono (interior_maximal hΩS hΩ)

/-- Closed-strip value convergence and compact bounds for the actual
straightened first derivatives imply convergence of every physical chart
jet. No subsequence or change of strip representatives is made. -/
theorem trineGluingCompact_smooth_complex_convergence_of_gradient
    {D : StripData trineProductForm}
    {input output input' output' : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (v₀ : Strip D input' output')
    (hPhysical : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v₀.complexMap atTop complexStrip)
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (trineSpatialInclusion ∘
        (chordFlowStraightenedStrip hω (u n)).complexMap) complexStrip z‖ ≤ C) :
    ∀ x : TrineProduct, ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ (u n).complexMap) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ v₀.complexMap) complexStrip)
      atTop (complexStrip ∩ v₀.complexMap ⁻¹' (extChartAt I₃ x).source) := by
  let w (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let v := chordFlowStraightenedStrip hω v₀
  have hval : TendstoLocallyUniformlyOn (fun n ↦ (w n).complexMap) v.complexMap
      atTop complexStrip := trineGluingCompact_straightened_convergence u v₀ hPhysical
  have hL₀ : globalTrine = range (B false).embedding := (trineArcBrane_support false).symm
  have hL₁ : chordFlow D 0 1 ⁻¹' globalEquators =
      range (chordFlow D 1 0 ∘ (B true).embedding) := by
    have hSupport : range (B true).embedding = globalEquators := trineArcBrane_support true
    rw [chordFlowReverse_range D hω, hSupport]
  have hbd := trineProfile_homogeneous_original_local_jets
    (Isometry.of_dist_eq trineSpatialInclusion_dist)
    (contMDiff_trineSpatialInclusion.isImmersion_of_injective_mfderiv
      (by simp) trineSpatialInclusion_derivative_injective) (hω).isNondegenerate
    (trineArcBrane_lagrangian false)
    (chordFlowReverse_lagrangianEmbedding D hω (trineArcBrane_lagrangian true) 1)
    hL₀ hL₁ w (fun _ _ ↦ rfl) v hval hgrad
  let F (q : ℝ × TrineProduct) : TrineProduct := chordFlow D 0 q.1 q.2
  have hF : ContMDiff ((𝓘(ℝ)).prod I₃) I₃ ∞ F :=
    (chordFlow_contMDiff D (hω).isNondegenerate).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hJoint (z : ℂ) (hz : z ∈ complexStrip) :
      Tendsto (fun q : ℕ × ℂ ↦ (w q.1).complexMap q.2)
        (atTop ×ˢ 𝓝[complexStrip] z) (𝓝 (v.complexMap z)) :=
    HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hz hval
      (v.complexMap_smooth.continuousOn z hz)
  have hSource (n : ℕ) : EqOn (fun z : ℂ ↦ F (z.im, (w n).complexMap z))
      (u n).complexMap complexStrip := fun _ hz ↦
    chordFlowStraightenedStrip_complexMap_recover hω (u n) hz
  have hLimit : EqOn (fun z : ℂ ↦ F (z.im, v.complexMap z))
      v₀.complexMap complexStrip := fun _ hz ↦
    chordFlowStraightenedStrip_complexMap_recover hω v₀ hz
  intro x k
  have hη : ContMDiffOn I₃ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∞
      (extChartAt I₃ x) (extChartAt I₃ x).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I₃) (x := x))
  have hJets := trineProfile_tendstoLocallyUniformlyOn_jets_fixedTimeMap
    isClosed_complexStrip
    ((convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ)))
    uniqueDiffOn_strip gluingCompact_strip_thick Complex.im Complex.imCLM.contDiff F hF
    v.complexMap_smooth hJoint
    (fun z _ ↦ ⟨1, zero_lt_one, Eventually.of_forall fun n ↦
      (w n).complexMap_smooth.mono inter_subset_left⟩)
    hbd (isOpen_extChartAt_source x) hη k
  have hSet : (complexStrip ∩ (fun z : ℂ ↦ F (z.im, v.complexMap z)) ⁻¹'
      (extChartAt I₃ x).source) = complexStrip ∩ v₀.complexMap ⁻¹'
        (extChartAt I₃ x).source := by
    ext z
    by_cases hz : z ∈ complexStrip
    · simp only [mem_inter_iff, mem_preimage, hz, true_and, hLimit hz]
    · simp only [mem_inter_iff, hz, false_and]
  rw [hSet] at hJets
  refine (hJets.congr (fun n z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact iteratedFDerivWithin_congr
      (fun w hw ↦ congrArg (extChartAt I₃ x) (hSource n hw)) hz.1 k
  · exact iteratedFDerivWithin_congr
      (fun w hw ↦ congrArg (extChartAt I₃ x) (hLimit hw)) hz.1 k

private theorem gluingCompact_uniform_jets_comp_equiv
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : E ≃L[ℝ] F) {K : Set E} {T : Set F} {f : ℕ → F → G} {g : F → G}
    (hT : UniqueDiffOn ℝ T) (hK : K ⊆ e ⁻¹' T) (k : ℕ)
    (h : TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n) T)
      (iteratedFDerivWithin ℝ k g T) atTop (e '' K)) :
    TendstoUniformlyOn (fun n ↦ iteratedFDerivWithin ℝ k (f n ∘ e) (e ⁻¹' T))
      (iteratedFDerivWithin ℝ k (g ∘ e) (e ⁻¹' T)) atTop K := by
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := G)
    (fun _ : Fin k ↦ e.toContinuousLinearMap)
  have hp := (h.comp e).mono (show K ⊆ e ⁻¹' (e '' K) from subset_preimage_image _ _)
  have hA := A.uniformContinuous.comp_tendstoUniformlyOn hp
  refine (hA.congr (.of_forall fun n z hz ↦ ?_)).congr_right (fun z hz ↦ ?_)
  · exact (e.iteratedFDerivWithin_comp_right (f n) hT (hK hz) k).symm
  · exact (e.iteratedFDerivWithin_comp_right g hT (hK hz) k).symm

/-- The same all-order convergence in the original real strip
coordinates, on every compact closed-strip window in a target chart. -/
theorem trineGluingCompact_smooth_convergence_of_gradient
    {D : StripData trineProductForm}
    {input output input' output' : HamiltonianChord D globalTrine globalEquators}
    (u : ℕ → Strip D input output) (v₀ : Strip D input' output')
    (hPhysical : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap)
      v₀.complexMap atTop complexStrip)
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (trineSpatialInclusion ∘
        (chordFlowStraightenedStrip hω (u n)).complexMap) complexStrip z‖ ≤ C) :
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (u n).map) (stripMap v₀.map)
      atTop Floer.closedStrip ∧
      ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
        K ⊆ Floer.closedStrip ∩ (stripMap v₀.map) ⁻¹' (extChartAt I₃ x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap (u n).map)
            Floer.closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ stripMap v₀.map) Floer.closedStrip)
          atTop K := by
  let e := Complex.equivRealProdCLM.symm
  have hPre : e ⁻¹' complexStrip = Floer.closedStrip := by
    ext z
    simp only [mem_preimage, complexStrip, mem_ofPred_eq, Floer.closedStrip, e,
      Complex.equivRealProdCLM_symm_apply_im]
  have hMaps : MapsTo e Floer.closedStrip complexStrip := by
    intro z hz
    have h : z ∈ e ⁻¹' complexStrip := hPre.symm ▸ hz
    exact h
  have hMap (n : ℕ) : (u n).complexMap ∘ e =
      stripMap (u n).map := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, e,
      ContinuousLinearEquiv.apply_symm_apply]
  have hLim : v₀.complexMap ∘ e = stripMap v₀.map := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, e, ContinuousLinearEquiv.apply_symm_apply]
  constructor
  · have hReal := hPhysical.comp e hMaps e.continuous.continuousOn
    simpa only [hMap, hLim] using hReal
  intro x K hK hSub k
  have hComplexK : e '' K ⊆ complexStrip ∩ v₀.complexMap ⁻¹' (extChartAt I₃ x).source := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨hMaps (hSub hy).1, ?_⟩
    change v₀.complexMap (e y) ∈ (extChartAt I₃ x).source
    change (v₀.complexMap ∘ e) y ∈ (extChartAt I₃ x).source
    rw [hLim]
    exact (hSub hy).2
  have hJet := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hK.image e.continuous)).1
      ((trineGluingCompact_smooth_complex_convergence_of_gradient u v₀ hPhysical hgrad x k).mono hComplexK)
  have hReal := gluingCompact_uniform_jets_comp_equiv e uniqueDiffOn_strip
    (fun _ hz ↦ hMaps (hSub hz).1) k hJet
  simpa only [hPre, Function.comp_assoc, hMap, hLim] using hReal

end JainFirst.Pairwise.TrineAmbient
