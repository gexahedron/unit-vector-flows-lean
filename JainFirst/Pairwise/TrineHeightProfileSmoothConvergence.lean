module

public import JainFirst.Pairwise.TrineHeightSelectedProfiles
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
public import JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.StripBubble2Native
import all JainFirst.StripBubble2Higher
import all JainFirst.StripCompactnessRescaling
import all JainFirst.Floer.CompactStripShift
import TauCeti.Analysis.Complex.ReImTopology

/-!
# All-order convergence of actual concentration-free trine profiles

The selected family's embedded gradient estimates give all straightened
chart jets, including both closed edges. The actual Hamiltonian flow
then restores every physical chart jet. These are the original translated
maps on the original sequence; no additional higher-derivative hypothesis
or subsequence is used.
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

private theorem profile_strip_thick : complexStrip ⊆ closure (interior complexStrip) := by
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

/-- Every actual physical chart jet converges locally uniformly up to
both strip edges on the original selected sequence. Empty concentration
is the only additional condition on the selected profile. -/
theorem trineSelectedStripProfile_smooth_complex_convergence
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : TrineSelectedStripProfile u c χ) (hZ : p.concentration = ∅) :
    ∀ x : TrineProduct, ∀ k : ℕ, TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k
        (extChartAt I₃ x ∘ ((u n).longitudinalShift (c n)).complexMap) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ p.strip.complexMap) complexStrip)
      atTop (complexStrip ∩ p.strip.complexMap ⁻¹' (extChartAt I₃ x).source) := by
  let w (n : ℕ) := chordFlowStraightenedStrip hω ((u n).longitudinalShift (c n))
  let v := chordFlowStraightenedStrip hω p.strip
  have hval : TendstoLocallyUniformlyOn (fun n ↦ (w n).complexMap) v.complexMap
      atTop complexStrip := by
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    simpa only [hZ, Finset.coe_empty, sdiff_empty] using
      Metric.tendstoLocallyUniformlyOn_iff.1 p.straightened_convergence
  have hgrad : ∀ K, IsCompact K → K ⊆ complexStrip → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (trineSpatialInclusion ∘ (w n).complexMap) complexStrip z‖ ≤ C := by
    simpa only [hZ, Finset.coe_empty, sdiff_empty] using p.embedded_gradient
  have hL₀ : globalTrine = range (B false).embedding := (trineArcBrane_support false).symm
  have hL₁ : chordFlow D 0 1 ⁻¹' globalEquators =
      range (chordFlow D 1 0 ∘ (B true).embedding) := by
    have hSupport : range (B true).embedding = globalEquators := trineArcBrane_support true
    rw [chordFlowReverse_range D hω, hSupport]
  have hbd := trineProfile_homogeneous_original_local_jets
    trineSpatialInclusion_isometry trineSpatialInclusion_isImmersion (hω).isNondegenerate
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
      ((u n).longitudinalShift (c n)).complexMap complexStrip := fun _ hz ↦
    chordFlowStraightenedStrip_complexMap_recover hω ((u n).longitudinalShift (c n)) hz
  have hLimit : EqOn (fun z : ℂ ↦ F (z.im, v.complexMap z))
      p.strip.complexMap complexStrip := fun _ hz ↦
    chordFlowStraightenedStrip_complexMap_recover hω p.strip hz
  intro x k
  have hη : ContMDiffOn I₃ 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) ×
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))) ∞
      (extChartAt I₃ x) (extChartAt I₃ x).source := by
    simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I₃) (x := x))
  have hJets := trineProfile_tendstoLocallyUniformlyOn_jets_fixedTimeMap
    isClosed_complexStrip
    ((convex_halfSpace_im_ge (0 : ℝ)).inter (convex_halfSpace_im_le (1 : ℝ)))
    uniqueDiffOn_strip profile_strip_thick Complex.im Complex.imCLM.contDiff F hF
    v.complexMap_smooth hJoint
    (fun z _ ↦ ⟨1, zero_lt_one, Eventually.of_forall fun n ↦
      (w n).complexMap_smooth.mono inter_subset_left⟩)
    hbd (isOpen_extChartAt_source x) hη k
  have hSet : (complexStrip ∩ (fun z : ℂ ↦ F (z.im, v.complexMap z)) ⁻¹'
      (extChartAt I₃ x).source) = complexStrip ∩ p.strip.complexMap ⁻¹'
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

private theorem profile_uniform_jets_comp_equiv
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

/-- The profile converges smoothly in the original real strip coordinates.
This is exactly the local value and all-chart derivative clause appearing
in the original `StripConvergesWithoutBubbles` relation. -/
theorem trineSelectedStripProfile_smooth_convergence
    {D : StripData trineProductForm}
    {input output : HamiltonianChord D globalTrine globalEquators}
    {u : ℕ → Strip D input output} {c : ℕ → ℝ} {χ : ℝ}
    (p : TrineSelectedStripProfile u c χ) (hZ : p.concentration = ∅) :
    let f := fun n (z : ℝ × ℝ) ↦ stripMap (u n).map (z.1 + c n, z.2)
    let g := stripMap p.strip.map
    TendstoLocallyUniformlyOn f g atTop Floer.closedStrip ∧
      ∀ x (K : Set (ℝ × ℝ)), IsCompact K →
        K ⊆ Floer.closedStrip ∩ g ⁻¹' (extChartAt I₃ x).source → ∀ k,
        TendstoUniformlyOn
          (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ f n) Floer.closedStrip)
          (iteratedFDerivWithin ℝ k (extChartAt I₃ x ∘ g) Floer.closedStrip) atTop K := by
  dsimp only
  let e := Complex.equivRealProdCLM.symm
  have hPre : e ⁻¹' complexStrip = Floer.closedStrip := by
    ext z
    simp only [mem_preimage, complexStrip, mem_ofPred_eq, Floer.closedStrip, e,
      Complex.equivRealProdCLM_symm_apply_im]
  have hMaps : MapsTo e Floer.closedStrip complexStrip := by
    intro z hz
    have h : z ∈ e ⁻¹' complexStrip := hPre.symm ▸ hz
    exact h
  have hMap (n : ℕ) : ((u n).longitudinalShift (c n)).complexMap ∘ e =
      (fun z : ℝ × ℝ ↦ stripMap (u n).map (z.1 + c n, z.2)) := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, e,
      ContinuousLinearEquiv.apply_symm_apply, Strip.longitudinalShift_map,
      stripMap_compactStripShift]
  have hLim : p.strip.complexMap ∘ e = stripMap p.strip.map := by
    funext z
    simp only [Strip.complexMap, Function.comp_def, e, ContinuousLinearEquiv.apply_symm_apply]
  have hC : TendstoLocallyUniformlyOn
      (fun n ↦ ((u n).longitudinalShift (c n)).complexMap) p.strip.complexMap
      atTop complexStrip := by
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    simpa only [hZ, Finset.coe_empty, sdiff_empty] using
      Metric.tendstoLocallyUniformlyOn_iff.1 p.convergence
  constructor
  · have hReal := hC.comp e hMaps e.continuous.continuousOn
    simpa only [hMap, hLim] using hReal
  intro x K hK hSub k
  have hComplexK : e '' K ⊆ complexStrip ∩ p.strip.complexMap ⁻¹' (extChartAt I₃ x).source := by
    rintro z ⟨y, hy, rfl⟩
    refine ⟨hMaps (hSub hy).1, ?_⟩
    change p.strip.complexMap (e y) ∈ (extChartAt I₃ x).source
    change (p.strip.complexMap ∘ e) y ∈ (extChartAt I₃ x).source
    rw [hLim]
    exact (hSub hy).2
  have hJet := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (hK.image e.continuous)).1
      ((trineSelectedStripProfile_smooth_complex_convergence p hZ x k).mono hComplexK)
  have hReal := profile_uniform_jets_comp_equiv e uniqueDiffOn_strip
    (fun _ hz ↦ hMaps (hSub hz).1) k hJet
  simpa only [hPre, Function.comp_assoc, hMap, hLim] using hReal

end JainFirst.Pairwise.TrineAmbient
