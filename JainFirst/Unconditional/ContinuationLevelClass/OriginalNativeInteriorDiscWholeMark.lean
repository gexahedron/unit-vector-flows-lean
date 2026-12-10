module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentSmallGradient
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentNativeMass
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentContinuation
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow

/-! Whole interior-disc oscillation for the literal continuation equation.
The mass is the genuine native density plus the physical source area.
No boundary condition or common small image chart is assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles ContinuationRemovable ContinuationCentralSmallEnergy
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM

private theorem exists_small_area_interior_disc_oscillation
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {Ω : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hJ : Ω.Tames J) {e : M → W} (he : IsEmbedding e)
    (heS : ContMDiff I 𝓘(ℝ,W) ∞ e) {K : Set M} (hK : IsCompact K)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {w : ℂ → M} {O : Set ℂ}, IsOpen O →
      ContMDiffOn IC I 3 w O →
      (∀ z ∈ O, mfderiv IC I w z Complex.I = J (w z) (mfderiv IC I w z (1:ℂ))) →
      MapsTo w O K → ∀ {c : ℂ} {r : ℝ}, 0 < r → closedBall c r ⊆ O →
      (∫ z in closedBall c r, boundaryAreaDensity Ω w univ z) < δ →
      ∀ x ∈ ball c (r/2), ∀ y ∈ ball c (r/2), dist (e (w x)) (e (w y)) < η := by
  obtain ⟨δ,hδ,hGrad⟩ := exists_interior_small_scaled_gradient hJ he heS hK
    (show 0 < η/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro w O hO hw hCR hwK c r hr hDisk hMass
  let T := closedBall c r
  let S := ball c (r/2)
  have hSO : S ⊆ O := (ball_subset_closedBall.trans
    (closedBall_subset_closedBall (half_le_self hr.le))).trans hDisk
  have hInt : IntegrableOn (boundaryAreaDensity Ω w univ) T := by
    refine ContinuousOn.integrableOn_compact (isCompact_closedBall _ _) ?_
    refine ((StableExtraction.continuousOn_boundaryAreaDensity Ω hO.uniqueDiffOn
      (hw.of_le (by norm_num))).mono hDisk).congr ?_
    intro z hz
    rw [boundaryAreaDensity,boundaryAreaDensity,mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (hO.mem_nhds (hDisk hz))]
  have hNonneg (z : ℂ) (hz : z ∈ T) : 0 ≤ boundaryAreaDensity Ω w univ z := by
    rw [boundaryAreaDensity,mfderivWithin_univ,hCR z (hDisk hz)]
    by_cases h : mfderiv IC I w z (1:ℂ) = 0
    · simp [h]
    · exact ((SmoothTwoForm.tames_iff.1 hJ) _ _ h).le
  have hEach (z : ℂ) (hz : z ∈ S) : closedBall z (r/2) ⊆ T := by
    intro y hy
    have h := dist_triangle y z c
    rw [mem_closedBall] at hy ⊢
    have hz' : dist z c < r/2 := mem_ball.1 hz
    linarith
  have hDer (z : ℂ) (hz : z ∈ S) :
      ‖fderiv ℝ (e ∘ w) z‖ ≤ (η/4)/(r/2) := by
    have hSub : ball z (r/2) ⊆ T := ball_subset_closedBall.trans (hEach z hz)
    have hSmall := (setIntegral_mono_set hInt
      (ae_restrict_of_forall_mem measurableSet_closedBall hNonneg) hSub.eventuallySubset).trans_lt hMass
    have h := hGrad hO hw hCR hwK (half_pos hr) ((hEach z hz).trans hDisk)
      (hInt.mono_set hSub) hSmall
    exact ((lt_div_iff₀ (half_pos hr)).2 (by simpa only [mul_comm] using h)).le
  have hd (z : ℂ) (hz : z ∈ S) : DifferentiableAt ℝ (e ∘ w) z :=
    ((contMDiffOn_iff_contDiffOn.1
      ((heS.of_le (by simp)).comp_contMDiffOn hw)).contDiffAt
        (hO.mem_nhds (hSO hz))).differentiableAt (by norm_num)
  intro x hx y hy
  have hNorm := (convex_ball c (r/2)).norm_image_sub_le_of_norm_fderiv_le hd hDer hy hx
  have hDist : ‖x-y‖ ≤ r := by
    rw [← dist_eq_norm]
    have hcy : dist c y < r/2 := by simpa only [dist_comm] using mem_ball.1 hy
    linarith [dist_triangle x c y,mem_ball.1 hx]
  have hMul : (η/4)/(r/2)*r = η/2 := by field_simp [hr.ne'] <;> norm_num
  have hNear := hNorm.trans (mul_le_mul_of_nonneg_left hDist
    (by positivity : 0 ≤ (η/4)/(r/2)))
  rw [hMul] at hNear
  have hNear' : dist (e (w x)) (e (w y)) ≤ η/2 := by
    simpa only [Function.comp_apply,dist_eq_norm] using hNear
  exact hNear'.trans_lt (by linarith)

/-- A sufficiently small whole physical interior-disc mass forces
small oscillation of the same original local continuation map on the
smaller disc. The literal source area is retained in the threshold.
The embedding target needs only its actual normed-space structure. -/
theorem exists_original_native_interior_disc_oscillation
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {form : SmoothTwoForm I M} (hf : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : Isometry e)
    (heS : ContMDiff (ModelWithCorners.prod IR I) 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p : M} (hp : p ∈ K) {η : ℝ} (hη : 0 < η) :
    ∃ θ > 0, ∀ {v : R2 → M} {V : Set R2}, IsOpen V → V ⊆ A →
      ContMDiffOn IR I 3 v V → MapsTo v V K →
      (∀ z ∈ V, LocalContinuationEquation D v z) →
      ∀ {c : ℂ} {r : ℝ}, 0 < r → MapsTo L (closedBall c r) V →
      IntegrableOn (localContinuationDensity D v ∘ L) (closedBall c r) →
      volume.real (closedBall c r) + (∫ z in closedBall c r, localContinuationDensity D v (L z)) < θ →
      ∀ x ∈ ball c (r/2), ∀ y ∈ ball c (r/2), dist (v (L x)) (v (L y)) < η := by
  let J := continuationPhysicalGraphACS hf.2 D
  let KG := A ×ˢ K
  obtain ⟨co,hco,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph form J
    (physicalGraph_horizontal hf.2 D) (physicalGraph_vertical_tame hf.2 D) (hA.prod hK)
  let base : U := ⟨(s,p),hKU ⟨hs,hp⟩⟩
  let Ω := (graphPlaneForm co hco.ne').prod form
  let ΩU : SmoothTwoForm (ModelWithCorners.prod IR I) U :=
    SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure J U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U (fun x hx a ha ↦ hTame x hx a ha)
  let eU : U → W := e ∘ Subtype.val
  have heU : IsEmbedding eU := he.isEmbedding.comp Topology.IsEmbedding.subtypeVal
  have heUS : ContMDiff (ModelWithCorners.prod IR I) 𝓘(ℝ,W) ∞ eU := heS.comp contMDiff_subtype_val
  let KU : Set U := Subtype.val ⁻¹' KG
  have hKUeq : Subtype.val '' KU = KG := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hz; exact ⟨⟨z,hKU hz⟩,hz,rfl⟩
  have hKUc : IsCompact KU :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [hKUeq]; exact hA.prod hK)
  obtain ⟨δ,hδ,hOsc⟩ := exists_small_area_interior_disc_oscillation hJU heU heUS hKUc hη
  obtain ⟨C,hC,hArea⟩ := exists_interior_physical_graph_neck_area_bound hf.2 D Ω hA hK
  refine ⟨δ/C,div_pos hδ hC,?_⟩
  intro v V hV hVA hv hvK hEq c r hr hDisk hInt hMass
  let O := L ⁻¹' V
  let wR := openGraphLift U base (fixedPhysicalGraph v)
  let w := wR ∘ L
  have hO : IsOpen O := hV.preimage Complex.equivRealProdCLM.continuous
  have hvU : MapsTo (fixedPhysicalGraph v) V U := fun z hz ↦ hKU ⟨hVA hz,hvK hz⟩
  have hWR : ContMDiffOn IR (ModelWithCorners.prod IR I) 3 wR V :=
    openGraphLift_smooth_on U base (contMDiff_id.contMDiffOn.prodMk hv) hvU
  have hL : ContMDiff IC IR 3 L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hw : ContMDiffOn IC (ModelWithCorners.prod IR I) 3 w O := hWR.comp hL.contMDiffOn (fun _ hz ↦ hz)
  have hRec (z : ℂ) (hz : z ∈ O) : (w z : R2 × M) = (L z,v (L z)) :=
    openGraphLift_read U base (fixedPhysicalGraph v) (hvU hz)
  have hConf : MapsTo w O KU := by
    intro z hz
    change (w z : R2 × M) ∈ KG
    rw [hRec z hz]
    exact ⟨hVA hz,hvK hz⟩
  have hVD (z : ℂ) (hz : z ∈ O) : MDifferentiableAt IR I v (L z) :=
    (hv.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)
  have hWD (z : ℂ) (hz : z ∈ O) : MDifferentiableAt IR (ModelWithCorners.prod IR I) wR (L z) :=
    (hWR.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)
  have hMem (z : ℂ) (hz : z ∈ O) : ∀ᶠ x in 𝓝 (L z), fixedPhysicalGraph v x ∈ U :=
    Filter.mem_of_superset (hV.mem_nhds hz) (fun _ hx ↦ hvU hx)
  have hCR (z : ℂ) (hz : z ∈ O) : mfderiv IC (ModelWithCorners.prod IR I) w z Complex.I =
      JU (w z) (mfderiv IC (ModelWithCorners.prod IR I) w z (1:ℂ)) :=
    complexify_graph_CR (hWD z hz) (openGraphLift_preserves_graph_equation U base (hMem z hz)
      (local_physical_graph_equation hf.2 (hVD z hz) (hEq _ hz)))
  have hAreaEq (z : ℂ) (hz : z ∈ closedBall c r) :
      boundaryAreaDensity ΩU w univ z = boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ z := by
    rw [complex_density_of_real_map (hWD z (hDisk hz)),
      openGraphLift_preserves_density U base (hMem z (hDisk hz)),
      interior_graph_area_complex (hVD z (hDisk hz))]
  have hBall : interiorNeckAnnulus c 0 r = closedBall c r := by
    ext z
    change (0 ≤ ‖z-c‖ ∧ ‖z-c‖ ≤ r) ↔ dist z c ≤ r
    simp only [norm_nonneg,true_and,dist_eq_norm]
  have hArea' := (hArea hV hv (z₀ := c) (a := 0) (b := r)
    (fun z hz ↦ ⟨hDisk (hBall ▸ hz),hVA (hDisk (hBall ▸ hz))⟩)
    (fun z hz ↦ hvK (hDisk (hBall ▸ hz))) (fun z hz ↦ hEq _ (hDisk (hBall ▸ hz)))
    (hBall.symm ▸ hInt)).2
  rw [hBall] at hArea'
  have hSmall : (∫ z in closedBall c r, boundaryAreaDensity ΩU w univ z) < δ := by
    rw [setIntegral_congr_fun measurableSet_closedBall hAreaEq]
    exact hArea'.trans_lt (by simpa only [mul_comm C] using (lt_div_iff₀ hC).1 hMass)
  intro x hx y hy
  have hxD : x ∈ closedBall c r :=
    ball_subset_closedBall (ball_subset_ball (half_le_self hr.le) hx)
  have hyD : y ∈ closedBall c r :=
    ball_subset_closedBall (ball_subset_ball (half_le_self hr.le) hy)
  have h := hOsc hO hw hCR hConf hr hDisk hSmall x hx y hy
  change dist (e (w x : R2 × M)) (e (w y : R2 × M)) < η at h
  rw [hRec x (hDisk hxD),hRec y (hDisk hyD),he.dist_eq,Prod.dist_eq] at h
  exact (le_max_right _ _).trans_lt h

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_interior_disc_oscillation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_interior_disc_oscillation
