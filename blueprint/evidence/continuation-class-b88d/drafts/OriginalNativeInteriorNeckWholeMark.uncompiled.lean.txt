module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentCompact
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentNativeMass
import all JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentContinuation
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow

/-! Whole interior-neck image control from actual padded native mass.
The existing shell and power localization estimate is used in a Darboux
chart chosen small enough for a prescribed target neighborhood. The
continuation version retains its literal equation and source-area term. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer ContinuationBubbles ContinuationRemovable ContinuationCentralSmallEnergy
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM

/-- Small padded area and one outer anchor force the entire closed
interior annulus into any prescribed neighborhood of that anchor. -/
theorem exists_interior_neck_whole_mark_control
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
    (hω : form.IsSymplectic) (hJ : form.Tames J)
    {e : M → W} (he : IsEmbedding e) (heS : ContMDiff I 𝓘(ℝ,W) ∞ e)
    {K : Set M} (hK : IsCompact K) {p : M}
    {Vmark : Set M} (hMark : Vmark ∈ 𝓝 p) :
    ∃ η > 0, ∃ θ > 0, ∀ {u : ℂ → M} {O : Set ℂ}, IsOpen O →
      ContMDiffOn IC I 3 u O →
      (∀ z ∈ O, mfderiv IC I u z Complex.I = J (u z) (mfderiv IC I u z (1:ℂ))) →
      MapsTo u O K → ∀ {c : ℂ} {a b : ℝ}, 0 < a → a ≤ b →
      interiorNeckAnnulus c (a/2) (2*b) ⊆ O →
      dist (e (u (c+(b:ℂ)))) (e p) < η →
      (∫ z in interiorNeckAnnulus c (a/2) (2*b), boundaryAreaDensity form u univ z) < θ →
      MapsTo u (interiorNeckAnnulus c a b) Vmark := by
  obtain ⟨m,χ,hpχ,hχp,hχform⟩ := hω.exists_standardDarbouxChart p
  let F := EuclideanSpace ℝ (Fin m)
  let V := WithLp 2 (F × F)
  let chartLinear : (F × F) ≃L[ℝ] V := (WithLp.prodContinuousLinearEquiv 2 ℝ F F).symm
  let ψ : PartialDiffeomorph I 𝓘(ℝ,V) M V ∞ := χ.trans chartLinear.toPartialDiffeomorph
  let ω₀ : SymplecticForm V := (stdSymplecticForm (V := F)).transport chartLinear.toLinearEquiv
  let J₀ := (AlmostComplexStructure.product F).transport chartLinear.toLinearEquiv
  have hg (v w : V) : ω₀ v (J₀ w) = inner ℝ v w := by
    simp [ω₀,J₀,chartLinear,stdSymplecticForm_apply,AlmostComplexStructure.product_apply]
    exact (WithLp.prod_inner_apply v w).symm
  have hψcoe : (ψ : M → V) = (chartLinear : (F × F) → V) ∘ χ := by
    rw [show ψ = _ from rfl,PartialDiffeomorph.coe_trans,
      ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
    rfl
  have hψsource : ψ.source = χ.source := by
    ext x
    rw [show ψ = _ from rfl,PartialDiffeomorph.trans_source]
    simp [ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  have hp' : p ∈ ψ.source := by rw [hψsource]; exact hpχ
  have hψp : ψ p = 0 := by rw [hψcoe,Function.comp_apply,hχp,map_zero]
  have hψform (x : M) (hx : x ∈ ψ.source) (v w : TangentSpace I x) : form.eval₂ x v w =
      ω₀ (mfderiv I 𝓘(ℝ,V) ψ x v) (mfderiv I 𝓘(ℝ,V) ψ x w) := by
    have hx' : x ∈ χ.source := hψsource ▸ hx
    have hD (t : TangentSpace I x) : (mfderiv I 𝓘(ℝ,V) ψ x t : V) = chartLinear (mvfderiv I χ x t) := by
      rw [← mvfderiv_apply_eq_mfderiv_apply (ψ : M → V) x t,hψcoe]
      exact chartLinear.toContinuousLinearMap.mvfderiv_comp_apply (χ.mdifferentiableAt (by simp) hx') t
    have hωchartLinear (a b : F × F) : ω₀ (chartLinear a) (chartLinear b) = stdSymplecticForm a b := by
      change ((stdSymplecticForm (V := F)).transport chartLinear.toLinearEquiv)
        (chartLinear.toLinearEquiv a) (chartLinear.toLinearEquiv b) = _
      simp only [SymplecticForm.transport_apply,LinearEquiv.symm_apply_apply]
    rw [hD v,hD w,hωchartLinear]
    exact hχform x hx' v w
  have hDarboux (y : V) (hy : y ∈ ψ.target) (v w : V) :
      boundaryChartForm form ψ y ![v,w] = ω₀ v w := by
    let x := ψ.symm y
    have hx : x ∈ ψ.source := ψ.map_target hy
    have hxy : ψ x = y := ψ.right_inv hy
    obtain ⟨v',hv'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective v
    obtain ⟨w',hw'⟩ := (ψ.isInvertible_mfderiv (by simp) hx).surjective w
    have hh := (boundaryChartForm_apply_mfderiv form ψ hx v' w').trans (hψform x hx v' w')
    rw [hv',hw'] at hh
    calc
      _ = boundaryChartForm form ψ (ψ x) ![v,w] :=
        congrArg (fun a : V ↦ boundaryChartForm form ψ a ![v,w]) hxy.symm
      _ = _ := hh
  have h0 : (0 : V) ∈ ψ.target := hψp ▸ ψ.map_source hp'
  have hInv : ψ.symm 0 = p := by
    rw [← hψp]
    exact ψ.left_inv hp'
  have hBack : ContinuousAt ψ.symm (0 : V) :=
    ψ.symm.contMDiffOn.continuousOn.continuousAt (ψ.open_target.mem_nhds h0)
  have hN : ψ.target ∩ ψ.symm ⁻¹' Vmark ∈ 𝓝 (0 : V) :=
    inter_mem (ψ.open_target.mem_nhds h0)
      (hBack.preimage_mem_nhds (by rwa [hInv]))
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.1 hN
  let Kc := closedBall (0 : V) (r/2)
  have hKc : IsCompact Kc := isCompact_closedBall _ _
  have hIn : Kc ⊆ ball (0 : V) r := closedBall_subset_ball (half_lt_self hr)
  have hKW : Kc ⊆ ψ.target := fun _ hz ↦ (hBall (hIn hz)).1
  have hKV : MapsTo ψ.symm Kc Vmark := fun _ hz ↦ (hBall (hIn hz)).2
  have hpN : Kc ∈ 𝓝 (ψ p) := by
    rw [hψp]
    exact closedBall_mem_nhds _ (half_pos hr)
  obtain ⟨η,hη,θ,hθ,hLocal⟩ := exists_interior_neck_darboux_localization
    hJ he heS hK ψ ω₀ J₀ hg hDarboux hKc hKW hp' hpN
  refine ⟨η,hη,θ,hθ,?_⟩
  intro u O hO hu hCR hConf c a b ha hab hWide hNear hSmall
  obtain ⟨hSource,hCoord⟩ := hLocal hO hu hCR hConf ha hab hWide hNear hSmall
  intro z hz
  have h := hKV (hCoord hz)
  exact (congrArg (fun y : M ↦ y ∈ Vmark) (ψ.left_inv (hSource hz))).mp h

/-- Whole-annulus control for the same original physical continuation
map. Smallness is its literal native mass plus physical source area.
Only the actual open source window is required to lie in the interior. -/
theorem exists_original_native_interior_neck_whole_mark_control
    {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {form : SmoothTwoForm I M} (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e)
    (heS : ContMDiff (ModelWithCorners.prod IR I) 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p : M} (hp : p ∈ K)
    {Vmark : Set M} (hMark : Vmark ∈ 𝓝 p) :
    ∃ η > 0, ∃ θ > 0, ∀ {v : R2 → M} {V : Set R2}, IsOpen V → V ⊆ A →
      ContMDiffOn IR I 3 v V → MapsTo v V K →
      (∀ z ∈ V, LocalContinuationEquation D v z) →
      ∀ {c : ℂ} {a b : ℝ}, 0 < a → a ≤ b →
      MapsTo L (interiorNeckAnnulus c (a/2) (2*b)) V →
      dist (e (L (c+(b:ℂ)),v (L (c+(b:ℂ))))) (e (s,p)) < η →
      IntegrableOn (localContinuationDensity D v ∘ L) (interiorNeckAnnulus c (a/2) (2*b)) →
      volume.real (interiorNeckAnnulus c (a/2) (2*b)) +
        (∫ z in interiorNeckAnnulus c (a/2) (2*b), localContinuationDensity D v (L z)) < θ →
      MapsTo (v ∘ L) (interiorNeckAnnulus c a b) Vmark := by
  let J := continuationPhysicalGraphACS hω.2 D
  let KG := A ×ˢ K
  obtain ⟨co,hco,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph form J
    (physicalGraph_horizontal hω.2 D) (physicalGraph_vertical_tame hω.2 D) (hA.prod hK)
  let base : U := ⟨(s,p),hKU ⟨hs,hp⟩⟩
  let Ω := (graphPlaneForm co hco.ne').prod form
  have hΩ : Ω.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hω
  let ΩU : SmoothTwoForm (ModelWithCorners.prod IR I) U :=
    SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure J U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U (fun x hx a ha ↦ hTame x hx a ha)
  let eU : U → W := e ∘ Subtype.val
  have heU : IsEmbedding eU := he.comp Topology.IsEmbedding.subtypeVal
  have heUS : ContMDiff (ModelWithCorners.prod IR I) 𝓘(ℝ,W) ∞ eU := heS.comp contMDiff_subtype_val
  let KU : Set U := Subtype.val ⁻¹' KG
  have hKUeq : Subtype.val '' KU = KG := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hz; exact ⟨⟨z,hKU hz⟩,hz,rfl⟩
  have hKUc : IsCompact KU :=
    Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (by rw [hKUeq]; exact hA.prod hK)
  let Wmark : Set U := {x | (x : R2 × M).2 ∈ Vmark}
  have hProjection : Continuous (fun x : U ↦ (x : R2 × M).2) :=
    continuous_snd.comp continuous_subtype_val
  have hWmark : Wmark ∈ 𝓝 base := hProjection.continuousAt.preimage_mem_nhds hMark
  obtain ⟨η,hη,δ,hδ,hControl⟩ := exists_interior_neck_whole_mark_control
    (hΩ.mpullback_subtype_val U) hJU heU heUS hKUc hWmark
  obtain ⟨C,hC,hArea⟩ := exists_interior_physical_graph_neck_area_bound hω.2 D Ω hA hK
  refine ⟨η,hη,δ/C,div_pos hδ hC,?_⟩
  intro v V hV hVA hv hvK hEq c a b ha hab hWide hNear hInt hMass
  let S := interiorNeckAnnulus c a b
  let T := interiorNeckAnnulus c (a/2) (2*b)
  let O := L ⁻¹' V
  let wR := openGraphLift U base (fixedPhysicalGraph v)
  let w := wR ∘ L
  have hST : S ⊆ T := fun _ hz ↦ ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hO : IsOpen O := hV.preimage Complex.equivRealProdCLM.continuous
  have hvU : MapsTo (fixedPhysicalGraph v) V U := fun z hz ↦ hKU ⟨hVA hz,hvK hz⟩
  have hWR : ContMDiffOn IR (ModelWithCorners.prod IR I) 3 wR V :=
    openGraphLift_smooth_on U base (contMDiff_id.contMDiffOn.prodMk hv) hvU
  have hL : ContMDiff IC IR 3 L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hw : ContMDiffOn IC (ModelWithCorners.prod IR I) 3 w O :=
    hWR.comp hL.contMDiffOn (fun _ hz ↦ hz)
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
      (local_physical_graph_equation hω.2 (hVD z hz) (hEq _ hz)))
  have hAreaEq (z : ℂ) (hz : z ∈ T) :
      boundaryAreaDensity ΩU w univ z = boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ z := by
    rw [complex_density_of_real_map (hWD z (hWide hz)),
      openGraphLift_preserves_density U base (hMem z (hWide hz)),
      interior_graph_area_complex (hVD z (hWide hz))]
  have hBound := (hArea hV hv (fun z hz ↦ ⟨hWide hz,hVA (hWide hz)⟩)
    (fun _ hz ↦ hvK (hWide hz)) (fun _ hz ↦ hEq _ (hWide hz)) hInt).2
  have hSmall : (∫ z in T, boundaryAreaDensity ΩU w univ z) < δ := by
    have hIntegral : (∫ z in T, boundaryAreaDensity ΩU w univ z) =
        ∫ z in T, boundaryAreaDensity Ω (fixedPhysicalGraph v ∘ L) univ z :=
      setIntegral_congr_fun
        (show MeasurableSet T from (isCompact_setOf_le_norm_sub_le _ _ _).measurableSet) hAreaEq
    exact hIntegral.trans_lt
      (hBound.trans_lt (by simpa only [mul_comm C] using (lt_div_iff₀ hC).1 hMass))
  have hAnchorSite : c+(b:ℂ) ∈ S := by
    change a ≤ ‖c+(b:ℂ)-c‖ ∧ ‖c+(b:ℂ)-c‖ ≤ b
    simp only [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (ha.trans_le hab)]
    exact ⟨hab,le_rfl⟩
  have hNearU : dist (eU (w (c+(b:ℂ)))) (eU base) < η := by
    change dist (e (w (c+(b:ℂ)) : R2 × M)) (e (s,p)) < η
    rw [hRec _ (hWide (hST hAnchorSite))]
    exact hNear
  have hMap := hControl hO hw hCR hConf ha hab hWide hNearU hSmall
  intro z hz
  have h := hMap hz
  change (w z : R2 × M).2 ∈ Vmark at h
  rw [hRec z (hWide (hST hz))] at h
  exact h

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_interior_neck_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_interior_neck_whole_mark_control

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_interior_neck_whole_mark_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_original_native_interior_neck_whole_mark_control
