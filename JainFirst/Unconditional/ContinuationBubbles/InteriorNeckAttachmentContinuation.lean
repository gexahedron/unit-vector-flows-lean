module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentCompact
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentNativeMass
public import JainFirst.Unconditional.ContinuationRemovable.InteriorGraph
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.OpenGraphWindow
import all JainFirst.Floer.Strip

/-! The genuine nonautonomous continuation equation on an isolated
interior neck, with only original padded native energy plus source area. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Real Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationCentralSmallEnergy ContinuationRemovable
  ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  {form : SmoothTwoForm I M}

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ,R2)
local notation "IG" => ModelWithCorners.prod 𝓘(ℝ,R2) I
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "L" => Complex.equivRealProdCLM

private theorem complex_density_of_real_map
    {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    {Ω : SmoothTwoForm I' N} {w : R2 → N} {z : ℂ}
    (hw : MDifferentiableAt IR I' w (L z)) :
    boundaryAreaDensity Ω (w ∘ L) univ z =
      Ω.floerEnergyDensity (fun _ _ ↦ 0) (fun _ _ ↦ 0) w (L z) := by
  have hL : MDifferentiableAt IC IR L z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp)
  have hd (a : ℂ) : mfderiv IC I' (w ∘ L) z a = mfderiv IR I' w (L z) (L a) := by
    rw [mfderiv_comp z hw hL,mfderiv_eq_fderiv,Complex.equivRealProdCLM.fderiv]
    rfl
  rw [boundaryAreaDensity,mfderivWithin_univ,SmoothTwoForm.floerEnergyDensity_zero,hd,hd]
  rfl

/-- The actual local original continuation maps give exact matching on an
interior neck. Smallness is measured by their literal original native
padded annulus mass plus its Euclidean source area. Compact confinement
is sufficient; no common Darboux chart or homogeneous replacement of the
original continuation datum is assumed. -/
theorem exists_native_interior_neck_attachment
    (hω : form.IsSymplectic) (D : ContinuationData form)
    {e : R2 × M → W} (he : IsEmbedding e) (heS : ContMDiff IG 𝓘(ℝ,W) ∞ e)
    {A : Set R2} (hA : IsCompact A) {K : Set M} (hK : IsCompact K)
    {s : R2} (hs : s ∈ A) {p : M} (hp : p ∈ K) :
    ∃ η > 0, ∃ θ > 0,
      ∀ {v : ℕ → R2 → M} {c : ℕ → ℂ} {ε ρ : ℕ → ℝ}
      (_hc : Tendsto c atTop (𝓝 (Complex.equivRealProdCLM.symm s)))
      (_hε : ∀ n, 0 < ε n) (_hρ : ∀ n, 0 < ρ n)
      (_hε₀ : Tendsto ε atTop (𝓝 0)) (_hρ₀ : Tendsto ρ atTop (𝓝 0))
      (_hRatio : Tendsto (fun n ↦ ε n / ρ n) atTop (𝓝 0)) {a b : ℝ} (_ha : 0 < a) (_hb : 0 < b)
      (_hPadded : ∀ᶠ n in atTop,
        let T := interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
        ∃ V : Set R2, IsOpen V ∧ V ⊆ A ∧ ContMDiffOn IR I 3 (v n) V ∧ MapsTo (v n) V K ∧
          MapsTo L T V ∧ (∀ z ∈ V, LocalContinuationEquation D (v n) z) ∧
          IntegrableOn (localContinuationDensity D (v n) ∘ L) T ∧
          volume.real T + (∫ z in T, localContinuationDensity D (v n) (L z)) < θ)
      (_hAnchor : ∀ᶠ n in atTop,
        dist (e (L (c n + (ρ n*b : ℝ)),v n (L (c n + (ρ n*b : ℝ))))) (e (s,p)) < η)
      {parent child : ℝ → M} {q : M} (_hq : q ∈ K)
      (_hPK : ∀ t, parent t ∈ K) (_hCK : ∀ R, child R ∈ K)
      (_hParent : Tendsto parent (𝓝[>] (0 : ℝ)) (𝓝 p)) (_hChild : Tendsto child atTop (𝓝 q))
      (_hOut : ∀ t ∈ Ioo 0 (2*b/3),
        Tendsto (fun n ↦ v n (L (c n + (ρ n*t : ℝ)))) atTop (𝓝 (parent t)))
      (_hIn : ∀ R ≥ 2*a, Tendsto (fun n ↦ v n (L (c n + (ε n*R : ℝ)))) atTop (𝓝 (child R))),
      p = q := by
  let J := continuationPhysicalGraphACS hω.2 D
  let Kgraph := A ×ˢ K
  obtain ⟨co,hco,U,hKU,hTame⟩ := exists_tame_open_neighborhood_of_confined_graph form J
    (physicalGraph_horizontal hω.2 D) (physicalGraph_vertical_tame hω.2 D) (hA.prod hK)
  let base : U := ⟨(s,p),hKU ⟨hs,hp⟩⟩
  let Ω := (graphPlaneForm co hco.ne').prod form
  have hΩ : Ω.IsSymplectic := (SymplecticForm.isSymplectic_constSmooth _).prod hω
  let ΩU : SmoothTwoForm IG U := SmoothForm.mpullback (Subtype.val : U → R2 × M) contMDiff_subtype_val Ω
  let JU := restrictGraphStructure J U
  have hJU : ΩU.Tames JU := restrictGraphStructure_tame U (fun x hx a ha ↦ hTame x hx a ha)
  let eU : U → W := e ∘ Subtype.val
  have heU : IsEmbedding eU := he.comp Topology.IsEmbedding.subtypeVal
  have heUS : ContMDiff IG 𝓘(ℝ,W) ∞ eU := heS.comp contMDiff_subtype_val
  let KU : Set U := Subtype.val ⁻¹' Kgraph
  have hKUeq : Subtype.val '' KU = Kgraph := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hz; exact ⟨⟨z,hKU hz⟩,hz,rfl⟩
  have hKUc : IsCompact KU := Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr (hKUeq ▸ hA.prod hK)
  obtain ⟨η,hη,θ,hθ,hMatch⟩ := exists_interior_neck_attachment_of_compact_padded_area
    (hΩ.mpullback_subtype_val U) hJU heU heUS hKUc base
  obtain ⟨C,hC,hAreaBound⟩ := exists_interior_physical_graph_neck_area_bound hω.2 D Ω hA hK
  refine ⟨η,hη,θ/C,div_pos hθ hC,?_⟩
  intro v c ε ρ hc hε hρ hε₀ hρ₀ hRatio a b ha hb hPadded hAnchor parent child q hq hPK hCK
    hParent hChild hOut hIn
  let wR (n : ℕ) := openGraphLift U base (fixedPhysicalGraph (v n))
  let w (n : ℕ) := wR n ∘ L
  let parentU (t : ℝ) : U := ⟨(s,parent t),hKU ⟨hs,hPK t⟩⟩
  let childU (r : ℝ) : U := ⟨(s,child r),hKU ⟨hs,hCK r⟩⟩
  let qU : U := ⟨(s,q),hKU ⟨hs,hq⟩⟩
  have hRec (n : ℕ) {V : Set R2} (hVA : V ⊆ A) (hvK : MapsTo (v n) V K)
      {z : ℂ} (hz : L z ∈ V) : (w n z : R2 × M) = (L z,v n (L z)) :=
    openGraphLift_read U base (fixedPhysicalGraph (v n))
      (hKU (show fixedPhysicalGraph (v n) (L z) ∈ Kgraph from ⟨hVA hz,hvK hz⟩))
  have hUData : ∀ᶠ n in atTop,
      ∃ O : Set ℂ, IsOpen O ∧ ContMDiffOn IC IG 3 (w n) O ∧
        interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b)) ⊆ O ∧ MapsTo (w n) O KU ∧
        (∀ z ∈ O, mfderiv IC IG (w n) z Complex.I = JU (w n z) (mfderiv IC IG (w n) z (1 : ℂ))) ∧
        (∫ z in interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b)),
          boundaryAreaDensity ΩU (w n) univ z) < θ := by
    filter_upwards [hPadded] with n hn
    obtain ⟨V,hV,hVA,hv,hvK,hTV,hEq,hInt,hMass⟩ := hn
    let T := interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b))
    let O := L ⁻¹' V
    have hO : IsOpen O := hV.preimage Complex.equivRealProdCLM.continuous
    have hTO : T ⊆ O := hTV
    have hvU : MapsTo (fixedPhysicalGraph (v n)) V U := fun z hz ↦ hKU ⟨hVA hz,hvK hz⟩
    have hSmooth : ContMDiffOn IR IG 3 (wR n) V :=
      openGraphLift_smooth_on U base (contMDiff_id.contMDiffOn.prodMk hv) hvU
    have hL : ContMDiff IC IR 3 L := Complex.equivRealProdCLM.contDiff.contMDiff
    have hWS : ContMDiffOn IC IG 3 (w n) O := hSmooth.comp hL.contMDiffOn (fun _ hz ↦ hz)
    have hVD (z : ℂ) (hz : z ∈ O) : MDifferentiableAt IR I (v n) (L z) :=
      (hv.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)
    have hWR (z : ℂ) (hz : z ∈ O) : MDifferentiableAt IR IG (wR n) (L z) :=
      (hSmooth.contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)
    have hMem (z : ℂ) (hz : z ∈ O) : ∀ᶠ x in 𝓝 (L z), fixedPhysicalGraph (v n) x ∈ U :=
      Filter.mem_of_superset (hV.mem_nhds hz) (fun _ h ↦ hvU h)
    have hCR (z : ℂ) (hz : z ∈ O) : mfderiv IC IG (w n) z Complex.I =
        JU (w n z) (mfderiv IC IG (w n) z (1 : ℂ)) :=
      complexify_graph_CR (hWR z hz) (openGraphLift_preserves_graph_equation U base (hMem z hz)
        (local_physical_graph_equation hω.2 (hVD z hz) (hEq _ hz)))
    have hAreaEq (z : ℂ) (hz : z ∈ T) : boundaryAreaDensity ΩU (w n) univ z =
        boundaryAreaDensity Ω (fixedPhysicalGraph (v n) ∘ L) univ z := by
      rw [complex_density_of_real_map (hWR z (hTO hz)),
        openGraphLift_preserves_density U base (hMem z (hTO hz)),interior_graph_area_complex (hVD z (hTO hz))]
    have hA' := (hAreaBound hV hv (fun z hz ↦ ⟨hTV hz,hVA (hTV hz)⟩)
      (fun _ hz ↦ hvK (hTV hz)) (fun _ hz ↦ hEq _ (hTV hz)) hInt).2
    refine ⟨O,hO,hWS,hTO,?_ ,hCR,?_⟩
    · intro z hz
      change (w n z : R2 × M) ∈ Kgraph
      rw [hRec n hVA hvK hz]
      exact ⟨hVA hz,hvK hz⟩
    · have hTc : IsCompact T := isCompact_setOf_le_norm_sub_le _ _ _
      change (∫ z in T, boundaryAreaDensity ΩU (w n) univ z) < θ
      rw [setIntegral_congr_fun hTc.measurableSet hAreaEq]
      have hθ' := (lt_div_iff₀ hC).1 hMass
      exact hA'.trans_lt (by simpa only [mul_comm C] using hθ')
  have hOutGeom (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) : ∀ᶠ n in atTop,
      c n + (ρ n*t : ℝ) ∈ interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b)) := by
    have h := hRatio.mul_const (a/2)
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*(a/2)) atTop (𝓝 (0 : ℝ)) := by simpa only [zero_mul] using h
    filter_upwards [h0.eventually (gt_mem_nhds ht.1)] with n hn
    rw [show ε n/ρ n*(a/2) = (ε n*a/2)/ρ n by ring] at hn
    change ε n*a/2 ≤ ‖c n + (ρ n*t : ℝ) - c n‖ ∧ _
    simp only [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hρ n).le ht.1.le)]
    exact ⟨by linarith [((div_lt_iff₀ (hρ n)).1 hn)],
      by nlinarith [mul_le_mul_of_nonneg_left ht.2.le (hρ n).le,mul_pos (hρ n) hb]⟩
  have hInGeom (R : ℝ) (hR : 2*a ≤ R) : ∀ᶠ n in atTop,
      c n + (ε n*R : ℝ) ∈ interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b)) := by
    have hR₀ : 0 ≤ R := by linarith
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*R) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hRatio.mul_const R
    filter_upwards [h0.eventually (gt_mem_nhds (by positivity : 0 < 2*b))] with n hn
    rw [show ε n/ρ n*R = (ε n*R)/ρ n by ring] at hn
    change ε n*a/2 ≤ ‖c n + (ε n*R : ℝ) - c n‖ ∧ _
    simp only [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hε n).le hR₀)]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hR (hε n).le,mul_pos (hε n) ha],
      by linarith [((div_lt_iff₀ (hρ n)).1 hn)]⟩
  have hAnch' : ∀ᶠ n in atTop, dist (eU (w n (c n + (ρ n*b : ℝ)))) (eU base) < η := by
    have h0 : Tendsto (fun n ↦ (ε n/ρ n)*(a/2)) atTop (𝓝 (0 : ℝ)) := by
      simpa only [zero_mul] using hRatio.mul_const (a/2)
    filter_upwards [hPadded,hAnchor,h0.eventually (gt_mem_nhds hb)] with n hn hAnc hn'
    obtain ⟨V,_,hVA,_,hvK,hTV,_,_,_⟩ := hn
    rw [show ε n/ρ n*(a/2) = (ε n*a/2)/ρ n by ring] at hn'
    have hz : c n + (ρ n*b : ℝ) ∈ interiorNeckAnnulus (c n) (ε n*a/2) (2*(ρ n*b)) := by
      change ε n*a/2 ≤ ‖c n + (ρ n*b : ℝ) - c n‖ ∧ _
      simp only [add_sub_cancel_left,norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos (hρ n) hb)]
      exact ⟨by linarith [((div_lt_iff₀ (hρ n)).1 hn')],by linarith [mul_pos (hρ n) hb]⟩
    change dist (e (w n (c n + (ρ n*b : ℝ)) : R2 × M)) (e (s,p)) < η
    rw [hRec n hVA hvK (hTV hz)]
    exact hAnc
  have hSource (r : ℝ) (α : ℕ → ℝ) (hα : Tendsto α atTop (𝓝 0)) :
      Tendsto (fun n ↦ L (c n + (α n*r : ℝ))) atTop (𝓝 s) := by
    have h := hc.add ((Complex.continuous_ofReal.tendsto _).comp (hα.mul_const r))
    have h' := (Complex.equivRealProdCLM.continuous.tendsto _).comp h
    simpa only [zero_mul,Complex.ofReal_zero,add_zero,ContinuousLinearEquiv.apply_symm_apply,
      Function.comp_def] using h'
  have hOutU (t : ℝ) (ht : t ∈ Ioo 0 (2*b/3)) :
      Tendsto (fun n ↦ w n (c n + (ρ n*t : ℝ))) atTop (𝓝 (parentU t)) := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.2
    refine ((hSource t ρ hρ₀).prodMk_nhds (hOut t ht)).congr' ?_
    filter_upwards [hPadded,hOutGeom t ht] with n hn hz
    obtain ⟨V,_,hVA,_,hvK,hTV,_,_,_⟩ := hn
    exact (hRec n hVA hvK (hTV hz)).symm
  have hInU (R : ℝ) (hR : 2*a ≤ R) :
      Tendsto (fun n ↦ w n (c n + (ε n*R : ℝ))) atTop (𝓝 (childU R)) := by
    apply Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.2
    refine ((hSource R ε hε₀).prodMk_nhds (hIn R hR)).congr' ?_
    filter_upwards [hPadded,hInGeom R hR] with n hn hz
    obtain ⟨V,_,hVA,_,hvK,hTV,_,_,_⟩ := hn
    exact (hRec n hVA hvK (hTV hz)).symm
  have hParentU : Tendsto parentU (𝓝[>] (0 : ℝ)) (𝓝 base) :=
    Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.2 (tendsto_const_nhds.prodMk_nhds hParent)
  have hChildU : Tendsto childU atTop (𝓝 qU) :=
    Topology.IsEmbedding.subtypeVal.isInducing.tendsto_nhds_iff.2 (tendsto_const_nhds.prodMk_nhds hChild)
  exact congrArg (fun x : U ↦ (x : R2 × M).2)
    (hMatch hε hρ hRatio ha hb hUData hAnch' hParentU hChildU hOutU hInU)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_attachment
