module

public import JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport.ChartTransport
public import JainFirst.Native.BlockF2FibreTransport
public import JainFirst.Floer.V4.PairExistence.StationaryStripJets
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all JainFirst.Native.StripAnalysis.RelativeNativeStateRegularity

/-!
# Package T: chart transport with a change of manifold and of model space (agent `dtt`)

Plan: `research/agents/cyl_end_data/diagonal/survey/PLAN.md` (§3 step 9). The generic transport `transportChart`
(`ImageEnd/Transport/ChartTransport.lean:72`) moves a realized strip chart along a family `ψ t : M → M` of one manifold:
the planes, the Sobolev and `Lᵖ` spaces and the section map stay literally the same because the model space `E` of
the frames does not change. The selected-edge coordinate change of package T maps `Dart E → S²` (model
`Dart E → ℝ²`) to `Compact edge` (model `(ℝ² × ℝ²) × (RD → ℝ²)`), so the frames must also be composed with a model
isometry `L : E ≃ₗᵢ E'`. This file is the same construction with that one addition:

* planes `L(planes)` (`mappedPlanes`), Sobolev completions identified by `stripFibreTransport`
  (`Native/BlockF2FibreTransport.lean:109`), region and dense core the preimages under the inverse identification;
* maps `Φ ∘ c.map ∘ T⁻¹`, frames `L ∘ c.frame ∘ (e w.2 _)⁻¹`, section map `L ∘ c.sectionMap ∘ T⁻¹` (`L` acting on `Lᵖ`);
* the tubular realization: the literal complex jets `stripComplexJets`, the value map composed with `L`, the tube
  `ψ w.im ∘ tube ∘ (id, id, L⁻¹)` of the same radius (`L` is an isometry).

The hypotheses on `ψ`, `e`, `Φ` are exactly those of `transportChart_sectionRealized`. Regularity is transported at the
image `T b` of the core point (`actualStripStateRegular_of_modelChange`).
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block
open JainFirst.Unconditional.CylindricalEndData.ImageEnd.Transport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false

local notation "Square" => ChordInterval × ChordInterval
local notation "S" => 𝓘(ℝ, ℝ × ℝ)
local notation "μS" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-! ## Raw jets and Sobolev completions under a linear equivalence of the fibre -/

section Jets

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']

theorem closedStrip_mem_nhds_of_mem_openStrip {z : ℝ × ℝ} (hz : z ∈ openStrip) :
    closedStrip ∈ 𝓝 z :=
  Filter.mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ hw ↦ Ioo_subset_Icc_self hw)

/-- A linear equivalence of the fibre acts on raw strip jets slot by slot. -/
theorem stripJet_comp_equiv (L : E ≃L[ℝ] E') (δ : ℝ) (ξ : ℝ × ℝ → E) {z : ℝ × ℝ}
    (hz : z ∈ openStrip) :
    stripJet δ (L ∘ ξ) z = (L (stripJet δ ξ z).1, L (stripJet δ ξ z).2.1, L (stripJet δ ξ z).2.2) := by
  have hΩ := closedStrip_mem_nhds_of_mem_openStrip hz
  simp only [stripJet, fderivWithin_of_mem_nhds hΩ, L.comp_fderiv, Prod.smul_mk, map_smul,
    ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Function.comp_apply]

/-- The planes moved by a linear equivalence of the fibre. -/
def mappedPlanes (L : E ≃L[ℝ] E') (P : Bool → ℝ → Submodule ℝ E) : Bool → ℝ → Submodule ℝ E' :=
  fun side s ↦ (P side s).map (L.toLinearEquiv : E →ₗ[ℝ] E')

theorem mem_mappedPlanes (L : E ≃L[ℝ] E') (P : Bool → ℝ → Submodule ℝ E) (side : Bool) (s : ℝ)
    (v : E') : v ∈ mappedPlanes L P side s ↔ L.symm v ∈ P side s :=
  Submodule.mem_map_equiv _

variable (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The identification of the two weighted Sobolev completions (`stripFibreTransport`). -/
def planesTransport (L : E ≃L[ℝ] E') (P : Bool → ℝ → Submodule ℝ E) :
    StripW1p δ P p ≃L[ℝ] StripW1p δ (mappedPlanes L P) p :=
  stripFibreTransport L δ P (mappedPlanes L P)
    (fun side s v hv ↦ (mem_mappedPlanes L P side s (L v)).2 (by rw [L.symm_apply_apply]; exact hv))
    (fun side s v hv ↦ (mem_mappedPlanes L P side s v).1 hv) p

variable {δ p}

theorem planesTransport_ae (L : E ≃L[ℝ] E') (P : Bool → ℝ → Submodule ℝ E) (v : StripW1p δ P p) :
    ((planesTransport δ p L P v).val : ℝ × ℝ → E' × E' × E') =ᵐ[μS]
      fun z ↦ (L (v.val z).1, L (v.val z).2.1, L (v.val z).2.2) :=
  stripFibreTransport_ae _ _ _ _ _ _ _ v

theorem planesTransport_symm_ae (L : E ≃L[ℝ] E') (P : Bool → ℝ → Submodule ℝ E)
    (v' : StripW1p δ (mappedPlanes L P) p) :
    (((planesTransport δ p L P).symm v').val : ℝ × ℝ → E × E × E) =ᵐ[μS]
      fun z ↦ (L.symm (v'.val z).1, L.symm (v'.val z).2.1, L.symm (v'.val z).2.2) := by
  have h := planesTransport_ae L P ((planesTransport δ p L P).symm v')
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  filter_upwards [h] with z hz
  rw [hz]
  simp only [ContinuousLinearEquiv.symm_apply_apply]

theorem planesTransport_stripJet (L : E ≃L[ℝ] E') (P : Bool → ℝ → Submodule ℝ E) {ξ : ℝ × ℝ → E}
    {v : StripW1p δ P p} (hv : (v.val : ℝ × ℝ → E × E × E) =ᵐ[μS] stripJet δ ξ) :
    ((planesTransport δ p L P v).val : ℝ × ℝ → E' × E' × E') =ᵐ[μS] stripJet δ (L ∘ ξ) := by
  filter_upwards [planesTransport_ae L P v, hv, openStrip_ae] with z h₁ h₂ hz
  rw [h₁, h₂, stripJet_comp_equiv L δ ξ hz]

theorem planesTransport_symm_stripJet (L : E ≃L[ℝ] E') (P : Bool → ℝ → Submodule ℝ E)
    {ξ' : ℝ × ℝ → E'} {v' : StripW1p δ (mappedPlanes L P) p}
    (hv : (v'.val : ℝ × ℝ → E' × E' × E') =ᵐ[μS] stripJet δ ξ') :
    (((planesTransport δ p L P).symm v').val : ℝ × ℝ → E × E × E) =ᵐ[μS] stripJet δ (L.symm ∘ ξ') := by
  filter_upwards [planesTransport_symm_ae L P v', hv, openStrip_ae] with z h₁ h₂ hz
  rw [h₁, h₂, stripJet_comp_equiv L.symm δ ξ' hz]

/-- A linear equivalence of the fibre is onto on `Lᵖ`. -/
theorem compLpL_equiv_surjective {X : Type} [MeasurableSpace X] (μ : Measure X) (L : E ≃L[ℝ] E') :
    Surjective ((L : E →L[ℝ] E').compLpL p μ) := fun y ↦ by
  refine ⟨(L.symm : E' →L[ℝ] E).compLpL p μ y, ?_⟩
  apply Lp.ext
  filter_upwards [(L : E →L[ℝ] E').coeFn_compLpL ((L.symm : E' →L[ℝ] E).compLpL p μ y),
    (L.symm : E' →L[ℝ] E).coeFn_compLpL y] with z h₁ h₂
  rw [h₁, h₂]
  exact L.apply_symm_apply _

end Jets

/-! ## The transported chart -/

section Chart

variable {E H M E' H' M' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [MetricSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {form : SmoothTwoForm I M} {form' : SmoothTwoForm I' M'}

/-- The value of a differential between two manifolds, read in the model space, depends only on the point. -/
theorem mfderiv_apply_congr_point₂ (f : M → M') {z z' : M} (hz : z = z') (a : E) :
    (mfderiv I I' f z a : E') = mfderiv I I' f z' a := by
  subst hz
  rfl

variable {A' : StripData form} {A : StripData form'} {L₀ L₁ : Set M'} {L₀' L₁' : Set M}
  {x y : HamiltonianChord A L₀ L₁} {x' y' : HamiltonianChord A' L₀' L₁'}
  (ψ : ℝ → M → M') (e : ∀ (t : ℝ) (z : M), TangentSpace I z ≃L[ℝ] TangentSpace I' (ψ t z))
  (Φ : C(Square, M) → C(Square, M')) (Lm : E ≃ₗᵢ[ℝ] E')
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {δ : ℝ}

/-- The identification of the Sobolev completions of the source chart and of the transported chart. -/
abbrev modelChangeW (c : StripSectionChart A' x' y' p δ) :
    StripW1p δ c.planes p ≃L[ℝ] StripW1p δ (mappedPlanes Lm.toContinuousLinearEquiv c.planes) p :=
  planesTransport δ p Lm.toContinuousLinearEquiv c.planes

/-- **The transported chart.** Planes `L(planes)`; region and core the preimages under `T⁻¹`; maps
`Φ ∘ c.map ∘ T⁻¹`; frames `L ∘ c.frame ∘ (e w.2 _)⁻¹`; section map `L ∘ c.sectionMap ∘ T⁻¹`. -/
def modelChangeChart (c : StripSectionChart A' x' y' p δ) : StripSectionChart A x y p δ where
  planes := mappedPlanes Lm.toContinuousLinearEquiv c.planes
  region := (modelChangeW Lm c).symm ⁻¹' c.region
  core := (modelChangeW Lm c).symm ⁻¹' c.core
  map b := Φ (c.map ((modelChangeW Lm c).symm b))
  frame b w := (tangentSpaceCast I' (stripMap (Φ (c.map ((modelChangeW Lm c).symm b))) w)
      (ψ w.2 (stripMap (c.map ((modelChangeW Lm c).symm b)) w))).trans
    ((e w.2 (stripMap (c.map ((modelChangeW Lm c).symm b)) w)).symm.trans
      ((c.frame ((modelChangeW Lm c).symm b) w).trans Lm.toContinuousLinearEquiv))
  sectionMap b := (Lm.toContinuousLinearEquiv : E →L[ℝ] E').compLpL p μS
    (c.sectionMap ((modelChangeW Lm c).symm b))

theorem modelChangeChart_frame_apply (c : StripSectionChart A' x' y' p δ) (b) (w : ℝ × ℝ)
    (v : TangentSpace I' (stripMap ((modelChangeChart (x := x) (y := y) ψ e Φ Lm c).map b) w)) :
    (modelChangeChart (x := x) (y := y) ψ e Φ Lm c).frame b w v =
      Lm.toContinuousLinearEquiv (c.frame ((modelChangeW Lm c).symm b) w
        ((e w.2 (stripMap (c.map ((modelChangeW Lm c).symm b)) w)).symm v)) := rfl

theorem modelChangeChart_frame_symm_apply (c : StripSectionChart A' x' y' p δ) (b) (w : ℝ × ℝ)
    (a : E') :
    ((modelChangeChart (x := x) (y := y) ψ e Φ Lm c).frame b w).symm a =
      (show E' from e w.2 (stripMap (c.map ((modelChangeW Lm c).symm b)) w)
        ((c.frame ((modelChangeW Lm c).symm b) w).symm (Lm.toContinuousLinearEquiv.symm a))) := rfl

/-- **The transported chart is realized.** -/
theorem modelChangeChart_sectionRealized (lower upper : BraneData I' M') (lower' upper' : BraneData I M)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I' ∞ (uncurry ψ))
    (hinj : ∀ t, Injective (ψ t))
    (he : ∀ t z (v : TangentSpace I z), e t z v = mfderiv I I' (ψ t) z v)
    (hΦ : ∀ m : C(Square, M), ∀ w ∈ closedStrip, stripMap (Φ m) w = ψ w.2 (stripMap m w))
    (hres : ∀ m : C(Square, M), ContMDiffOn S I ∞ (stripMap m) closedStrip → ∀ w ∈ openStrip,
      (stripResidual A (Φ m) w : E') = e w.2 (stripMap m w) (stripResidual A' m w))
    (hlow : ∀ z (v : TangentSpace I z), lower'.TangentAt z v ↔ lower.TangentAt (ψ 0 z) (e 0 z v))
    (hup : ∀ z (v : TangentSpace I z), upper'.TangentAt z v ↔ upper.TangentAt (ψ 1 z) (e 1 z v))
    {K : ℝ} (hK : 0 < K)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z (v : TangentSpace I z),
      ‖tangentSpaceCastModel I' (ψ t z) (e t z v)‖ ≤ K * ‖tangentSpaceCastModel I z v‖ ∧
        ‖tangentSpaceCastModel I z v‖ ≤ K * ‖tangentSpaceCastModel I' (ψ t z) (e t z v)‖)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (c : StripSectionChart A' x' y' p δ) (hc : c.SectionRealized A' x' y' lower' upper') :
    (modelChangeChart (x := x) (y := y) ψ e Φ Lm c).SectionRealized A x y lower upper := by
  obtain ⟨-, -, hp, hδ, hopen, hcore, hdense, hsmooth, ⟨jets, hjets, value, tube, r, hr, hval, hcoreJet,
    htube, hmap, hinjT⟩, hresC, hlowC, hupC, htrace, hder, C, hC, hCb⟩ := hc
  have hψt (t : ℝ) : ContMDiff I I' ∞ (ψ t) :=
    hψ.comp ((contMDiff_const (c := t)).prodMk contMDiff_id)
  have hsnd : ContMDiff S 𝓘(ℝ) ∞ (fun w : ℝ × ℝ ↦ w.2) := contDiff_snd.contMDiff
  have hsmoothΦ (m : C(Square, M)) (hm : ContMDiffOn S I ∞ (stripMap m) closedStrip) :
      ContMDiffOn S I' ∞ (stripMap (Φ m)) closedStrip :=
    (hψ.comp_contMDiffOn (hsnd.contMDiffOn.prodMk hm)).congr fun w hw ↦ hΦ m w hw
  -- the complex jets of the source chart are the literal complex jets
  have hjetsC (v : StripW1p δ c.planes p) :
      (jets v : ℂ → E × E × E) =ᵐ[complexStripMeasure] (stripComplexJets v : ℂ → E × E × E) :=
    (hjets v).trans (stripComplexJets_ae_eq v).symm
  refine ⟨hL₀, hL₁, hp, hδ, hopen.preimage (modelChangeW Lm c).symm.continuous,
    preimage_mono hcore, ?_, ?_,
    ⟨stripComplexJets, stripComplexJets_ae_eq,
      (ContinuousLinearMap.compLeftContinuous ℝ {z : ℂ | (z.re, z.im) ∈ Floer.closedStrip}
        (Lm.toContinuousLinearEquiv : E →L[ℝ] E')).comp
        (value.comp (modelChangeW Lm c).symm.toContinuousLinearMap),
      fun q ↦ ψ q.2.1.im (tube (q.1, q.2.1, Lm.toContinuousLinearEquiv.symm q.2.2)), r, hr,
      ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, C * K, mul_pos hC hK, ?_⟩
  · -- density of the core
    intro b hb
    change b ∈ closure ((modelChangeW Lm c).symm ⁻¹' c.core)
    rw [← (modelChangeW Lm c).symm.preimage_closure]
    exact hdense hb
  · -- smoothness of the section map
    exact ((Lm.toContinuousLinearEquiv : E →L[ℝ] E').compLpL p μS).contDiff.comp_contDiffOn
      (hsmooth.comp (modelChangeW Lm c).symm.contDiff.contDiffOn (fun _ hb ↦ hb))
  · -- the value map reads the smooth jets
    intro ξ v' hξ hv' w
    have hreal := (stripComplexJets_raw_iff v' ξ).1 hv'
    have hsym := planesTransport_symm_stripJet Lm.toContinuousLinearEquiv c.planes hreal
    have hjet := (hjetsC _).trans
      ((stripComplexJets_raw_iff ((modelChangeW Lm c).symm v') (Lm.toContinuousLinearEquiv.symm ∘ ξ)).2 hsym)
    have hv := hval (Lm.toContinuousLinearEquiv.symm ∘ ξ) ((modelChangeW Lm c).symm v')
      (Lm.toContinuousLinearEquiv.symm.contDiff.comp_contDiffOn hξ) hjet w
    change Lm.toContinuousLinearEquiv (value ((modelChangeW Lm c).symm v') w) = ξ w
    rw [hv]
    exact Lm.toContinuousLinearEquiv.apply_symm_apply _
  · -- core coordinates are literal raw jets
    intro b' hb'
    obtain ⟨ξ, hξ, hjet⟩ := hcoreJet ((modelChangeW Lm c).symm b') hb'
    have hreal : (((modelChangeW Lm c).symm b').val : ℝ × ℝ → E × E × E) =ᵐ[μS]
        stripJet δ (fun w : ℝ × ℝ ↦ ξ (w.1 + w.2 * Complex.I)) :=
      (stripComplexJets_raw_iff _ ξ).1 ((hjetsC _).symm.trans hjet)
    have hfwd := planesTransport_stripJet Lm.toContinuousLinearEquiv c.planes hreal
    rw [ContinuousLinearEquiv.apply_symm_apply] at hfwd
    exact ⟨Lm.toContinuousLinearEquiv ∘ ξ, Lm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hξ,
      (stripComplexJets_raw_iff b' _).2 hfwd⟩
  · -- the transported tube is smooth
    have him : ContMDiff 𝓘(ℝ, (Fin 0 → ℝ) × ℂ × E') 𝓘(ℝ) ∞
        (fun q : (Fin 0 → ℝ) × ℂ × E' ↦ q.2.1.im) :=
      (Complex.imCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).contMDiff
    let g : ((Fin 0 → ℝ) × ℂ × E') →L[ℝ] ((Fin 0 → ℝ) × ℂ × E) :=
      (ContinuousLinearMap.id ℝ (Fin 0 → ℝ)).prodMap
        ((ContinuousLinearMap.id ℝ ℂ).prodMap (Lm.toContinuousLinearEquiv.symm : E' →L[ℝ] E))
    have hg : ContMDiff 𝓘(ℝ, (Fin 0 → ℝ) × ℂ × E') 𝓘(ℝ, (Fin 0 → ℝ) × ℂ × E) ∞ g :=
      g.contDiff.contMDiff
    have hmaps : MapsTo g
        {q : (Fin 0 → ℝ) × ℂ × E' | (∃ b ∈ (modelChangeW Lm c).symm ⁻¹' c.region,
          (fun _ ↦ (0 : Fin 0 → ℝ)) b = q.1) ∧
          q.2.1 ∈ {z : ℂ | (z.re, z.im) ∈ Floer.closedStrip} ∧ ‖q.2.2‖ < r}
        {q : (Fin 0 → ℝ) × ℂ × E | (∃ b ∈ c.region, (fun _ ↦ (0 : Fin 0 → ℝ)) b = q.1) ∧
          q.2.1 ∈ {z : ℂ | (z.re, z.im) ∈ Floer.closedStrip} ∧ ‖q.2.2‖ < r} := by
      rintro q ⟨⟨b, hb, hbq⟩, hq, hn⟩
      refine ⟨⟨(modelChangeW Lm c).symm b, hb, hbq⟩, hq, ?_⟩
      change ‖Lm.symm q.2.2‖ < r
      rwa [LinearIsometryEquiv.norm_map]
    exact hψ.comp_contMDiffOn (him.contMDiffOn.prodMk (htube.comp hg.contMDiffOn hmaps))
  · -- the transported maps are read by the transported tube
    intro b' hb' w
    obtain ⟨hn, hm⟩ := hmap ((modelChangeW Lm c).symm b') hb' w
    refine ⟨?_, ?_⟩
    · change ‖Lm (value ((modelChangeW Lm c).symm b') w)‖ < r
      rwa [LinearIsometryEquiv.norm_map]
    · change stripMap (Φ (c.map ((modelChangeW Lm c).symm b'))) ((w : ℂ).re, (w : ℂ).im) =
        ψ (w : ℂ).im (tube ((0 : Fin 0 → ℝ), (w : ℂ), Lm.toContinuousLinearEquiv.symm
          (Lm.toContinuousLinearEquiv (value ((modelChangeW Lm c).symm b') w))))
      rw [hΦ _ _ w.2, ContinuousLinearEquiv.symm_apply_apply]
      exact congrArg (ψ (w : ℂ).im) hm
  · -- fibrewise injectivity
    intro b' hb' w hw v₁ hv₁ v₂ hv₂ h
    have hn (v : E') (hv : v ∈ Metric.ball (0 : E') r) :
        Lm.toContinuousLinearEquiv.symm v ∈ Metric.ball (0 : E) r := by
      rw [mem_ball_zero_iff] at hv ⊢
      change ‖Lm.symm v‖ < r
      rwa [LinearIsometryEquiv.norm_map]
    have h' := hinj _ h
    exact Lm.toContinuousLinearEquiv.symm.injective
      (hinjT ((modelChangeW Lm c).symm b') hb' w hw (hn v₁ hv₁) (hn v₂ hv₂) h')
  · -- smoothness of core maps and the residual identity
    intro b' hb'
    obtain ⟨hsm, hae⟩ := hresC ((modelChangeW Lm c).symm b') hb'
    refine ⟨hsmoothΦ _ hsm, ?_⟩
    filter_upwards [(Lm.toContinuousLinearEquiv : E →L[ℝ] E').coeFn_compLpL
      (c.sectionMap ((modelChangeW Lm c).symm b')), hae, openStrip_ae] with w h₁ hw hwS
    refine h₁.trans ?_
    rw [hw, map_smul]
    congr 1
    rw [modelChangeChart_frame_apply]
    refine congrArg (fun a ↦ Lm.toContinuousLinearEquiv (c.frame ((modelChangeW Lm c).symm b') w a)) ?_
    let m := c.map ((modelChangeW Lm c).symm b')
    change stripResidual A' m w = (e w.2 (stripMap m w)).symm (stripResidual A (Φ m) w)
    rw [show (stripResidual A (Φ m) w : E') = e w.2 (stripMap m w) (stripResidual A' m w) from
      hres _ hsm w hwS]
    exact ((e w.2 (stripMap m w)).symm_apply_apply _).symm
  · -- the lower boundary tangents
    intro b' hb' s v
    have hw : ((s, 0) : ℝ × ℝ) ∈ closedStrip := by simp
    refine (mem_mappedPlanes _ _ _ _ _).trans ?_
    rw [modelChangeChart_frame_apply, ContinuousLinearEquiv.symm_apply_apply]
    let m := c.map ((modelChangeW Lm c).symm b')
    refine (hlowC ((modelChangeW Lm c).symm b') hb' s _).trans ((hlow _ _).trans (braneData_tangentAt_congr lower
      (hΦ m (s, 0) hw).symm ?_))
    exact (e 0 (stripMap m (s, 0))).apply_symm_apply v
  · -- the upper boundary tangents
    intro b' hb' s v
    have hw : ((s, 1) : ℝ × ℝ) ∈ closedStrip := by simp
    refine (mem_mappedPlanes _ _ _ _ _).trans ?_
    rw [modelChangeChart_frame_apply, ContinuousLinearEquiv.symm_apply_apply]
    let m := c.map ((modelChangeW Lm c).symm b')
    refine (hupC ((modelChangeW Lm c).symm b') hb' s _).trans ((hup _ _).trans (braneData_tangentAt_congr upper
      (hΦ m (s, 1) hw).symm ?_))
    exact (e 1 (stripMap m (s, 1))).apply_symm_apply v
  · -- the boundary traces
    intro side
    obtain ⟨tr, htr⟩ := htrace side
    refine ⟨((Lm.toContinuousLinearEquiv : E →L[ℝ] E').compLpL p (volume : Measure ℝ)).comp
      (tr.comp (modelChangeW Lm c).symm.toContinuousLinearMap), ?_⟩
    intro ξ' v' hξ' hv'
    have h := htr (Lm.toContinuousLinearEquiv.symm ∘ ξ') ((modelChangeW Lm c).symm v')
      (Lm.toContinuousLinearEquiv.symm.contDiff.comp_contDiffOn hξ')
      (planesTransport_symm_stripJet Lm.toContinuousLinearEquiv c.planes hv')
    filter_upwards [(Lm.toContinuousLinearEquiv : E →L[ℝ] E').coeFn_compLpL
      (tr ((modelChangeW Lm c).symm v')), h] with s h₁ h₂
    refine h₁.trans ?_
    rw [h₂]
    exact Lm.toContinuousLinearEquiv.apply_symm_apply _
  · -- the derivative clause, by the chain rule through `ψ w.2`
    intro b' hb' ξ' v' hξ' hv' w hw
    let b := (modelChangeW Lm c).symm b'
    let v := (modelChangeW Lm c).symm v'
    have h := hder b hb' (Lm.toContinuousLinearEquiv.symm ∘ ξ') v
      (Lm.toContinuousLinearEquiv.symm.contDiff.comp_contDiffOn hξ')
      (planesTransport_symm_stripJet Lm.toContinuousLinearEquiv c.planes hv') w hw
    have hfeq : (fun t : ℝ ↦ stripMap ((modelChangeChart (x := x) (y := y) ψ e Φ Lm c).map
        (b' + t • v')) w) =ᶠ[𝓝 (0 : ℝ)] (ψ w.2 ∘ fun t : ℝ ↦ stripMap (c.map (b + t • v)) w) := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      change stripMap (Φ (c.map ((modelChangeW Lm c).symm (b' + t • v')))) w =
        ψ w.2 (stripMap (c.map (b + t • v)) w)
      rw [map_add, map_smul]
      exact hΦ _ w hw
    refine HasMFDerivAt.congr_of_eventuallyEq_abuse ?_ hfeq
    have hcomp := HasMFDerivAt.comp (0 : ℝ)
      (((hψt w.2) (stripMap (c.map (b + (0 : ℝ) • v)) w)).mdifferentiableAt (by simp)).hasMFDerivAt h
    refine hcomp.congr_mfderiv ?_
    have h0 : b + (0 : ℝ) • v = b := by rw [zero_smul, add_zero]
    apply ContinuousLinearMap.ext
    intro τ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      map_smul]
    congr 1
    rw [modelChangeChart_frame_symm_apply]
    refine (mfderiv_apply_congr_point₂ (ψ w.2) (congrArg (fun b'' ↦ stripMap (c.map b'') w) h0) _).trans ?_
    exact (he _ _ _).symm
  · -- the comparison constant `C * K`
    intro b' hb' w hw v
    let b := (modelChangeW Lm c).symm b'
    let z := stripMap (c.map b) w
    let a : TangentSpace I z := (e w.2 z).symm v
    have hz : tangentSpaceCastModel I' (stripMap (Φ (c.map b)) w) v =
        tangentSpaceCastModel I' (ψ w.2 z) (e w.2 z a) := by
      rw [show e w.2 z a = v from (e w.2 z).apply_symm_apply v]
      rfl
    have hf : ‖(modelChangeChart (x := x) (y := y) ψ e Φ Lm c).frame b' w v‖ = ‖c.frame b w a‖ :=
      Lm.norm_map _
    obtain ⟨h₁, h₂⟩ := hCb b hb' w hw a
    obtain ⟨k₁, k₂⟩ := hnorm w.2 hw z a
    change ‖(modelChangeChart (x := x) (y := y) ψ e Φ Lm c).frame b' w v‖ ≤
        C * K * ‖tangentSpaceCastModel I' (stripMap (Φ (c.map b)) w) v‖ ∧
      ‖tangentSpaceCastModel I' (stripMap (Φ (c.map b)) w) v‖ ≤
        C * K * ‖(modelChangeChart (x := x) (y := y) ψ e Φ Lm c).frame b' w v‖
    rw [hf, hz]
    constructor
    · calc ‖c.frame b w a‖ ≤ C * ‖tangentSpaceCastModel I z a‖ := h₁
        _ ≤ C * (K * ‖tangentSpaceCastModel I' (ψ w.2 z) (e w.2 z a)‖) :=
          mul_le_mul_of_nonneg_left k₂ hC.le
        _ = C * K * ‖tangentSpaceCastModel I' (ψ w.2 z) (e w.2 z a)‖ := by ring
    · calc ‖tangentSpaceCastModel I' (ψ w.2 z) (e w.2 z a)‖ ≤ K * ‖tangentSpaceCastModel I z a‖ := k₁
        _ ≤ K * (C * ‖c.frame b w a‖) := mul_le_mul_of_nonneg_left h₂ hK.le
        _ = C * K * ‖c.frame b w a‖ := by ring

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include Lm in
/-- **Regularity is transported with the model change.** If a strip `v` of `A'` is regular in a realized chart and
`Φ v.map = u.map`, then `u` is regular in the transported chart, at the image `T b` of the core point. -/
theorem actualStripStateRegular_of_modelChange [CompleteSpace E] [CompleteSpace E']
    (lower upper : BraneData I' M') (lower' upper' : BraneData I M)
    (hψ : ContMDiff (𝓘(ℝ).prod I) I' ∞ (uncurry ψ))
    (hinj : ∀ t, Injective (ψ t))
    (he : ∀ t z (v : TangentSpace I z), e t z v = mfderiv I I' (ψ t) z v)
    (hΦ : ∀ m : C(Square, M), ∀ w ∈ closedStrip, stripMap (Φ m) w = ψ w.2 (stripMap m w))
    (hres : ∀ m : C(Square, M), ContMDiffOn S I ∞ (stripMap m) closedStrip → ∀ w ∈ openStrip,
      (stripResidual A (Φ m) w : E') = e w.2 (stripMap m w) (stripResidual A' m w))
    (hlow : ∀ z (v : TangentSpace I z), lower'.TangentAt z v ↔ lower.TangentAt (ψ 0 z) (e 0 z v))
    (hup : ∀ z (v : TangentSpace I z), upper'.TangentAt z v ↔ upper.TangentAt (ψ 1 z) (e 1 z v))
    {K : ℝ} (hK : 0 < K)
    (hnorm : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z (v : TangentSpace I z),
      ‖tangentSpaceCastModel I' (ψ t z) (e t z v)‖ ≤ K * ‖tangentSpaceCastModel I z v‖ ∧
        ‖tangentSpaceCastModel I z v‖ ≤ K * ‖tangentSpaceCastModel I' (ψ t z) (e t z v)‖)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁)
    (u : Strip A x y) (v : Strip A' x' y') (huv : Φ v.map = u.map)
    (hreg : ActualStripStateRegular lower' upper' δ v) :
    ActualStripStateRegular lower upper δ u := by
  obtain ⟨c, hc, b, hb, hmap, hzero, hsurj⟩ := hreg
  have hreal := modelChangeChart_sectionRealized (x := x) (y := y) ψ e Φ Lm lower upper lower' upper'
    hψ hinj he hΦ hres hlow hup hK hnorm hL₀ hL₁ c hc
  have hdiff : DifferentiableAt ℝ c.sectionMap b :=
    ((hc.2.2.2.2.2.2.2.1 b (hc.2.2.2.2.2.1 hb)).contDiffAt
      (hc.2.2.2.2.1.mem_nhds (hc.2.2.2.2.2.1 hb))).differentiableAt (by simp)
  let T := modelChangeW Lm c
  have hTb : T.symm (T b) = b := T.symm_apply_apply b
  have hderiv : HasFDerivAt (modelChangeChart (x := x) (y := y) ψ e Φ Lm c).sectionMap
      (((Lm.toContinuousLinearEquiv : E →L[ℝ] E').compLpL 4 μS).comp
        ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap)) (T b) := by
    have hinner : HasFDerivAt (fun b' ↦ c.sectionMap (T.symm b'))
        ((fderiv ℝ c.sectionMap b).comp T.symm.toContinuousLinearMap) (T b) := by
      have hd : HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) (T.symm (T b)) := by
        rw [hTb]
        exact hdiff.hasFDerivAt
      exact hd.comp (T b) T.symm.hasFDerivAt
    exact ((Lm.toContinuousLinearEquiv : E →L[ℝ] E').compLpL 4 μS).hasFDerivAt.comp (T b) hinner
  refine ⟨modelChangeChart (x := x) (y := y) ψ e Φ Lm c, hreal, T b, ?_, ?_, ?_, ?_⟩
  · change T.symm (T b) ∈ c.core
    rw [hTb]
    exact hb
  · change Φ (c.map (T.symm (T b))) = u.map
    rw [hTb, hmap, huv]
  · change (Lm.toContinuousLinearEquiv : E →L[ℝ] E').compLpL 4 μS (c.sectionMap (T.symm (T b))) = 0
    rw [hTb, hzero, map_zero]
  · rw [hderiv.fderiv]
    exact (compLpL_equiv_surjective μS Lm.toContinuousLinearEquiv).comp
      (hsurj.comp T.symm.surjective)

end Chart

end JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport
