module

public import JainFirst.HomogeneousStripClosedLimit
public import JainFirst.FinitePuncturePatching
public import JainFirst.NativeStripClosedEdgeFilling
public import JainFirst.NativeStripInteriorFilling
import all JainFirst.HomogeneousStripClosedLimit
import all JainFirst.StableExtraction3Source
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # A finite-area labelled strip level across all concentration points -/

public noncomputable section

open Bundle Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

private theorem nativeStrip_closed_ae_open_offFinset (Z : Finset ℂ) :
    complexStrip =ᵐ[(volume : Measure ℂ)] U \ (Z : Set ℂ) := by
  have h₀ : ∀ᵐ z : ℂ ∂volume, z.im ≠ 0 :=
    measure_eq_zero_iff_ae_notMem.1 (Complex.volume_setOf_im_eq 0)
  have h₁ : ∀ᵐ z : ℂ ∂volume, z.im ≠ 1 :=
    measure_eq_zero_iff_ae_notMem.1 (Complex.volume_setOf_im_eq 1)
  have hZ : ∀ᵐ z : ℂ ∂volume, z ∉ (Z : Set ℂ) :=
    measure_eq_zero_iff_ae_notMem.1 (Z.measure_zero volume)
  filter_upwards [h₀, h₁, hZ] with z hz₀ hz₁ hz
  change z.im ∈ Icc (0 : ℝ) 1 ↔ z.im ∈ Ioo (0 : ℝ) 1 ∧ z ∉ Z
  exact ⟨fun h ↦ ⟨⟨lt_of_le_of_ne h.1 (Ne.symm hz₀), lt_of_le_of_ne h.2 hz₁⟩, hz⟩,
    fun h ↦ Ioo_subset_Icc_self h.1⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M} {D : StripData form}

private theorem nativeStrip_equationOn_filled_interior
    (Z : Finset ℂ) {w : ℂ → M} (hw : ContMDiffOn Iℂ I ∞ w U)
    (h : ∀ z ∈ U \ (Z : Set ℂ), mfderiv Iℂ I w z Complex.I =
      D.complexStructure.freezeSmooth z.im (w z) (mfderiv Iℂ I w z (1 : ℂ))) :
    ∀ z ∈ U, mfderiv Iℂ I w z Complex.I =
      D.complexStructure.freezeSmooth z.im (w z) (mfderiv Iℂ I w z (1 : ℂ)) := by
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  let d := mfderiv Iℂ I w
  let f (z : ℂ) := (⟨w z, d z Complex.I⟩ : TangentBundle I M)
  let g (z : ℂ) := (⟨w z, D.complexStructure.tangentEndomorphism (z.im, w z)
    (d z (1 : ℂ))⟩ : TangentBundle I M)
  have hTan (a : ℂ) : ContMDiffOn Iℂ I.tangent 0
      (fun z ↦ (⟨w z, d z a⟩ : TangentBundle I M)) U := by
    let lift (z : ℂ) := (tangentBundleModelSpaceHomeomorph Iℂ).symm (z, a)
    have hl : Continuous lift := (tangentBundleModelSpaceHomeomorph Iℂ).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    apply contMDiffOn_zero_iff.2
    refine (((hw.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
      le_rfl hU.uniqueMDiffOn).comp hl.continuousOn (fun _ hz ↦ hz)).congr ?_
    intro z hz
    change ⟨w z, d z a⟩ = (⟨w z, mfderivWithin Iℂ I w U z a⟩ : TangentBundle I M)
    rw [mfderivWithin_of_mem_nhds (hU.mem_nhds hz)]
  have hp : ContMDiffOn Iℂ (𝓘(ℝ).prod I) 0 (fun z ↦ (z.im, w z)) U :=
    Complex.imCLM.contDiff.contMDiff.contMDiffOn.prodMk (hw.of_le (by simp))
  have hf : ContinuousOn f U := (hTan Complex.I).continuousOn
  have hg : ContinuousOn g U :=
    (((D.complexStructure.contMDiff_tangentEndomorphism.of_le (by simp :
      (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn hp).clm_bundle_apply (hTan 1)).continuousOn
  have heq : EqOn f g (U \ (Z : Set ℂ)) := by
    intro z hz
    have hz' := h z hz
    change d z Complex.I = (D.complexStructure.freezeSmooth z.im).toEndomorphism
      (w z) (d z (1 : ℂ)) at hz'
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at hz'
    exact congrArg (fun a : TangentSpace I (w z) ↦ (⟨w z, a⟩ : TangentBundle I M)) hz'
  have hZ : Dense (Z : Set ℂ)ᶜ := (volume : Measure ℂ).dense_of_ae
    (measure_eq_zero_iff_ae_notMem.1 (Z.measure_zero volume))
  have hclose : U ⊆ closure (U \ (Z : Set ℂ)) := by
    intro z hz
    have h' : z ∈ closure (Z : Set ℂ)ᶜ ∩ U := ⟨hZ z, hz⟩
    rw [show U \ (Z : Set ℂ) = U ∩ (Z : Set ℂ)ᶜ from rfl, inter_comm]
    exact hU.closure_inter h'
  have hfull := heq.of_subset_closure hf hg sdiff_subset hclose
  intro z hz
  have hh := congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (hfull hz)
  change d z Complex.I = (D.complexStructure.freezeSmooth z.im).toEndomorphism
    (w z) (d z (1 : ℂ))
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact hh

variable [FiniteDimensional ℝ E] [I.Boundaryless] [CompactSpace M]
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {L₀ L₁ : Set M}

/-- The principal smooth limit fills all finite concentration points at
once. Its original labels, equation, and total smooth area are preserved. -/
theorem exists_homogeneousStrip_filled_limit
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (Z : Finset ℂ) (hZS : (Z : Set ℂ) ⊆ complexStrip) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip \ (Z : Set ℂ)))
    (hCR : ∀ z ∈ complexStrip \ (Z : Set ℂ),
      mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z Complex.I =
        D.complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z (1 : ℂ)))
    (htrace₀ : ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 0 → v z ∈ L₀)
    (htrace₁ : ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 1 → v z ∈ L₁)
    (harea : IntegrableOn (boundaryAreaDensity form v univ) (U \ (Z : Set ℂ))) :
    ∃ w : ℂ → M, EqOn w v (Z : Set ℂ)ᶜ ∧ ContMDiffOn Iℂ I ∞ w complexStrip ∧
      (∀ z ∈ complexStrip,
        mfderivWithin Iℂ I w complexStrip z Complex.I = D.complexStructure.freezeSmooth z.im
          (w z) (mfderivWithin Iℂ I w complexStrip z (1 : ℂ))) ∧
      (∀ z : ℂ, z.im = 0 → w z ∈ L₀) ∧ (∀ z : ℂ, z.im = 1 → w z ∈ L₁) ∧
      IntegrableOn (boundaryAreaDensity form w complexStrip) complexStrip ∧
      (∫ z in complexStrip, boundaryAreaDensity form w complexStrip z) =
        ∫ z in U \ (Z : Set ℂ), boundaryAreaDensity form v univ z := by
  let S := complexStrip \ (Z : Set ℂ)
  let Ω := U \ (Z : Set ℂ)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hΩ : IsOpen Ω := hU.sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hd (z : ℂ) (hz : z ∈ Ω) : mfderivWithin Iℂ I v S z = mfderiv Iℂ I v z :=
    mfderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hz) hΩS)
  have hvCR (z : ℂ) (hz : z ∈ Ω) : mfderiv Iℂ I v z Complex.I =
      D.complexStructure.freezeSmooth z.im (v z) (mfderiv Iℂ I v z (1 : ℂ)) := by
    have h := hCR z (hΩS hz)
    rwa [hd z hz] at h
  have hareaS : IntegrableOn (boundaryAreaDensity form v S) S := by
    have hC : EqOn (boundaryAreaDensity form v univ) (boundaryAreaDensity form v S) Ω := by
      intro z hz
      simp only [boundaryAreaDensity, mfderivWithin_univ, hd z hz]
    apply (harea.congr_fun hC hΩ.measurableSet).congr_set_ae
    have hAE := nativeStrip_closed_ae_open_offFinset Z
    filter_upwards [hAE] with z hz
    exact ⟨fun h : z ∈ S ↦ hz.mp h.1, fun h ↦ hΩS h⟩
  let L (z : ℂ) : Set M := if z.im = 0 then L₀ else if z.im = 1 then L₁ else univ
  have hlocal (p : ℂ) (hp : p ∈ Z) : ∃ q ∈ L p, ∃ r > 0,
      ContMDiffOn Iℂ I ∞ (Function.update v p q) (complexStrip ∩ ball p r) := by
    have hp' : p.im ∈ Icc (0 : ℝ) 1 := hZS hp
    by_cases hp₀ : p.im = 0
    · obtain ⟨q, hq, r, hr, hsm⟩ := exists_nativeStrip_closedEdge_filling hω hj₀
        Z false hp₀ hv hCR (fun z hz he ↦ hL₀ ▸ htrace₀ z hz he) hareaS
      exact ⟨q, by simpa [L, hp₀, hL₀] using hq, r, hr, hsm⟩
    by_cases hp₁ : p.im = 1
    · obtain ⟨q, hq, r, hr, hsm⟩ := exists_nativeStrip_closedEdge_filling hω hj₁
        Z true hp₁ hv hCR (fun z hz he ↦ hL₁ ▸ htrace₁ z hz he) hareaS
      exact ⟨q, by simpa [L, hp₀, hp₁, hL₁] using hq, r, hr, hsm⟩
    have hpU : p ∈ U := ⟨lt_of_le_of_ne hp'.1 (Ne.symm hp₀), lt_of_le_of_ne hp'.2 hp₁⟩
    let T := U ∩ (Z.erase p : Set ℂ)ᶜ
    have hT : IsOpen T := hU.inter (Z.erase p).finite_toSet.isClosed.isOpen_compl
    have hpT : p ∈ T := ⟨hpU, by simp⟩
    obtain ⟨R, hR, hRT⟩ := Metric.isOpen_iff.1 hT p hpT
    have hRS : ball p R \ {p} ⊆ Ω := by
      intro z hz
      refine ⟨(hRT hz.1).1, ?_⟩
      exact fun h ↦ (hRT hz.1).2 (Finset.mem_erase.2 ⟨hz.2, h⟩)
    obtain ⟨r, hr, q, _, hsm, _⟩ := exists_nativeStripTime_interior_filling D hω hR
      ((hv.mono (hRS.trans hΩS)).of_le (by simp))
      (fun z hz ↦ hvCR z (hRS hz)) (harea.mono_set hRS)
    exact ⟨q, by simp [L, hp₀, hp₁], r, hr.1, hsm.mono inter_subset_right⟩
  obtain ⟨w, hwv, hw, hwL⟩ := exists_smoothFill_finset Z L hv hlocal
  have hdweq (z : ℂ) (hz : z ∈ Ω) : mfderiv Iℂ I w z = mfderiv Iℂ I v z :=
    (eventuallyEq_of_mem (hΩ.mem_nhds hz) (fun _ h ↦ hwv h.2)).mfderiv_eq
  have hwCRo (z : ℂ) (hz : z ∈ Ω) : mfderiv Iℂ I w z Complex.I =
      D.complexStructure.freezeSmooth z.im (w z) (mfderiv Iℂ I w z (1 : ℂ)) := by
    rw [hdweq z hz, hwv hz.2]
    exact hvCR z hz
  have hwCR := homogeneousStrip_equationWithin_of_interior ∅
    (by simpa using hw) (fun z hz ↦ nativeStrip_equationOn_filled_interior Z
      (hw.mono hUS) hwCRo z hz.1)
  have baseEq (z : ℂ) (hz : z ∈ Ω) : boundaryAreaDensity form w complexStrip z =
      boundaryAreaDensity form v univ z := by
    rw [boundaryAreaDensity, boundaryAreaDensity, mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hz.1) hUS),
      hdweq z hz, hwv hz.2]
  have hAE := nativeStrip_closed_ae_open_offFinset Z
  refine ⟨w, hwv, hw, ?_, ?_, ?_,
    (harea.congr_fun (fun z hz ↦ (baseEq z hz).symm) hΩ.measurableSet).congr_set_ae hAE,
    (setIntegral_congr_set hAE).trans (setIntegral_congr_fun hΩ.measurableSet baseEq)⟩
  · simpa using hwCR
  · intro z hz
    by_cases hzZ : z ∈ Z
    · simpa [L, hz] using hwL z hzZ
    rw [hwv hzZ]
    exact htrace₀ z ⟨by change z.im ∈ Icc (0 : ℝ) 1; rw [hz]; exact ⟨le_rfl, zero_le_one⟩, hzZ⟩ hz
  · intro z hz
    by_cases hzZ : z ∈ Z
    · simpa [L, hz] using hwL z hzZ
    rw [hwv hzZ]
    exact htrace₁ z ⟨by change z.im ∈ Icc (0 : ℝ) 1; rw [hz]; exact ⟨zero_le_one, le_rfl⟩, hzZ⟩ hz

end JainFirst.Floer
