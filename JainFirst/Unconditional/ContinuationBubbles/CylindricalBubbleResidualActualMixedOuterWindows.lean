module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleExtractionCore
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckComparableNativeCutoff
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableInterior
public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleComparableBoundaryGeometry
public import JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadPackingTrimmed
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame
import all JainFirst.StripBubble2Separation
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-! Exact shrinking signed windows of the original cylindrical selected sequence. The moving gauge is retained and signed graph cutoff area is compared with, not substituted for, the native continuation density. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness ContinuationRemovable StableExtraction ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "SO" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)
local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,R2)

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}

local notation "IG" => ModelWithCorners.prod IR I

local notation "HP" => boundaryHalfPlane
local notation "aff" => StableExtraction.planeRescale

omit [I.Boundaryless] in
/-- On one selected gauge, singling out good original coefficient and
trace windows gives an open source window for every term, with
eventual exact exhaustion by all fixed comparable compact sets. -/
theorem exists_selected_gauged_signed_comparable_windows
    (hf : form.IsNondegenerate) (D' : ContinuationData form)
    (G : (R2 × M) ≃ₘ^∞⟮IG,IG⟯ (R2 × M))
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {K : Set M} (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u σ s n) closedStrip K)
    (hInput : SelectedBubbleGraphInput hf D' G u σ s (closedBall q 1) K)
    {L₀ : Set M}
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ closedBall q 1, z.2 = q.2 →
      (G.symm (z,selectedBubbleWindowMap u σ s n z)).2 ∈ L₀)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0)) :
    let w := selectedBubbleWindowMap u σ s
    let B := boundarySourceAffine top q
    let den (n : ℕ) (z : ℂ) := selectedShiftedBubbleDensity u σ s n (LInv (B z))
    ∃ V : ℕ → Set R2,
      (∀ n, IsOpen (V n)) ∧ (∀ n, V n ⊆ closedBall q 1) ∧
      (∀ n, ContMDiffOn IR I ∞ (w n) (closedStrip ∩ V n)) ∧
      (∀ n, MapsTo (w n) (closedStrip ∩ V n) K) ∧
      (∀ n z, z ∈ openStrip ∩ V n → LocalContinuationEquation D' (w n) z) ∧
      (∀ n z, B z ∈ openStrip ∩ V n → den n z = localContinuationDensity D' (w n) (B z)) ∧
      (∀ n z, z ∈ V n → z.2 = q.2 → (G.symm (z,w n z)).2 ∈ L₀) ∧
      (∀ T : Set ℂ, IsCompact T → ∀ᶠ n in atTop,
        MapsTo (aff (c n) (d n)) T (ball (0 : ℂ) 1 ∩ B ⁻¹' V n)) ∧
      (∀ n, Integrable (den n)) ∧
      (∀ n, den n =ᵐ[volume.restrict (HP ∩ (ball (0:ℂ) 1 ∩ B ⁻¹' V n))]
        localContinuationDensity D' (w n) ∘ B) := by
  let w := selectedBubbleWindowMap u σ s
  let B := boundarySourceAffine top q
  let den (n : ℕ) (z : ℂ) := selectedShiftedBubbleDensity u σ s n (LInv (B z))
  let Good (n : ℕ) : Prop :=
    (∀ z ∈ SO ∩ L ⁻¹' closedBall q 1,
      LocalContinuationEquation D' (w n) (L z) ∧
        selectedShiftedBubbleDensity u σ s n z = localContinuationDensity D' (w n) (L z)) ∧
    (∀ z ∈ closedBall q 1, z.2 = q.2 → (G.symm (z,w n z)).2 ∈ L₀)
  classical
  let V (n : ℕ) := if Good n then ball q 1 else ∅
  have hGood : ∀ᶠ n in atTop, Good n := hInput.native.and hTrace
  have hV (n : ℕ) : IsOpen (V n) := by
    by_cases h : Good n <;> simp [V,h,isOpen_ball]
  have hSub (n : ℕ) : V n ⊆ ball q 1 := by
    by_cases h : Good n <;> simp [V,h]
  have hVQ (n : ℕ) : V n ⊆ closedBall q 1 := (hSub n).trans ball_subset_closedBall
  have hAt (n : ℕ) {z : R2} (hz : z ∈ V n) : Good n := by
    by_contra h
    simp [V,h] at hz
  have hData (n : ℕ) (z : R2) (hz : z ∈ openStrip ∩ V n) :
      LocalContinuationEquation D' (w n) z ∧
        selectedShiftedBubbleDensity u σ s n (LInv z) = localContinuationDensity D' (w n) z := by
    have hz' : LInv z ∈ SO ∩ L ⁻¹' closedBall q 1 := by
      change (L (LInv z)).2 ∈ Ioo (0:ℝ) 1 ∧ L (LInv z) ∈ closedBall q 1
      rw [Complex.equivRealProdCLM.apply_symm_apply]
      exact ⟨hz.1,hVQ n hz.2⟩
    simpa only [Complex.equivRealProdCLM.apply_symm_apply] using (hAt n hz.2).1 _ hz'
  have hEx (T : Set ℂ) (hT : IsCompact T) :
      ∀ᶠ n in atTop, MapsTo (aff (c n) (d n)) T (ball (0:ℂ) 1 ∩ B ⁻¹' V n) := by
    let A := ball (0:ℂ) 1 ∩ B ⁻¹' ball q 1
    have hA : A ∈ 𝓝 (0:ℂ) := by
      apply inter_mem (ball_mem_nhds _ one_pos)
      apply ((isOpen_ball).preimage (boundarySourceAffine_smooth top q).continuous).mem_nhds
      change B 0 ∈ ball q 1
      rw [show B 0 = q from boundarySourceAffine_zero top q]
      exact mem_ball_self one_pos
    filter_upwards [hGood,compact_comparable_affine_eventually_maps hA hc hd hd₀ hT] with n hn hm
    simpa only [V,ite_eq_left hn] using hm
  let f := Complex.measurableEquivRealProd.symm ∘ B
  have hMP : MeasurePreserving f := Complex.volume_preserving_equiv_real_prod.symm.comp
    (measurePreserving_boundarySourceAffine top q)
  have hME : MeasurableEmbedding f := Complex.measurableEquivRealProd.symm.measurableEmbedding.comp
    (measurableEmbedding_boundarySourceAffine top q)
  have hInt (n : ℕ) : Integrable (den n) :=
    (hMP.integrable_comp_emb hME).2 (selected_shifted_bubble_density_control u σ s n).1
  refine ⟨V,hV,hVQ,fun n ↦ ((u (σ n)).compactStripShift_smooth (s n)).mono inter_subset_left,
    fun n ↦ (hConf n).mono_left inter_subset_left,fun n z hz ↦ (hData n z hz).1,
    fun n z hz ↦ (hData n (B z) hz).2,fun n z hz hZ ↦ (hAt n hz).2 _ (hVQ n hz) hZ,
    hEx,hInt,?_⟩
  intro n
  let O := ball (0:ℂ) 1 ∩ B ⁻¹' V n
  have hO : IsOpen O := isOpen_ball.inter ((hV n).preimage (boundarySourceAffine_smooth top q).continuous)
  have hM : MeasurableSet (HP ∩ O) :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter hO.measurableSet
  filter_upwards [ae_restrict_mem hM,ae_restrict_of_ae Complex.ae_im_ne_zero] with z hz hZ
  exact (hData n (B z) ⟨boundarySourceAffine_mem_openStrip top hq le_rfl hz.2.1
    (lt_of_le_of_ne hz.1 hZ.symm),hz.2.2⟩).2

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Read the equation back from the tame open subtype. This is the
same gauged graph all the way to the closed edge. It does not assert
any equality between its graph area and original physical energy. -/
theorem selected_open_boundary_graph_project_equation
    (J : SmoothAlmostComplexStructure IG (R2 × M)) (U : TopologicalSpace.Opens (R2 × M))
    (w : ℂ → U) (hw : ContMDiffOn IC IG ∞ w HP)
    (hEq : ∀ z ∈ HP, mfderivWithin IC IG w HP z Complex.I =
      restrictGraphStructure J U (w z) (mfderivWithin IC IG w HP z (1 : ℂ))) :
    let Γ : ℂ → R2 × M := Subtype.val ∘ w
    ContMDiffOn IC IG ∞ Γ HP ∧
      ∀ z ∈ HP, mfderivWithin IC IG Γ HP z Complex.I =
        J (Γ z) (mfderivWithin IC IG Γ HP z (1 : ℂ)) := by
  let Γ : ℂ → R2 × M := Subtype.val ∘ w
  have hΓ : ContMDiffOn IC IG ∞ Γ HP := contMDiff_subtype_val.comp_contMDiffOn hw
  have hDif := (uniqueDiffOn_setOfPred_le_im (0 : ℝ)).uniqueMDiffOn
  have hD (z : ℂ) (hz : z ∈ HP) (a : ℂ) :
      mfderivWithin IC IG Γ HP z a =
        Manifold.tangentSpaceOpenEquiv (I := IG) (w z) (mfderivWithin IC IG w HP z a) := by
    have h := DFunLike.congr_fun (mfderiv_comp_mfderivWithin z
      ((contMDiff_subtype_val (U := U) : ContMDiff IG IG ∞ (Subtype.val : U → R2 × M)).mdifferentiableAt (by simp))
      (hw.mdifferentiableOn (by simp) z hz) (hDif z hz)) a
    change mfderivWithin IC IG Γ HP z a = mfderiv IG IG (Subtype.val : U → R2 × M) (w z)
      (mfderivWithin IC IG w HP z a) at h
    rw [Manifold.mfderiv_subtype_val] at h
    exact h
  refine ⟨hΓ,fun z hz ↦ ?_⟩
  rw [hD z hz Complex.I,hD z hz 1]
  have hh := hEq z hz
  let A := Manifold.tangentSpaceOpenEquiv (I := IG) (w z)
  have hJ : restrictGraphStructure J U (w z) (mfderivWithin IC IG w HP z (1 : ℂ)) =
      A.symm (J (w z : R2 × M) (A (mfderivWithin IC IG w HP z (1 : ℂ)))) := by
    rw [restrictGraphStructure,ContMDiffAlmostComplexStructure.toSmooth_apply,
      ContMDiffAlmostComplexStructure.restrictOpen_apply,SmoothAlmostComplexStructure.toContMDiff_apply]
  change A (mfderivWithin IC IG w HP z (Complex.I : ℂ)) =
    J (w z : R2 × M) (A (mfderivWithin IC IG w HP z (1 : ℂ)))
  rw [hh,hJ,ContinuousLinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Convert genuine compact native integrals on the comparable
signed coordinate to exact original physical footprint tests. -/
theorem selected_signed_comparable_native_trimmed_tests
    (u : ℕ → ContinuationStrip D lower upper input output) (σ : ℕ → ℕ) (s : ℕ → ℝ)
    (top : Bool) {q : R2} (hq : q.2 = if top then 1 else 0)
    {c : ℕ → ℂ} {d : ℕ → ℝ} (hcR : ∀ n, (c n).im = 0)
    (hc : Tendsto c atTop (𝓝 0)) (hd : ∀ n, 0 < d n) (hd₀ : Tendsto d atTop (𝓝 0))
    (F : Finset ℂ) {v : ℂ → M}
    (hConv : ∀ Q : Set ℂ, IsCompact Q → Q ⊆ HP \ (F : Set ℂ) →
      Tendsto (fun n ↦ ∫ z in Q, (d n)^2 * selectedShiftedBubbleDensity u σ s n
        (LInv (boundarySourceAffine top q (aff (c n) (d n) z)))) atTop
        (𝓝 (∫ z in Q,boundaryAreaDensity form v HP z))) :
    NativeTrimmedFootprintReadback u σ (fun n ↦ (s n:ℂ)+LInv (boundarySourceAffine top q (c n)))
      (fun n ↦ if top then -d n else d n) v HP F := by
  intro Q hQ hQS
  have hInside := compact_comparable_affine_eventually_maps (ball_mem_nhds 0 one_pos) hc hd hd₀ hQ
  have hS n (z : ℂ) (hz : z ∈ Q) : aff (c n) (d n) z ∈ HP := by
    change 0 ≤ (aff (c n) (d n) z).im
    simpa only [StableExtraction.planeRescale,Complex.add_im,hcR,zero_add,Complex.smul_im,smul_eq_mul]
      using mul_nonneg (hd n).le (hQS hz).1
  have hMaps : ∀ᶠ n in atTop,
      MapsTo (boundarySourceAffine top q) (aff (c n) (d n) '' Q) closedStrip := by
    filter_upwards [hInside] with n hn
    rintro _ ⟨z,hz,rfl⟩
    exact boundarySourceAffine_mem_strip top hq le_rfl ⟨hS n z hz,hn hz⟩
  refine ⟨hMaps.mono (fun n hn ↦ ?_),?_⟩
  · rw [← compact_boundary_comparable_signed_footprint top q (c n) (d n) (s n) Q]
    exact originalNeckProbeFootprint_subset (s n) hn
  · refine (hConv Q hQ hQS).congr' ?_
    filter_upwards [hMaps] with n hn
    have hEq := integral_original_neck_probe u σ s n (measurePreserving_boundarySourceAffine top q)
      (measurableEmbedding_boundarySourceAffine top q) hn
    rw [compact_boundary_comparable_signed_footprint] at hEq
    have hCh := StripCompactness.integral_affineFootprint hQ.measurableSet (c n) (hd n).ne'
      (fun z ↦ selectedShiftedBubbleDensity u σ s n (LInv (boundarySourceAffine top q z)))
    exact hCh.symm.trans (by simpa only [StripCompactness.affineFootprint,StableExtraction.planeRescale] using hEq)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_selected_gauged_signed_comparable_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_selected_gauged_signed_comparable_windows

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_open_boundary_graph_project_equation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_open_boundary_graph_project_equation

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_signed_comparable_native_trimmed_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_signed_comparable_native_trimmed_tests
