module

public import JainFirst.Unconditional.ContinuationJets.C0Gradient
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLabels
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.RestrictGraphTame
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import all JainFirst.StripCompactnessRescaling
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# C0 derivative exclusion in a tame open graph neighborhood

The continuation graph is tamed only in the open neighborhood of its actual
compact local image. We lift the original maps there on that same source
window. The derivative normalization remains the literal ambient one because
the subtype readout is equal on a relative neighborhood of every point used
by Hofer rescaling. No globally tame graph form is postulated.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer StripCompactness ContinuationCentralSmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "IC" => 𝓘(ℝ, ℂ)

variable {E H M W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

private def graphComplexLift (U : Opens M) (base : U) (w : ℂ → M) (z : ℂ) : U := by
  classical
  exact if h : w z ∈ U then ⟨w z, h⟩ else base

private theorem graphComplexLift_read (U : Opens M) (base : U) (w : ℂ → M)
    {z : ℂ} (h : w z ∈ U) : (graphComplexLift U base w z : M) = w z := by
  simp [graphComplexLift, h]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
private theorem graphComplexLift_smooth (U : Opens M) (base : U)
    {w : ℂ → M} {S : Set ℂ} (hw : ContMDiffOn IC I ∞ w S) (hU : MapsTo w S U) :
    ContMDiffOn IC I ∞ (graphComplexLift U base w) S := by
  apply (ContMDiffOn.subtypeVal_comp_iff U _ S).mp
  exact hw.congr fun _ h ↦ graphComplexLift_read U base w (hU h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem graphComplexLift_equation (U : Opens M) (base : U)
    {w : ℂ → M} {z : ℂ} (hU : ∀ᶠ q in 𝓝 z, w q ∈ U)
    {J : SmoothAlmostComplexStructure I M}
    (he : mfderiv IC I w z Complex.I = J (w z) (mfderiv IC I w z (1 : ℂ))) :
    mfderiv IC I (graphComplexLift U base w) z Complex.I =
      restrictGraphStructure J U (graphComplexLift U base w z)
        (mfderiv IC I (graphComplexLift U base w) z (1 : ℂ)) := by
  let v := graphComplexLift U base w
  let L := Manifold.tangentSpaceOpenEquiv (I := I) (v z)
  have hrec : (Subtype.val : U → M) ∘ v =ᶠ[𝓝 z] w :=
    hU.mono fun _ h ↦ graphComplexLift_read U base w h
  have hbase : (v z : M) = w z := hrec.eq_of_nhds
  have hd (a : ℂ) : L (mfderiv IC I v z a) = mfderiv IC I w z a := by
    have h := DFunLike.congr_fun (hrec.mfderiv_eq (I := IC) (I' := I)) a
    erw [Manifold.mfderiv_subtype_val_comp_apply] at h
    change mfderiv IC I v z a = mfderiv IC I w z a at h
    change Manifold.tangentSpaceOpenEquiv (I := I) (v z) (mfderiv IC I v z a) = _
    erw [Manifold.tangentSpaceOpenEquiv_apply]
    exact h
  apply L.injective
  change L (mfderiv IC I v z Complex.I) =
    L (restrictGraphStructure J U (v z) (mfderiv IC I v z (1 : ℂ)))
  have hre : restrictGraphStructure J U (v z) (mfderiv IC I v z (1 : ℂ)) =
      L.symm (J (v z : M) (L (mfderiv IC I v z (1 : ℂ)))) := by
    rw [restrictGraphStructure, ContMDiffAlmostComplexStructure.toSmooth_apply,
      ContMDiffAlmostComplexStructure.restrictOpen_apply,
      SmoothAlmostComplexStructure.toContMDiff_apply]
  erw [hre, ContinuousLinearEquiv.apply_symm_apply, hd, hd, hbase]
  exact he

/-- The locally tame open graph, with its actual original embedding and
labels, excludes every normalized derivative blow-up of a value-convergent
sequence. The local lift is used only inside the original unit window. -/
theorem not_normalized_open_graph_of_locallyUniformly
    {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
    (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
    (hTame : SmoothTwoForm.Tames
      (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
      (restrictGraphStructure J U))
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hΩ.IsLagrangianEmbedding I₀ j₀) (hj₁ : hΩ.IsLagrangianEmbedding I₁ j₁)
    (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {w : ℕ → ℂ → M} {v₀ : ℂ → M} {z₀ : ℂ}
    (hw : ∀ n, ContMDiffOn IC I ∞ (w n) (complexStrip ∩ ball z₀ 1))
    (hCR : ∀ n z, z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1 →
      mfderiv IC I (w n) z Complex.I = J (w n z) (mfderiv IC I (w n) z (1 : ℂ)))
    (hTrace₀ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 0 → w n z ∈ range j₀)
    (hTrace₁ : ∀ n z, z ∈ complexStrip ∩ ball z₀ 1 → z.im = 1 → w n z ∈ range j₁)
    {K : Set M} (hK : IsCompact K) (hKU : K ⊆ U)
    (hConf : ∀ n, MapsTo (w n) (complexStrip ∩ ball z₀ 1) K)
    (hvU : MapsTo v₀ (complexStrip ∩ ball z₀ 1) U)
    (hv₀ : ContinuousOn v₀ (complexStrip ∩ ball z₀ 1))
    (hval : TendstoLocallyUniformlyOn w v₀ atTop (complexStrip ∩ ball z₀ 1))
    {c : ℕ → ℂ} {ε R : ℕ → ℝ}
    (hcS : ∀ n, c n ∈ complexStrip) (hc : Tendsto c atTop (𝓝 z₀))
    (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hR : Tendsto R atTop atTop)
    (hShrink : Tendsto (fun n ↦ ε n * R n) atTop (𝓝 0))
    (hScale : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (e ∘ w n) complexStrip y‖ ≤ 2) : False := by
  let S := complexStrip ∩ ball z₀ 1
  let wU (n : ℕ) := graphComplexLift U base (w n)
  let vU := graphComplexLift U base v₀
  let eU : U → W := e ∘ Subtype.val
  have heU : Isometry eU := fun a b ↦ he a.val b.val
  have heU' : IsImmersion I 𝓘(ℝ, W) ∞ eU :=
    isImmersion_comp_isLocalDiffeomorph (isLocalDiffeomorph_subtype_val (U := U)) he'
  have hwU (n : ℕ) : ContMDiffOn IC I ∞ (wU n) S :=
    graphComplexLift_smooth U base (hw n) (fun _ hz ↦ hKU (hConf n hz))
  have hread (n : ℕ) (z : ℂ) (hz : z ∈ S) : (wU n z : M) = w n z :=
    graphComplexLift_read U base (w n) (hKU (hConf n hz))
  have hvread (z : ℂ) (hz : z ∈ S) : (vU z : M) = v₀ z :=
    graphComplexLift_read U base v₀ (hvU hz)
  have hvCont : ContinuousOn vU S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    exact continuousOn_iff_continuous_domRestrict.mp
      (hv₀.congr fun z hz ↦ hvread z hz)
  have hValues : TendstoLocallyUniformlyOn wU vU atTop S := by
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hval ⊢
    intro η hη z hz
    obtain ⟨Q, hQ, hq⟩ := hval η hη z hz
    refine ⟨Q ∩ S, inter_mem hQ self_mem_nhdsWithin, ?_⟩
    filter_upwards [hq] with n hn x hx
    change dist (vU x : M) (wU n x : M) < η
    rw [hvread x hx.2, hread n x hx.2]
    exact hn x hx.1
  have hEqU (n : ℕ) (z : ℂ)
      (hz : z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1) :
      mfderiv IC I (wU n) z Complex.I =
        restrictGraphStructure J U (wU n z) (mfderiv IC I (wU n) z (1 : ℂ)) := by
    have ho : IsOpen ({z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} ∩ ball z₀ 1) :=
      (isOpen_Ioo.preimage continuous_im).inter isOpen_ball
    apply graphComplexLift_equation U base _ (hCR n z hz)
    exact mem_of_superset (ho.mem_nhds hz)
      (fun q hq ↦ hKU (hConf n ⟨Ioo_subset_Icc_self hq.1, hq.2⟩))
  let jU₀ := openGraphLabel U hj₀.isImmersion.contMDiff.continuous
  let jU₁ := openGraphLabel U hj₁.isImmersion.contMDiff.continuous
  have hL₀ := openGraphLabel_isLagrangian U hΩ hj₀
  have hL₁ := openGraphLabel_isLagrangian U hΩ hj₁
  have hcU₀ := openGraphLabel_closed U hj₀.isImmersion.contMDiff.continuous hc₀
  have hcU₁ := openGraphLabel_closed U hj₁.isImmersion.contMDiff.continuous hc₁
  have hTr₀ (n : ℕ) (z : ℂ) (hz : z ∈ S) (h0 : z.im = 0) : wU n z ∈ range jU₀ := by
    rw [show range jU₀ = Subtype.val ⁻¹' range j₀ from openGraphLabel_range ..]
    change (wU n z : M) ∈ range j₀
    rw [hread n z hz]
    exact hTrace₀ n z hz h0
  have hTr₁ (n : ℕ) (z : ℂ) (hz : z ∈ S) (h1 : z.im = 1) : wU n z ∈ range jU₁ := by
    rw [show range jU₁ = Subtype.val ⁻¹' range j₁ from openGraphLabel_range ..]
    change (wU n z : M) ∈ range j₁
    rw [hread n z hz]
    exact hTrace₁ n z hz h1
  let KU : Set U := Subtype.val ⁻¹' K
  have hCompactU : IsCompact KU := by
    apply U.isOpen.isOpenEmbedding_subtypeVal.isEmbedding.isInducing.isCompact_iff.2
    have heq : (Subtype.val : U → M) '' KU = K := by
      ext x
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hx
        exact ⟨⟨x, hKU hx⟩, hx, rfl⟩
    exact heq.symm ▸ hK
  have hConfU (n : ℕ) : MapsTo (wU n) S KU := by
    intro z hz
    change (wU n z : M) ∈ K
    rw [hread n z hz]
    exact hConf n hz
  have hDer (n : ℕ) (z : ℂ) (hz : z ∈ S) :
      fderivWithin ℝ (eU ∘ wU n) complexStrip z =
        fderivWithin ℝ (e ∘ w n) complexStrip z := by
    have heq : eU ∘ wU n =ᶠ[𝓝[complexStrip] z] e ∘ w n := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2)] with q hq hqB
      exact congrArg e (hread n q ⟨hq, hqB⟩)
    exact heq.fderivWithin_eq (heq.eq_of_nhdsWithin hz.1)
  have hScaleU : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ (eU ∘ wU n) complexStrip (c n)‖ = 1 ∧
      ∀ y ∈ complexStrip, dist (c n) y ≤ ε n * R n →
        ε n * ‖fderivWithin ℝ (eU ∘ wU n) complexStrip y‖ ≤ 2 := by
    filter_upwards [hScale, hc.eventually (ball_mem_nhds z₀ (by norm_num : (0 : ℝ) < 1 / 2)),
      hShrink.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hn hcn hsn
    have hcB : c n ∈ ball z₀ 1 := ball_subset_ball (by norm_num) hcn
    refine ⟨by rw [hDer n (c n) ⟨hcS n, hcB⟩]; exact hn.1, ?_⟩
    intro y hy hyd
    have hyB : y ∈ ball z₀ 1 := by
      have hh := dist_triangle y (c n) z₀
      rw [dist_comm y (c n)] at hh
      change dist y z₀ < 1
      have hcn' : dist (c n) z₀ < 1 / 2 := hcn
      linarith
    rw [hDer n y ⟨hy, hyB⟩]
    exact hn.2 y hy hyd
  exact not_normalized_graph_of_locallyUniformly heU.isEmbedding heU'
    hL₀ hL₁ hcU₀ hcU₁ (restrictGraphStructure J U) hTame hwU hEqU hTr₀ hTr₁
    hCompactU hConfU hvCont hValues hcS hc hε hε₀ hR hShrink hScaleU

end JainFirst.Unconditional.ContinuationJets
