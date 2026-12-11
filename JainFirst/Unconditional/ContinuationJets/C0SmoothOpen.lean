module

public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphUpgrade
public import JainFirst.Unconditional.ContinuationCentralEquationPassage.GraphReadback
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLift
public import JainFirst.Unconditional.ContinuationCentralSmallEnergy.OpenGraphLabels
import all JainFirst.StripCompactnessRescaling
public import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph

/-!
# Eventual graph equations retain all closed-strip jets

This version of the established open-graph bootstrap permits the original
homogeneous equation and boundary traces to become exact only eventually on
the fixed window. It retains every member of the sequence in the convergence
conclusion. This is the needed form at a translated continuation end: the
translated maps are not globally autonomous native strips.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationJets

open Floer StripCompactness ContinuationCentralSmallEnergy ContinuationCentralEquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M Y E₁ H₁ N₁ E₀ H₀ N₀ F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => Complex.equivRealProdCLM

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
private theorem eventually_complexify_graph_CR {w : R2 → M} {J : SmoothAlmostComplexStructure I M}
    {z : ℂ} (hw : MDifferentiableAt IR I w (L z))
    (h : IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J.almostComplexStructureAt (w (L z)))
      (mfderiv IR I w (L z)).toLinearMap) :
    mfderiv IC I (w ∘ L) z Complex.I = J (w (L z)) (mfderiv IC I (w ∘ L) z (1 : ℂ)) := by
  have he : MDifferentiableAt IC IR L z :=
    (Complex.equivRealProdCLM.contDiff.contMDiff : ContMDiff IC IR ∞ L).mdifferentiableAt (by simp)
  have heq (a : ℂ) : mfderiv IC I (w ∘ L) z a = mfderiv IR I w (L z) (L a) := by
    rw [mfderiv_comp z hw he, mfderiv_eq_fderiv, Complex.equivRealProdCLM.fderiv]
    rfl
  rw [heq,heq,show L Complex.I = (0,1) by rfl,show L (1 : ℂ) = (1,0) by rfl]
  rw [isComplexLinearMap_stdComplexLine_iff] at h
  simp only [ContinuousLinearMap.coe_coe, stdComplexLineReal_eq, stdComplexLineImag_eq,
    SmoothAlmostComplexStructure.almostComplexStructureAt_apply] at h
  convert h using 1

/-- On one fixed window, eventually exact original graph equations and
traces, value convergence and compact-local first-gradient bounds imply all
closed-strip chart jets of the original physical readout, on the full sequence. -/
theorem open_graph_window_smooth_readback_eventually
    {Ω : SmoothTwoForm I M} (hΩ : Ω.IsNondegenerate)
    (J : SmoothAlmostComplexStructure I M) (U : Opens M) (base : U)
    (hTame : SmoothTwoForm.Tames (SmoothForm.mpullback (Subtype.val : U → M) contMDiff_subtype_val Ω : SmoothTwoForm I U)
      (restrictGraphStructure J U))
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hj₀ : hΩ.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hΩ.IsLagrangianEmbedding I₁ j₁) (hc₀ : IsClosed (range j₀)) (hc₁ : IsClosed (range j₁))
    {e : M → Y} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, Y) ∞ e)
    {P : M → N} (hP : ContMDiff I I' ∞ P)
    {u : ℕ → R2 → M} {v : R2 → M} {V : Set R2} (hV : IsOpen V)
    (hu : ∀ n, ContMDiffOn IR I ∞ (u n) (closedStrip ∩ V))
    (hv : ContinuousOn v (closedStrip ∩ V))
    (hU : ∀ n, MapsTo (u n) (closedStrip ∩ V) U)
    (hvU : MapsTo v (closedStrip ∩ V) U)
    (hval : TendstoLocallyUniformlyOn u v atTop (closedStrip ∩ V))
    (hEquations : ∀ᶠ n in atTop,
      (∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (u n z)) (mfderiv IR I (u n) z).toLinearMap) ∧
      (∀ z ∈ (closedStrip ∩ V), z.2 = 0 → u n z ∈ range j₀) ∧
      (∀ z ∈ (closedStrip ∩ V), z.2 = 1 → u n z ∈ range j₁))
    (hgrad : ∀ Q, IsCompact Q → Q ⊆ complexStrip ∩ L ⁻¹' V → ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (e ∘ u n ∘ L) complexStrip z‖ ≤ C) :
    ContMDiffOn IC I' ∞ (P ∘ v ∘ L) (complexStrip ∩ L ⁻¹' V) ∧
    ∀ (p : N) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ u n ∘ L) complexStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I' p ∘ P ∘ v ∘ L) complexStrip) atTop
      ((complexStrip ∩ L ⁻¹' V) ∩ (P ∘ v ∘ L) ⁻¹' (extChartAt I' p).source) := by
  let Vc := L ⁻¹' V
  have hVc : IsOpen Vc := hV.preimage Complex.equivRealProdCLM.continuous
  let S := complexStrip ∩ Vc
  have hMap : MapsTo L S (closedStrip ∩ V) := fun _ hz ↦ ⟨hz.1,hz.2⟩
  let w (n : ℕ) := openGraphLift U base (u n) ∘ L
  let wLim := openGraphLift U base v ∘ L
  have heL : ContMDiff IC IR ∞ L := Complex.equivRealProdCLM.contDiff.contMDiff
  have hw (n : ℕ) : ContMDiffOn IC I ∞ (w n) S :=
    (openGraphLift_smooth_on U base (hu n) (hU n)).comp heL.contMDiffOn hMap
  have hwv (z : ℂ) (hz : z ∈ S) : (wLim z : M) = v (L z) :=
    openGraphLift_read U base v (hvU (hMap hz))
  have hwu (n : ℕ) (z : ℂ) (hz : z ∈ S) : (w n z : M) = u n (L z) :=
    openGraphLift_read U base (u n) (hU n (hMap hz))
  have hwLim : ContinuousOn wLim S := by
    rw [continuousOn_iff_continuous_domRestrict]
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
    exact continuousOn_iff_continuous_domRestrict.mp
      ((hv.comp Complex.equivRealProdCLM.continuous.continuousOn hMap).congr fun z hz ↦ hwv z hz)
  have hWval : TendstoLocallyUniformlyOn w wLim atTop S := by
    have hc := hval.comp L hMap Complex.equivRealProdCLM.continuous.continuousOn
    rw [Metric.tendstoLocallyUniformlyOn_iff] at hc ⊢
    intro ε hε z hz
    obtain ⟨Q,hQ,hq⟩ := hc ε hε z hz
    refine ⟨Q ∩ S,inter_mem hQ self_mem_nhdsWithin,?_⟩
    filter_upwards [hq] with n hn x hx
    change dist (wLim x : M) (w n x : M) < ε
    rw [hwv x hx.2,hwu n x hx.2]
    exact hn x hx.1
  let JU := restrictGraphStructure J U
  have hEqW (n : ℕ)
      (hEq : ∀ z ∈ openStrip ∩ V, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
        (J.almostComplexStructureAt (u n z)) (mfderiv IR I (u n) z).toLinearMap)
      (z : ℂ) (hz : z ∈ graphStripInterior ∩ Vc) :
      mfderiv IC I (w n) z Complex.I = JU (w n z) (mfderiv IC I (w n) z (1 : ℂ)) := by
    have hZ : L z ∈ openStrip ∩ V := ⟨hz.1,hz.2⟩
    have ho : IsOpen (openStrip ∩ V) := (isOpen_Ioo.preimage continuous_snd).inter hV
    have hS : openStrip ∩ V ⊆ closedStrip ∩ V := fun _ h ↦ ⟨Ioo_subset_Icc_self h.1,h.2⟩
    have hN := mem_of_superset (ho.mem_nhds hZ) hS
    exact eventually_complexify_graph_CR (((openGraphLift_smooth_on U base (hu n) (hU n)).contMDiffAt hN).mdifferentiableAt (by simp))
      (openGraphLift_preserves_graph_equation U base (mem_of_superset hN (fun _ hz' ↦ hU n hz')) (hEq _ hZ))
  let jU₀ := openGraphLabel U hj₀.isImmersion.contMDiff.continuous
  let jU₁ := openGraphLabel U hj₁.isImmersion.contMDiff.continuous
  have hL₀ := openGraphLabel_isLagrangian U hΩ hj₀
  have hL₁ := openGraphLabel_isLagrangian U hΩ hj₁
  have hcU₀ := openGraphLabel_closed U hj₀.isImmersion.contMDiff.continuous hc₀
  have hcU₁ := openGraphLabel_closed U hj₁.isImmersion.contMDiff.continuous hc₁
  have hLocal : LocalGraphEquations JU w (range jU₀) (range jU₁) Vc := by
    intro z hz
    refine ⟨Vc,hVc,hz.2,Subset.rfl,?_⟩
    filter_upwards [hEquations] with n hn
    refine ⟨hEqW n hn.1, ?_, ?_⟩
    · intro q hq h0
      rw [show range jU₀ = Subtype.val ⁻¹' range j₀ from openGraphLabel_range ..]
      change (w n q : M) ∈ range j₀
      rw [hwu n q hq]
      exact hn.2.1 _ (hMap hq) h0
    · intro q hq h1
      rw [show range jU₁ = Subtype.val ⁻¹' range j₁ from openGraphLabel_range ..]
      change (w n q : M) ∈ range j₁
      rw [hwu n q hq]
      exact hn.2.2 _ (hMap hq) h1
  let eU : U → Y := e ∘ Subtype.val
  have heU : Isometry eU := fun a b ↦ he a.val b.val
  have heU' : IsImmersion I 𝓘(ℝ, Y) ∞ eU := isImmersion_comp_isLocalDiffeomorph (isLocalDiffeomorph_subtype_val (U := U)) he'
  have hg (Q : Set ℂ) (hQ : IsCompact Q) (hQS : Q ⊆ S) : ∃ C, ∀ n, ∀ z ∈ Q,
      ‖fderivWithin ℝ (eU ∘ w n) complexStrip z‖ ≤ C := by
    obtain ⟨C,hC⟩ := hgrad Q hQ hQS
    refine ⟨C,fun n z hz ↦ ?_⟩
    have heq : eU ∘ w n =ᶠ[𝓝[complexStrip] z] e ∘ u n ∘ L := by
      filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hVc.mem_nhds (hQS hz).2)] with q hq hqV
      exact congrArg e (hwu n q ⟨hq,hqV⟩)
    rw [heq.fderivWithin_eq (heq.eq_of_nhdsWithin (hQS hz).1)]
    exact hC n z hz
  obtain ⟨hs,hj⟩ := graph_window_smooth_and_jets heU heU' hL₀ hL₁ hcU₀ hcU₁ hTame hVc hw
    hLocal hwLim hWval hg
  let PU : U → N := P ∘ Subtype.val
  have hPU : ContMDiff I I' ∞ PU := hP.comp contMDiff_subtype_val
  have hvEq : EqOn (PU ∘ wLim) (P ∘ v ∘ L) S := fun z hz ↦ congrArg P (hwv z hz)
  have huEq (n : ℕ) : EqOn (PU ∘ w n) (P ∘ u n ∘ L) S := fun z hz ↦ congrArg P (hwu n z hz)
  refine ⟨(hPU.comp_contMDiffOn hs).congr fun _ h ↦ (hvEq h).symm,?_⟩
  intro p k
  let χ := extChartAt I' p
  let T := S ∩ (P ∘ v ∘ L) ⁻¹' χ.source
  have hT : T = S ∩ (PU ∘ wLim) ⁻¹' χ.source := by
    ext z
    constructor <;> rintro ⟨hS,hχ⟩ <;> refine ⟨hS,?_⟩
    · change (PU ∘ wLim) z ∈ χ.source
      rw [hvEq hS]
      exact hχ
    · change (P ∘ v ∘ L) z ∈ χ.source
      rw [← hvEq hS]
      exact hχ
  have hh (j : ℕ) := hT ▸ closed_graph_jets_readback hPU hVc hw hs hWval hj p j
  have hTransfer := tendstoLocallyUniformlyOn_within_jets_congr_local
    (S := complexStrip) (T := T) (fun _ hz ↦ hz.1.1) (g := fun n ↦ χ ∘ P ∘ u n ∘ L)
    (by
      intro z hz
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hVc z hz.1.2
      exact ⟨r,hr,Eventually.of_forall fun n q hq ↦ congrArg χ (huEq n ⟨hq.1,hball hq.2⟩)⟩)
    hh
  refine (hTransfer k).congr_right ?_
  intro z hz
  have heq : χ ∘ PU ∘ wLim =ᶠ[𝓝[complexStrip] z] χ ∘ P ∘ v ∘ L := by
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (hVc.mem_nhds hz.1.2)] with q hq hqV
    exact congrArg χ (hvEq ⟨hq,hqV⟩)
  exact (heq.iteratedFDerivWithin ℝ k).eq_of_nhdsWithin hz.1.1

end JainFirst.Unconditional.ContinuationJets

