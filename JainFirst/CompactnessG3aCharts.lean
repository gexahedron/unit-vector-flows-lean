module

public import JainFirst.LagrangianBoundaryFamilyEnergy
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import TauCeti.Geometry.Manifold.Complex.TotallyReal.AdaptedChart.Family
import TauCeti.Analysis.Calculus.Bilinear
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.RCLike.OperatorNorm
import TauCeti.Topology.Algebra.Module.BilinearForm
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.ModelSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.JHolomorphic.Energy.MeanValue

/-!
# Coordinate control for the compact-family energy gap

The adapted charts for a converging sequence and its limit have common coordinate windows.
Their `C³` control gives continuous spatial jets through order two for the pushed-forward
structures, and continuous coefficients for the transported two-form.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Module Set TauCeti
open scoped ContDiff InnerProductSpace Manifold Topology

namespace JainFirst

section Jets

variable {P E F G D : Type*} {l : Filter P}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup D] [NormedSpace ℝ D]

private theorem tendstoContDiffAt_fderiv {f : P → E → F} {f₀ : E → F} {x : E}
    {n : ℕ} (h : TendstoContDiffAt ℝ (n + 1) f f₀ l x) :
    TendstoContDiffAt ℝ n (fun p ↦ fderiv ℝ (f p)) (fderiv ℝ f₀) l x := by
  rw [tendstoContDiffAt_iff]
  intro k hk
  have hc := (continuousMultilinearCurryRightEquiv' ℝ k E F).continuous
  have he (g : E → F) (y : E) :
      continuousMultilinearCurryRightEquiv' ℝ k E F (iteratedFDeriv ℝ (k + 1) g y) =
        iteratedFDeriv ℝ k (fderiv ℝ g) y := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      LinearIsometryEquiv.apply_symm_apply]
  simpa only [Function.comp_def, he] using
    (hc.tendsto _).comp (h.tendsto_iteratedFDeriv (Nat.succ_le_succ hk))

private theorem tendstoContDiffAt_clm_comp {f : P → D → F →L[ℝ] G} {f₀ : D → F →L[ℝ] G}
    {g : P → D → E →L[ℝ] F} {g₀ : D → E →L[ℝ] F} {x : D}
    (hf : TendstoContDiffAt ℝ 2 f f₀ l x) (hg : TendstoContDiffAt ℝ 2 g g₀ l x)
    (hfd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (f p.1) p.2)
    (hgd : ∀ᶠ p in l ×ˢ 𝓝 x, ContDiffAt ℝ 2 (g p.1) p.2)
    (hf₀ : ContDiffAt ℝ 2 f₀ x) (hg₀ : ContDiffAt ℝ 2 g₀ x) :
    TendstoContDiffAt ℝ 2 (fun p y ↦ (f p y).comp (g p y)) (fun y ↦ (f₀ y).comp (g₀ y)) l x := by
  let B (q : (F →L[ℝ] G) × (E →L[ℝ] F)) := q.1.comp q.2
  have hB : ContDiff ℝ 2 B := contDiff_fst.clm_comp contDiff_snd
  exact (hB.contDiffAt.tendstoContDiffAt_const).comp (hf.prodMk hg hfd hgd hf₀ hg₀)
    (Eventually.of_forall fun _ ↦ hB.contDiffAt) (hfd.and hgd |>.mono fun _ h ↦ h.1.prodMk h.2)
    hB.contDiffAt (hf₀.prodMk hg₀)

private theorem tendstoContDiffAt_linearEquiv_comp (A : F ≃L[ℝ] G)
    {f : P → E → F} {f₀ : E → F} {x : E} {n : ℕ} (h : TendstoContDiffAt ℝ n f f₀ l x) :
    TendstoContDiffAt ℝ n (fun p ↦ A ∘ f p) (A ∘ f₀) l x := by
  rw [tendstoContDiffAt_iff]
  intro k hk
  let L := A.continuousMultilinearMapCongrRight (fun _ : Fin k ↦ E)
  have hd (g : E → F) (y : E) :
      iteratedFDeriv ℝ k (A ∘ g) y = L (iteratedFDeriv ℝ k g y) := by
    rw [A.iteratedFDeriv_comp_left, ContinuousLinearEquiv.continuousMultilinearMapCongrRight_apply]
  change Tendsto (fun p : P × E ↦ iteratedFDeriv ℝ k (A ∘ f p.1) p.2) _
    (𝓝 (iteratedFDeriv ℝ k (A ∘ f₀) x))
  simp only [hd]
  exact (L.continuous.tendsto _).comp (h.tendsto_iteratedFDeriv hk)

private theorem tendstoContDiffAt_comp_linearEquiv (A : G ≃L[ℝ] E)
    {f : P → E → F} {f₀ : E → F} {x : G} {n : ℕ} (h : TendstoContDiffAt ℝ n f f₀ l (A x)) :
    TendstoContDiffAt ℝ n (fun p ↦ f p ∘ A) (f₀ ∘ A) l x := by
  rw [tendstoContDiffAt_iff]
  intro k hk
  let L := ContinuousLinearEquiv.continuousMultilinearMapCongrLeft F (fun _ : Fin k ↦ A)
  have hd (g : E → F) (y : G) :
      iteratedFDeriv ℝ k (g ∘ A) y = L (iteratedFDeriv ℝ k g (A y)) := by
    simpa only [L, ContinuousLinearEquiv.continuousMultilinearMapCongrLeft_apply,
      ← iteratedFDerivWithin_univ, preimage_univ] using
      A.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (mem_univ (A y)) k
  have hlim := (h.tendsto_iteratedFDeriv hk).comp
    (tendsto_fst.prodMk ((A.continuous.tendsto x).comp tendsto_snd) :
      Tendsto (fun q : P × G ↦ (q.1, A q.2)) (l ×ˢ 𝓝 x) (l ×ˢ 𝓝 (A x)))
  change Tendsto (fun p : P × G ↦ iteratedFDeriv ℝ k (f p.1 ∘ A) p.2) _
    (𝓝 (iteratedFDeriv ℝ k (f₀ ∘ A) x))
  simp only [hd]
  exact (L.continuous.tendsto _).comp hlim

private theorem tendstoContDiffAt_nhds_eq [TopologicalSpace P] {p : P}
    {f : P → E → F} {f₀ : E → F} {x : E} {n : ℕ}
    (h : TendstoContDiffAt ℝ n f f₀ (𝓝 p) x) : f p x = f₀ x :=
  tendsto_nhds_unique (tendsto_pure_nhds _ (p, x))
    (h.tendsto.mono_left ((pure_le_nhds (p, x)).trans nhds_prod_eq.le))

end Jets

section OnePoint

variable {E Y : Type*} [TopologicalSpace E] [TopologicalSpace Y]

private theorem isCompact_onePoint_of_mem_infty {C : Set (OnePoint ℕ)}
    (hC : OnePoint.infty ∈ C) : IsCompact C := by
  refine IsClosed.isCompact (isOpen_compl_iff.mp (isOpen_iff_mem_nhds.2 fun p hp ↦ ?_))
  cases p with
  | infty => exact (hp hC).elim
  | coe n => simpa only [OnePoint.nhds_coe_eq, nhds_discrete, Filter.map_pure, mem_pure] using hp

private theorem continuousOn_onePoint_prod {f : OnePoint ℕ × E → Y}
    {C : Set (OnePoint ℕ)} {U : Set E}
    (hlim : ∀ x ∈ U, Tendsto f (𝓝 OnePoint.infty ×ˢ 𝓝 x) (𝓝 (f (OnePoint.infty, x))))
    (hcoe : ∀ n : ℕ, (n : OnePoint ℕ) ∈ C → ContinuousOn (fun x ↦ f (n, x)) U) :
    ContinuousOn f (C ×ˢ U) := by
  rintro ⟨p, x⟩ ⟨hp, hx⟩
  cases p with
  | infty => exact (hlim x hx).mono_left (nhdsWithin_le_nhds.trans nhds_prod_eq.le)
  | coe n =>
    have hn : 𝓝 (n : OnePoint ℕ) = pure (n : OnePoint ℕ) := by
      rw [OnePoint.nhds_coe_eq, nhds_discrete, Filter.map_pure]
    have hnC : C ∈ 𝓝 (n : OnePoint ℕ) := by simpa only [hn, mem_pure] using hp
    rw [ContinuousWithinAt, nhdsWithin_prod_eq, nhdsWithin_eq_nhds.2 hnC, hn, pure_prod,
      tendsto_map'_iff]
    exact hcoe n hp x hx

end OnePoint

section Chart

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem extended_source (x : M) :
    (extChartPartialDiffeomorph I 3 x).source = (extChartAt I x).source := by
  rw [extChartPartialDiffeomorph_source, (isOpen_extChartAt_target x).interior_eq]
  exact inter_eq_left.mpr (extChartAt I x).mapsTo

private theorem extended_target (x : M) :
    (extChartPartialDiffeomorph I 3 x).target = (extChartAt I x).target := by
  rw [extChartPartialDiffeomorph_target, (isOpen_extChartAt_target x).interior_eq]

private def inExtendedChart (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) :
    PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V E 3 :=
  ψ.symm.trans (extChartPartialDiffeomorph I 3 x)

omit [I.Boundaryless] in
private theorem inExtendedChart_apply (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) :
    ⇑(inExtendedChart x ψ) = extChartAt I x ∘ ψ.symm := by
  rw [inExtendedChart, PartialDiffeomorph.coe_trans, coe_extChartPartialDiffeomorph]

omit [I.Boundaryless] in
private theorem inExtendedChart_symm_apply (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) :
    ⇑(inExtendedChart x ψ).symm = ψ ∘ (extChartAt I x).symm := by
  rw [inExtendedChart, PartialDiffeomorph.coe_trans_symm]
  funext z
  exact congrArg ψ (extChartPartialDiffeomorph_symm_apply I 3 x z)

private theorem mem_extChart_target_of_mem_transition (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) {z : V} (hz : z ∈ (inExtendedChart x ψ).source) :
    inExtendedChart x ψ z ∈ (extChartAt I x).target := by
  have h := (inExtendedChart x ψ).map_source hz
  rw [inExtendedChart, PartialDiffeomorph.trans_target, extended_target] at h
  exact h.1

private theorem pushedForward_eq (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (J : SmoothAlmostComplexStructure I M) {y : V} (hy : y ∈ (inExtendedChart x ψ).source) :
    let a := inExtendedChart x ψ
    J.chartPushforward ψ.toOpenPartialHomeomorph y =
      (fderiv ℝ a.symm (a y)).comp ((J.inChart x (a y)).comp (fderiv ℝ a y)) := by
  let a := inExtendedChart x ψ
  have haz := mem_extChart_target_of_mem_transition x ψ hy
  have hd : DifferentiableAt ℝ a y := (contMDiffOn_iff_contDiffOn.mp a.contMDiffOn
    |>.contDiffAt (a.open_source.mem_nhds hy)).differentiableAt (by norm_num)
  have hds : DifferentiableAt ℝ a.symm (a y) :=
    (contMDiffOn_iff_contDiffOn.mp a.symm.contMDiffOn
      |>.contDiffAt (a.open_target.mem_nhds (a.map_source hy))).differentiableAt (by norm_num)
  rw [← J.toContMDiff_chartPushforward 2, ← J.toContMDiff_inChart (n := 2)]
  suffices h : (J.toContMDiff 2).chartPushforward ψ.toOpenPartialHomeomorph y =
      a.toOpenPartialHomeomorph.pullbackEnd ((J.toContMDiff 2).inChart x) y by
    rw [OpenPartialHomeomorph.pullbackEnd_def] at h
    exact h
  refine (J.toContMDiff 2).chartPushforward_eq_pullbackEnd_inChart x
    ψ.toOpenPartialHomeomorph a.toOpenPartialHomeomorph haz ?_ ?_ hd hds
  · have h := hy
    rw [inExtendedChart, PartialDiffeomorph.trans_source, extended_source] at h
    filter_upwards [isOpen_extChartAt_source (I := I) x |>.mem_nhds h.2] with z hz
    change ψ z = a.symm (extChartAt I x z)
    rw [inExtendedChart_symm_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  · filter_upwards [a.open_source.mem_nhds hy] with z hz
    have h : z ∈ (inExtendedChart x ψ).source := hz
    rw [inExtendedChart, PartialDiffeomorph.trans_source, extended_source] at h
    change ψ.symm z = (extChartAt I x).symm (a z)
    rw [inExtendedChart_apply, Function.comp_apply, (extChartAt I x).left_inv h.2]

private theorem contDiffAt_transition (a : PartialDiffeomorph 𝓘(ℝ, V) 𝓘(ℝ, E) V E 3)
    {y : V} (hy : y ∈ a.source) : ContDiffAt ℝ 3 a y :=
  (contMDiffOn_iff_contDiffOn.mp a.contMDiffOn).contDiffAt (a.open_source.mem_nhds hy)

private theorem tendstoContDiffAt_pushedForward {P : Type*} {l : Filter P}
    {x : M} {ψ : P → PartialDiffeomorph I 𝓘(ℝ, V) M V 3}
    {ψ₀ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3}
    {J : P → SmoothAlmostComplexStructure I M} {J₀ : SmoothAlmostComplexStructure I M}
    {y : V} (hy : y ∈ (inExtendedChart x ψ₀).source)
    (hye : ∀ᶠ q in l ×ˢ 𝓝 y, q.2 ∈ (inExtendedChart x (ψ q.1)).source)
    (ha : TendstoContDiffAt ℝ 3 (fun p ↦ inExtendedChart x (ψ p) : P → V → E)
      (inExtendedChart x ψ₀) l y)
    (hb : TendstoContDiffAt ℝ 3 (fun p ↦ (inExtendedChart x (ψ p)).symm : P → E → V)
      (inExtendedChart x ψ₀).symm l (inExtendedChart x ψ₀ y))
    (hJ : TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) (J₀.inChart x) l
      (inExtendedChart x ψ₀ y)) :
    TendstoContDiffAt ℝ 2 (fun p ↦ (J p).chartPushforward (ψ p).toOpenPartialHomeomorph)
      (J₀.chartPushforward ψ₀.toOpenPartialHomeomorph) l y := by
  let a (p : P) := inExtendedChart x (ψ p)
  let a₀ := inExtendedChart x ψ₀
  have ht₀ := mem_extChart_target_of_mem_transition x ψ₀ hy
  have ha₀ := contDiffAt_transition a₀ hy
  have hae := hye.mono fun p h ↦ contDiffAt_transition (a p.1) h
  have hdg₀ := (contDiffAt_transition a₀.symm (a₀.map_source hy)).fderiv_right
    (show (2 : ℕ∞ω) + 1 ≤ 3 by norm_num)
  have hdge := hye.mono fun p h ↦
    (contDiffAt_transition (a p.1).symm ((a p.1).map_source h)).fderiv_right
      (show (2 : ℕ∞ω) + 1 ≤ 3 by norm_num)
  have hj₀ := ((J₀.contDiffOn_inChart x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds ht₀)).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hje := hye.mono fun p h ↦ (((J p.1).contDiffOn_inChart x).contDiffAt
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChart_target_of_mem_transition x _ h))).of_le
      (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have ha₂₀ := ha₀.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have ha₂e := hae.mono fun _ h ↦ h.of_le (show (2 : ℕ∞ω) ≤ 3 by norm_num)
  have hD := (tendstoContDiffAt_fderiv hb).comp (ha.of_le (by decide))
    hdge ha₂e hdg₀ ha₂₀
  have hA := (hJ.of_le (show 2 ≤ 3 by decide)).comp (ha.of_le (by decide))
    hje ha₂e hj₀ ha₂₀
  have hB := tendstoContDiffAt_clm_comp hA (tendstoContDiffAt_fderiv ha)
    ((hje.and ha₂e).mono fun _ h ↦ h.1.comp _ h.2)
    (hae.mono fun _ h ↦ h.fderiv_right (by norm_num))
    (hj₀.comp _ ha₂₀) (ha₀.fderiv_right (by norm_num))
  have h := tendstoContDiffAt_clm_comp hD hB
    ((hdge.and ha₂e).mono fun _ h ↦ h.1.comp _ h.2)
    (((hje.and ha₂e).and hae).mono fun _ h ↦
      (h.1.1.comp _ h.1.2).clm_comp (h.2.fderiv_right (by norm_num)))
    (hdg₀.comp _ ha₂₀) ((hj₀.comp _ ha₂₀).clm_comp (ha₀.fderiv_right (by norm_num)))
  refine h.congr_of_eventuallyEq (hye.mono fun p hp ↦ (pushedForward_eq x _ _ hp).symm) ?_
  exact eventually_of_mem (a₀.open_source.mem_nhds hy)
    (fun z hz ↦ (pushedForward_eq x _ _ hz).symm)

private def chartBilinearForm (form : SmoothTwoForm I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) (z : V) : V →L[ℝ] V →L[ℝ] ℝ :=
  continuousMultilinearCurryFin2 ℝ V ℝ (mpullback 𝓘(ℝ, V) I ψ.symm form.1 z).1

omit [I.Boundaryless] in
private theorem chartBilinearForm_apply (form : SmoothTwoForm I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) (z v w : V) :
    chartBilinearForm form ψ z v w = form.eval₂ (ψ.symm z)
      (mfderiv 𝓘(ℝ, V) I ψ.symm z v) (mfderiv 𝓘(ℝ, V) I ψ.symm z w) := by
  let σ : V [⋀^Fin 2]→L[ℝ] ℝ := mpullback 𝓘(ℝ, V) I ψ.symm form.1 z
  change continuousMultilinearCurryFin2 ℝ V ℝ σ.1 v w = _
  rw [continuousMultilinearCurryFin2_apply]
  rw [SmoothBundleForm.eval₂_apply]
  exact mpullback_apply_pair (I := 𝓘(ℝ, V)) (I' := I) (ψ.symm : V → M) form.1 z v w

omit [I.Boundaryless] in
private theorem continuousOn_chartBilinearForm (form : SmoothTwoForm I M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) :
    ContinuousOn (chartBilinearForm form ψ) ψ.target := by
  apply (continuousMultilinearCurryFin2 ℝ V ℝ).continuous.comp_continuousOn
  apply ContinuousAlternatingMap.continuous_toContinuousMultilinearMap.comp_continuousOn
  intro z hz
  have h := (form.contMDiff (ψ.symm z)).of_le (show (0 : ℕ∞ω) ≤ ∞ by simp)
  have hd := ((ψ.symm.contMDiffOn z hz).contMDiffAt (ψ.open_target.mem_nhds hz)).of_le
    (show (1 : ℕ∞ω) ≤ 3 by norm_num)
  exact (RoughForm.contDiffWithinAt_of_contMDiffWithinAt_modelSpace
    (h.mpullback_form hd (by norm_num)).contMDiffWithinAt).continuousWithinAt

omit [I.Boundaryless] in
private theorem chartSymm_eventuallyEq (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) {z : V} (hz : z ∈ (inExtendedChart x ψ).source) :
    ⇑ψ.symm =ᶠ[𝓝 z] (extChartPartialDiffeomorph I 3 x).symm ∘ inExtendedChart x ψ := by
  let a := inExtendedChart x ψ
  let χ := extChartPartialDiffeomorph I 3 x
  filter_upwards [a.open_source.mem_nhds hz] with w hw
  have hw' : ψ.symm w ∈ χ.source := hw.2
  exact (χ.left_inv hw').symm

omit [I.Boundaryless] in
private theorem chartBilinearForm_eq (form : SmoothTwoForm I M) (x : M)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) {z : V} (hz : z ∈ (inExtendedChart x ψ).source) :
    let a := inExtendedChart x ψ
    chartBilinearForm form ψ z = (chartBilinearForm form (extChartPartialDiffeomorph I 3 x)
      (a z)).bilinearComp (fderiv ℝ a z) (fderiv ℝ a z) := by
  let a := inExtendedChart x ψ
  let χ := extChartPartialDiffeomorph I 3 x
  have h := chartSymm_eventuallyEq x ψ hz
  have ha : a z ∈ χ.target := (a.map_source hz).1
  have hd := mfderiv_comp z (χ.symm.mdifferentiableAt (by norm_num) ha)
    (a.mdifferentiableAt (by norm_num) hz)
  ext v w
  rw [chartBilinearForm_apply, ContinuousLinearMap.bilinearComp_apply, chartBilinearForm_apply,
    h.mfderiv_eq, hd, mfderiv_eq_fderiv]
  exact congrArg (fun (m : M) ↦ form.eval₂ m
    (mfderiv 𝓘(ℝ, E) I χ.symm (a z) (fderiv ℝ a z v))
    (mfderiv 𝓘(ℝ, E) I χ.symm (a z) (fderiv ℝ a z w))) h.eq_of_nhds

omit [I.Boundaryless] in
private theorem extended_embedding_fderiv_eq {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (x : M) (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3) {z : V}
    (hz : z ∈ (inExtendedChart x ψ).source) :
    let a := inExtendedChart x ψ
    fderiv ℝ (e ∘ ψ.symm) z =
      (fderiv ℝ (e ∘ (extChartPartialDiffeomorph I 3 x).symm) (a z)).comp (fderiv ℝ a z) := by
  let a := inExtendedChart x ψ
  let χ := extChartPartialDiffeomorph I 3 x
  have ha : a z ∈ χ.target := (a.map_source hz).1
  have hd : DifferentiableAt ℝ (e ∘ χ.symm) (a z) :=
    ((contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn
      χ.symm.contMDiffOn)).contDiffAt (χ.open_target.mem_nhds ha)).differentiableAt (by norm_num)
  rw [((chartSymm_eventuallyEq x ψ hz).fun_comp e).fderiv_eq, ← Function.comp_assoc]
  exact fderiv_comp z hd ((contDiffAt_transition a hz).differentiableAt (by norm_num))

private theorem continuousOn_chart_data
    (form : SmoothTwoForm I M) {e : M → W} (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (x : M) (ψ : OnePoint ℕ → PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (J : OnePoint ℕ → SmoothAlmostComplexStructure I M) {C : Set (OnePoint ℕ)} {T : Set V}
    (hT : IsOpen T) (hC : OnePoint.infty ∈ C) (hCn : C ∈ 𝓝 OnePoint.infty)
    (hψ : ∀ p ∈ C, T ⊆ (inExtendedChart x (ψ p)).source)
    (ha : ∀ z ∈ T, TendstoContDiffAt ℝ 3 (fun p ↦ inExtendedChart x (ψ p) : _ → V → E)
      (inExtendedChart x (ψ OnePoint.infty)) (𝓝 OnePoint.infty) z)
    (hA : ∀ z ∈ T,
      TendstoContDiffAt ℝ 2 (fun p ↦ (J p).chartPushforward (ψ p).toOpenPartialHomeomorph)
        ((J OnePoint.infty).chartPushforward (ψ OnePoint.infty).toOpenPartialHomeomorph)
        (𝓝 OnePoint.infty) z) :
    let A p := (J p).chartPushforward (ψ p).toOpenPartialHomeomorph
    (∀ k ≤ 2, ContinuousOn (fun q ↦ iteratedFDeriv ℝ k (A q.1) q.2) (C ×ˢ T)) ∧
    ContinuousOn (fun q ↦ chartBilinearForm form (ψ q.1) q.2) (C ×ˢ T) ∧
    ContinuousOn (fun q ↦ fderiv ℝ (e ∘ (ψ q.1).symm) q.2) (C ×ˢ T) := by
  let a p := inExtendedChart x (ψ p)
  let χ := extChartPartialDiffeomorph I 3 x
  have ht p hp : T ⊆ (ψ p).target := fun z hz ↦ (hψ p hp hz).1
  have hreg p : ContDiffOn ℝ 2 ((J p).chartPushforward (ψ p).toOpenPartialHomeomorph)
      (ψ p).target := by
    rw [← SmoothAlmostComplexStructure.toContMDiff_chartPushforward (n := 2)]
    exact (J p).toContMDiff 2 |>.contDiffOn_chartPushforward (ψ p).contMDiffOn
      (ψ p).symm.contMDiffOn (by norm_num)
  have hE p : ContDiffOn ℝ 3 (e ∘ (ψ p).symm) (ψ p).target :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn (ψ p).symm.contMDiffOn)
  refine ⟨fun k hk ↦ continuousOn_onePoint_prod
      (fun z hz ↦ (hA z hz).tendsto_iteratedFDeriv hk) (fun n hn ↦ ?_),
    continuousOn_onePoint_prod (fun z hz ↦ ?_) (fun n hn ↦
      (continuousOn_chartBilinearForm form (ψ n)).mono (ht n hn)),
    continuousOn_onePoint_prod (fun z hz ↦ ?_) (fun n hn ↦
      ((hE n).continuousOn_fderiv_of_isOpen (ψ n).open_target (by norm_num)).mono (ht n hn))⟩
  · exact ((hreg n).continuousOn_iteratedFDerivWithin (by exact_mod_cast hk)
      (ψ n).open_target.uniqueDiffOn).congr (fun z hz ↦
        (iteratedFDerivWithin_of_isOpen k (ψ n).open_target hz).symm) |>.mono (ht n hn)
  · have hzχ : a OnePoint.infty z ∈ χ.target := ((a OnePoint.infty).map_source (hψ _ hC hz)).1
    have hb := (continuousOn_chartBilinearForm form χ).continuousAt (χ.open_target.mem_nhds hzχ)
    have hB := (ContinuousLinearMap.contDiff_precomp_comp (𝕜 := ℝ) (n := 0)
      (E := V) (F := E) (G := ℝ)).continuous
    have hl := (hb.tendsto.comp (ha z hz).tendsto).prodMk_nhds
      ((ha z hz).tendsto_fderiv (by decide))
    rw [chartBilinearForm_eq form x _ (hψ _ hC hz)]
    refine ((hB.tendsto _).comp hl).congr' ?_
    filter_upwards [tendsto_fst hCn, tendsto_snd (hT.mem_nhds hz)] with q hq hqz
    exact (chartBilinearForm_eq form x _ (hψ q.1 hq hqz)).symm
  · have hzχ : a OnePoint.infty z ∈ χ.target := ((a OnePoint.infty).map_source (hψ _ hC hz)).1
    have hb : ContDiffOn ℝ 3 (e ∘ χ.symm) χ.target :=
      contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn χ.symm.contMDiffOn)
    have hc := (hb.continuousOn_fderiv_of_isOpen χ.open_target (by norm_num)).continuousAt
      (χ.open_target.mem_nhds hzχ)
    rw [extended_embedding_fderiv_eq he x _ (hψ _ hC hz)]
    have hl := (hc.tendsto.comp (ha z hz).tendsto).prodMk_nhds
      ((ha z hz).tendsto_fderiv (by decide))
    have hc' : Continuous (fun q : (E →L[ℝ] W) × (V →L[ℝ] E) ↦ q.1.comp q.2) :=
      continuous_fst.clm_comp continuous_snd
    refine ((hc'.tendsto _).comp hl).congr' ?_
    filter_upwards [tendsto_fst hCn, tendsto_snd (hT.mem_nhds hz)] with q hq hqz
    exact (extended_embedding_fderiv_eq he x _ (hψ q.1 hq hqz)).symm

end Chart

section Windows

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}

private theorem exists_chartWindow (x : M)
    (ψ : OnePoint ℕ → PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    {S : Set E} {T : Set V}
    (hS : IsOpen S) (hxS : extChartAt I x x ∈ S) (hSχ : S ⊆ (extChartAt I x).target)
    (hT : IsOpen T) (hxT : ψ OnePoint.infty x ∈ T)
    (hx : ∀ᶠ p in 𝓝 OnePoint.infty, x ∈ (ψ p).source ∧
      (ψ p).source ⊆ (extChartAt I x).source ∧ ψ p x = ψ OnePoint.infty x ∧
      T ⊆ (ψ p).target ∧ MapsTo (extChartAt I x).symm S (ψ p).source)
    (ha : ∀ z ∈ T, TendstoContDiffAt ℝ 3 (fun p ↦ inExtendedChart x (ψ p) : _ → V → E)
      (inExtendedChart x (ψ OnePoint.infty)) (𝓝 OnePoint.infty) z)
    (hb : ∀ z ∈ S, TendstoContDiffAt ℝ 3 (fun p ↦ (inExtendedChart x (ψ p)).symm : _ → E → V)
      (inExtendedChart x (ψ OnePoint.infty)).symm (𝓝 OnePoint.infty) z)
    (hJ : ∀ z ∈ (extChartAt I x).target,
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ (U : Set M) (K : Set V) (C : Set (OnePoint ℕ)) (T' : Set V),
      IsOpen U ∧ x ∈ U ∧ IsCompact K ∧ K ⊆ T' ∧ IsOpen T' ∧ T' ⊆ T ∧ IsCompact C ∧
      C ∈ 𝓝 OnePoint.infty ∧
      (∀ p ∈ C, MapsTo (ψ p) U K ∧ U ⊆ (ψ p).source ∧
        T' ⊆ (inExtendedChart x (ψ p)).source) ∧
      ∀ z ∈ T',
        TendstoContDiffAt ℝ 2 (fun p ↦ (J p).chartPushforward (ψ p).toOpenPartialHomeomorph)
          ((J OnePoint.infty).chartPushforward (ψ OnePoint.infty).toOpenPartialHomeomorph)
          (𝓝 OnePoint.infty) z := by
  let a p := inExtendedChart x (ψ p)
  let z₀ := ψ OnePoint.infty x
  have ha₀ : a OnePoint.infty z₀ = extChartAt I x x := by
    rw [inExtendedChart_apply, Function.comp_apply]
    exact congrArg (extChartAt I x) ((ψ OnePoint.infty).left_inv hx.self_of_nhds.1)
  have hb₀ : (a OnePoint.infty).symm (extChartAt I x x) = z₀ := by
    rw [inExtendedChart_symm_apply, Function.comp_apply,
      (extChartAt I x).left_inv (mem_extChartAt_source x)]
  have hSn : S ∈ 𝓝 (a OnePoint.infty z₀) := ha₀ ▸ hS.mem_nhds hxS
  obtain ⟨T₁, hT₁, hzT₁, hTa⟩ := (ha z₀ hxT).exists_isOpen_eventually_mapsTo hSn
  let T' := T ∩ T₁
  have hT' : IsOpen T' := hT.inter hT₁
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.mp hT' z₀ ⟨hxT, hzT₁⟩
  let K := closedBall z₀ (r / 2)
  have hKT : K ⊆ T' := (closedBall_subset_ball (by linarith)).trans hrT
  have hBn : ball z₀ (r / 2) ∈ 𝓝 ((a OnePoint.infty).symm (extChartAt I x x)) :=
    hb₀ ▸ Metric.ball_mem_nhds z₀ (half_pos hr)
  obtain ⟨S₁, hS₁, hxS₁, hSb⟩ := (hb _ hxS).exists_isOpen_eventually_mapsTo hBn
  let U := (extChartAt I x).source ∩ extChartAt I x ⁻¹' (S ∩ S₁)
  have hU : IsOpen U := (continuousOn_extChartAt x).isOpen_inter_preimage
    (isOpen_extChartAt_source x) (hS.inter hS₁)
  let C : Set (OnePoint ℕ) := {p | (ψ p).source ⊆ (extChartAt I x).source ∧
    T ⊆ (ψ p).target ∧ MapsTo (extChartAt I x).symm S (ψ p).source ∧
    MapsTo (a p) T₁ S ∧ MapsTo (a p).symm S₁ (ball z₀ (r / 2))}
  have hC : C ∈ 𝓝 OnePoint.infty := by
    filter_upwards [hx, hTa, hSb] with p hp hpa hpb
    exact ⟨hp.2.1, hp.2.2.2.1, hp.2.2.2.2, hpa, hpb⟩
  have hinfty : OnePoint.infty ∈ C := mem_of_mem_nhds hC
  have ht p (hp : p ∈ C) : T' ⊆ (a p).source := fun z hz ↦ by
    have hp' := hp.2.1 hz.1
    exact ⟨hp', by
      change (ψ p).symm z ∈ (extChartPartialDiffeomorph I 3 x).source
      rw [extended_source]
      exact hp.1 ((ψ p).map_target hp')⟩
  refine ⟨U, K, C, T', hU, ⟨mem_extChartAt_source x, hxS, hxS₁⟩,
    isCompact_closedBall _ _, hKT, hT', inter_subset_left,
    isCompact_onePoint_of_mem_infty hinfty, hC, ?_, ?_⟩
  · intro p hp
    refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, ht p hp⟩
    · have h := hp.2.2.2.2 hz.2.2
      rw [inExtendedChart_symm_apply, Function.comp_apply, (extChartAt I x).left_inv hz.1] at h
      exact ball_subset_closedBall h
    · have h := hp.2.2.1 hz.2.1
      rwa [(extChartAt I x).left_inv hz.1] at h
  · intro z hz
    have haz : a OnePoint.infty z ∈ S := hinfty.2.2.2.1 hz.2
    refine tendstoContDiffAt_pushedForward (ht _ hinfty hz) ?_
      (ha z hz.1) (hb _ haz) (hJ _ (hSχ haz))
    filter_upwards [tendsto_fst hC, tendsto_snd (hT'.mem_nhds hz)] with q hq hqz
    exact ht q.1 hq hqz

omit [FiniteDimensional ℝ V] in
private theorem exists_fixedCharts (x : M)
    (A : E ≃L[ℝ] V) :
    ∃ (ψ : OnePoint ℕ → PartialDiffeomorph I 𝓘(ℝ, V) M V 3) (S : Set E) (T : Set V),
      IsOpen S ∧ extChartAt I x x ∈ S ∧ S ⊆ (extChartAt I x).target ∧
      IsOpen T ∧ ψ OnePoint.infty x ∈ T ∧
      (∀ᶠ p in 𝓝 OnePoint.infty, x ∈ (ψ p).source ∧
        (ψ p).source ⊆ (extChartAt I x).source ∧ ψ p x = ψ OnePoint.infty x ∧
        T ⊆ (ψ p).target ∧ MapsTo (extChartAt I x).symm S (ψ p).source) ∧
      (∀ z ∈ T, TendstoContDiffAt ℝ 3 (fun p ↦ inExtendedChart x (ψ p) : _ → V → E)
        (inExtendedChart x (ψ OnePoint.infty)) (𝓝 OnePoint.infty) z) ∧
      ∀ z ∈ S, TendstoContDiffAt ℝ 3 (fun p ↦ (inExtendedChart x (ψ p)).symm : _ → E → V)
        (inExtendedChart x (ψ OnePoint.infty)).symm (𝓝 OnePoint.infty) z := by
  let χ := extChartPartialDiffeomorph I 3 x
  let ψ := χ.trans A.toPartialDiffeomorph
  have hsrc : ψ.source = (extChartAt I x).source := by
    simp [ψ, χ, ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv, extended_source]
  have hxs : x ∈ ψ.source := hsrc.symm ▸ mem_extChartAt_source x
  let a := inExtendedChart x ψ
  have has : ψ.target ⊆ a.source := fun z hz ↦ ⟨hz, by
    change ψ.symm z ∈ χ.source
    rw [show χ.source = _ from extended_source x, ← hsrc]
    exact ψ.map_target hz⟩
  have hat : (extChartAt I x).target ⊆ a.target := fun z hz ↦ by
    have hzχ : z ∈ χ.target := (extended_target (I := I) x).symm ▸ hz
    refine ⟨hzχ, ?_⟩
    change χ.symm z ∈ ψ.source
    rw [hsrc, ← extended_source]
    exact χ.map_target hzχ
  exact ⟨fun _ ↦ ψ, (extChartAt I x).target, ψ.target, isOpen_extChartAt_target x,
    mem_extChartAt_target x, subset_rfl, ψ.open_target, ψ.map_source hxs, Eventually.of_forall
      (fun _ ↦ ⟨hxs, hsrc.le, rfl, subset_rfl, fun z hz ↦ hsrc ▸ (extChartAt I x).map_target hz⟩),
    fun z hz ↦ (contDiffAt_transition a (has hz)).tendstoContDiffAt_const,
    fun z hz ↦ (contDiffAt_transition a.symm (hat hz)).tendstoContDiffAt_const⟩

section Adapted

variable [FiniteDimensional ℝ E] {F H' N : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {hω : form.IsNondegenerate} {i : N → M}

private theorem exists_adaptedCharts (hL : hω.IsLagrangianEmbedding I' i)
    (hJ : form.Tames (J OnePoint.infty)) (x : N)
    (hconv : ∀ z ∈ (extChartAt I (i x)).target,
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart (i x)) ((J OnePoint.infty).inChart (i x))
        (𝓝 OnePoint.infty) z) :
    ∃ (ψ : OnePoint ℕ → PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates (finrank ℝ F))
        M (BoundaryCoordinates (finrank ℝ F)) 3) (S : Set E) (T : Set _),
      IsOpen S ∧ extChartAt I (i x) (i x) ∈ S ∧ S ⊆ (extChartAt I (i x)).target ∧
      IsOpen T ∧ ψ OnePoint.infty (i x) ∈ T ∧
      (∀ᶠ p in 𝓝 OnePoint.infty, i x ∈ (ψ p).source ∧
        (ψ p).source ⊆ (extChartAt I (i x)).source ∧ ψ p (i x) = ψ OnePoint.infty (i x) ∧
        T ⊆ (ψ p).target ∧ MapsTo (extChartAt I (i x)).symm S (ψ p).source ∧
        (ψ p).toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane (finrank ℝ F)) ∧
        ∀ z ∈ (ψ p).target ∩ (boundaryPlane (finrank ℝ F) : Set _),
          (J p).chartPushforward (ψ p).toOpenPartialHomeomorph z =
            boundaryStandardComplex (finrank ℝ F)) ∧
      (∀ z ∈ T, TendstoContDiffAt ℝ 3 (fun p ↦ inExtendedChart (i x) (ψ p) : _ → _ → E)
        (inExtendedChart (i x) (ψ OnePoint.infty)) (𝓝 OnePoint.infty) z) ∧
      ∀ z ∈ S, TendstoContDiffAt ℝ 3
        (fun p ↦ (inExtendedChart (i x) (ψ p)).symm : _ → E → _)
        (inExtendedChart (i x) (ψ OnePoint.infty)).symm (𝓝 OnePoint.infty) z := by
  classical
  let : Nonempty N := ⟨x⟩
  let J' (p : OnePoint ℕ) := (J p).toContMDiff 3
  have hTR : IsTotallyRealEmbedding I' I ∞ (J' OnePoint.infty).almostComplexStructureAt i :=
    hL.isTotallyRealEmbedding_of_tames fun y v hv ↦ by
      simpa only [SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply,
        ContMDiffAlmostComplexStructure.almostComplexStructureAt_apply, J',
        SmoothAlmostComplexStructure.toContMDiff_apply] using
        (SmoothTwoForm.tames_iff.mp hJ) (i y) v hv
  let χ := extChartAt I (i x)
  have hc : ∀ᶠ y in 𝓝 x,
      TendstoContDiffAt ℝ 3 (fun p ↦ (J' p).inChart (i x)) ((J' OnePoint.infty).inChart (i x))
        (𝓝 OnePoint.infty) (χ (i y)) := by
    have hm := ((hL.isImmersion.contMDiff.continuous.tendsto x) :
      Tendsto i (𝓝 x) (𝓝 (i x))) ((isOpen_extChartAt_source (I := I) (i x)).mem_nhds
        (mem_extChartAt_source (i x)))
    filter_upwards [hm] with y hy
    simpa only [J', SmoothAlmostComplexStructure.toContMDiff_inChart] using
      hconv _ (χ.map_source hy)
  obtain ⟨θ₀, θ, T₀, S, -, -, had₀, hev, hT₀, hθT, -, ha, hS, hxS, hSχ, -, hb⟩ :=
    hTR.exists_adaptedChart_family (ℓ := 3) (by decide) (by norm_num) x hc
  let θ' (p : OnePoint ℕ) : PartialDiffeomorph I 𝓘(ℝ, F × F) M (F × F) 3 :=
    if h : IsAdaptedChart (J' p) (range i) (θ p) then
      { θ p with contMDiffOn_toFun := h.contMDiffOn, contMDiffOn_invFun := h.contMDiffOn_symm }
    else
      { θ₀ with contMDiffOn_toFun := had₀.contMDiffOn, contMDiffOn_invFun := had₀.contMDiffOn_symm }
  have hpθ : ∀ᶠ p in 𝓝 OnePoint.infty, (θ' p).toOpenPartialHomeomorph = θ p := by
    filter_upwards [hev] with p hp
    dsimp only [θ']
    rw [dite_eq_left hp.2.2.1]
    exact OpenPartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
  let n := finrank ℝ F
  let b : F ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n, finrank_euclideanSpace])
  let A : (F × F) ≃L[ℝ] BoundaryCoordinates n :=
    (b.prodCongr b).trans (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm
  let ψ p := (θ' p).trans A.toPartialDiffeomorph
  let T := A.symm ⁻¹' T₀
  have hAs p : (ψ p).source = (θ' p).source := by
    simp [ψ, ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  have hAt p : (ψ p).target = A.symm ⁻¹' (θ' p).target := by
    simp [ψ, ContinuousLinearEquiv.toPartialDiffeomorph_toPartialEquiv]
  have hAf p : ⇑(ψ p) = A ∘ θ' p := by
    rw [show ψ p = _ from rfl, PartialDiffeomorph.coe_trans]
    exact congrArg (fun g : F × F → BoundaryCoordinates n ↦ g ∘ θ' p)
      (congrArg (fun e : PartialEquiv (F × F) (BoundaryCoordinates n) ↦ ⇑e)
        A.toPartialDiffeomorph_toPartialEquiv)
  have hAb p : ⇑(ψ p).symm = (θ' p).symm ∘ A.symm := by
    rw [show ψ p = _ from rfl, PartialDiffeomorph.coe_trans_symm]
    exact congrArg (fun g : BoundaryCoordinates n → F × F ↦ (θ' p).symm ∘ g)
      (congrArg (fun e : PartialEquiv (F × F) (BoundaryCoordinates n) ↦ ⇑e.symm)
        A.toPartialDiffeomorph_toPartialEquiv)
  have hplane (v : F × F) : A v ∈ boundaryPlane n ↔ v.2 = 0 := by
    rw [mem_boundaryPlane]
    exact b.map_eq_zero_iff
  have hstd (v : F × F) :
      A (-v.2, v.1) = boundaryStandardComplex n (A v) := by
    apply (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).injective
    simp [A, boundaryStandardComplex_ofLp]
  have hψ : ∀ᶠ p in 𝓝 OnePoint.infty, i x ∈ (ψ p).source ∧
        (ψ p).source ⊆ χ.source ∧ ψ p (i x) = A (θ₀ (i x)) ∧ T ⊆ (ψ p).target ∧
        MapsTo χ.symm S (ψ p).source ∧
        (ψ p).toOpenPartialHomeomorph.IsImage (range i) (boundaryPlane n) ∧
        ∀ z ∈ (ψ p).target ∩ (boundaryPlane n : Set _),
          (J p).chartPushforward (ψ p).toOpenPartialHomeomorph z =
            boundaryStandardComplex n := by
    filter_upwards [hev, hpθ] with p hp he
    have hs : (ψ p).source = (θ p).source :=
      (hAs p).trans (congrArg (fun g : OpenPartialHomeomorph M (F × F) ↦ g.source) he)
    have ht : (ψ p).target = A.symm ⁻¹' (θ p).target :=
      (hAt p).trans (congrArg (fun g : OpenPartialHomeomorph M (F × F) ↦ A.symm ⁻¹' g.target) he)
    have hf : ⇑(ψ p) = A ∘ θ p := hAf p |>.trans (by rw [← he]; rfl)
    have had := hp.2.2.1
    refine ⟨hs ▸ hp.1, hs ▸ hp.2.1, by rw [hf, Function.comp_apply, hp.2.2.2.1],
      ht ▸ preimage_mono hp.2.2.2.2.1, hs ▸ hp.2.2.2.2.2, ?_, ?_⟩
    · intro m hm
      change ψ p m ∈ boundaryPlane n ↔ m ∈ range i
      rw [hf, Function.comp_apply, hplane]
      exact had.isImage (hs ▸ hm)
    · rintro z ⟨hz, hzL⟩
      change z ∈ boundaryPlane n at hzL
      have hL' : (A.symm z).2 = 0 := (hplane (A.symm z)).mp (by
        rwa [A.apply_symm_apply])
      let m := (ψ p).symm z
      have hm : m ∈ (ψ p).source := (ψ p).map_target hz
      have hmθ : m ∈ (θ p).source := hs ▸ hm
      have hmL : m ∈ range i := (had.isImage hmθ).1 (by
        change (θ p m).2 = 0
        have h : A (θ p m) = z := (congrFun hf m).symm.trans ((ψ p).right_inv hz)
        simpa only [← A.eq_symm_apply.mpr h] using hL')
      have hAd : MDifferentiableAt 𝓘(ℝ, F × F) 𝓘(ℝ, BoundaryCoordinates n) A (θ p m) :=
        A.toContinuousLinearMap.differentiableAt.mdifferentiableAt
      have hθd := ((had.contMDiffOn m hmθ).contMDiffAt
        ((θ p).open_source.mem_nhds hmθ)).mdifferentiableAt (by norm_num : (3 : ℕ∞ω) ≠ 0)
      have hD : mfderiv I 𝓘(ℝ, BoundaryCoordinates n) (ψ p) m =
          A.toContinuousLinearMap.comp (mfderiv I 𝓘(ℝ, F × F) (θ p) m) := by
        rw [hf, mfderiv_comp m hAd hθd, mfderiv_eq_fderiv, A.fderiv]
        rfl
      ext v
      rw [← SmoothAlmostComplexStructure.toContMDiff_chartPushforward (n := 3),
        ContMDiffAlmostComplexStructure.chartPushforward_apply]
      let w := mfderiv 𝓘(ℝ, BoundaryCoordinates n) I (ψ p).symm z v
      have hw : mfderiv I 𝓘(ℝ, BoundaryCoordinates n) (ψ p) m w = v :=
        (ψ p).mfderiv_apply_mfderiv_symm_apply (by norm_num) hz v
      change mfderiv I 𝓘(ℝ, BoundaryCoordinates n) (ψ p) m (J' p m w) =
        boundaryStandardComplex n v
      rw [← hw, hD]
      have h := DFunLike.congr_fun (had.mfderiv_comp_toEndomorphism m ⟨hmθ, hmL⟩) w
      change mfderiv I 𝓘(ℝ, F × F) (θ p) m (J' p m w) =
        (-(mfderiv I 𝓘(ℝ, F × F) (θ p) m w).2, (mfderiv I 𝓘(ℝ, F × F) (θ p) m w).1) at h
      exact (congrArg A h).trans (hstd _)
  refine ⟨ψ, S, T, hS, hxS, hSχ, hT₀.preimage A.symm.continuous, ?_, ?_, ?_, ?_⟩
  · rw [hψ.self_of_nhds.2.2.1]
    simpa [T] using hθT
  · exact hψ.mono fun p hp ↦
      ⟨hp.1, hp.2.1, hp.2.2.1.trans hψ.self_of_nhds.2.2.1.symm, hp.2.2.2⟩
  · intro z hz
    have h := tendstoContDiffAt_comp_linearEquiv A.symm (ha (A.symm z) hz)
    have hT : IsOpen T := hT₀.preimage A.symm.continuous
    refine h.congr_of_eqOn (hT.mem_nhds hz) ?_ ?_
    · filter_upwards [hpθ] with p hp q _
      rw [inExtendedChart_apply, Function.comp_apply, hAb]
      change χ ((θ p).symm (A.symm q)) = χ ((θ' p).symm (A.symm q))
      rw [← hp]
      rfl
    · intro q hq
      rw [inExtendedChart_apply, Function.comp_apply, hAb]
      have hq' := tendstoContDiffAt_nhds_eq (ha (A.symm q) hq)
      rw [← hq', ← hpθ.self_of_nhds]
      rfl
  · intro z hz
    have h := tendstoContDiffAt_linearEquiv_comp A (hb z hz)
    refine h.congr_of_eqOn (hS.mem_nhds hz) ?_ ?_
    · filter_upwards [hpθ] with p hp q _
      rw [inExtendedChart_symm_apply, Function.comp_apply, hAf]
      change A (θ p (χ.symm q)) = A (θ' p (χ.symm q))
      rw [← hp]
      rfl
    · intro q hq
      rw [inExtendedChart_symm_apply, Function.comp_apply, hAf]
      have hq' := tendstoContDiffAt_nhds_eq (hb q hq)
      rw [← hq', ← hpθ.self_of_nhds]
      rfl

end Adapted

end Windows

section MeanValue

variable {E H M V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M}
  {e : M → W}

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ V] in
private theorem chart_transport (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (J₀ : SmoothAlmostComplexStructure I M) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S)
    (hmap : MapsTo u S ψ.source)
    (hCR : ∀ z ∈ S, mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I =
      J₀ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))) :
    let g := ψ ∘ u
    let A := J₀.chartPushforward ψ.toOpenPartialHomeomorph
    ContDiffOn ℝ 3 g S ∧ ∀ z ∈ S,
      let D := fderivWithin ℝ g S z
      D Complex.I = A (g z) (D 1) ∧
      boundaryAreaDensity form u S z = chartBilinearForm form ψ (g z) (D 1) (A (g z) (D 1)) := by
  let g := ψ ∘ u
  have hg := contMDiffOn_iff_contDiffOn.mp (ψ.contMDiffOn.comp hu hmap)
  refine ⟨hg, fun z hz ↦ ?_⟩
  have hx := hmap hz
  have hψ := ψ.mdifferentiableAt (by norm_num) hx
  have hψs := ψ.symm.mdifferentiableAt (by norm_num) (ψ.map_source hx)
  have hchain := mfderivWithin_comp (u := univ) z hψ.mdifferentiableWithinAt
    (hu.mdifferentiableOn (by norm_num) z hz) (mapsTo_univ _ _) (hS.uniqueMDiffOn z hz)
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin] at hchain
  have hd (v : ℂ) : fderivWithin ℝ g S z v =
      mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z v) :=
    DFunLike.congr_fun hchain (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  have hinter := (J₀.toContMDiff 3).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph
    hx hψ hψs
  have h (v : TangentSpace I (u z)) : mfderiv I 𝓘(ℝ, V) ψ (u z) (J₀ (u z) v) =
      J₀.chartPushforward ψ.toOpenPartialHomeomorph (g z) (mfderiv I 𝓘(ℝ, V) ψ (u z) v) := by
    simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
      SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
      PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hinter
    exact congrArg (fun L : TangentSpace I (u z) →L[ℝ]
      TangentSpace 𝓘(ℝ, V) (ψ (u z)) ↦ (L v : V)) hinter
  have hcr : fderivWithin ℝ g S z Complex.I =
      J₀.chartPushforward ψ.toOpenPartialHomeomorph (g z) (fderivWithin ℝ g S z 1) := by
    rw [hd Complex.I, hd 1, hCR z hz]
    exact h _
  refine ⟨hcr, ?_⟩
  rw [← hcr, chartBilinearForm_apply, hd 1, hd Complex.I, boundaryAreaDensity]
  have hl := ψ.mfderiv_symm_apply_mfderiv_apply (by norm_num) hx
  change _ = form.eval₂ (ψ.symm (ψ (u z)))
    (mfderiv 𝓘(ℝ, V) I ψ.symm (ψ (u z))
      (mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))))
    (mfderiv 𝓘(ℝ, V) I ψ.symm (ψ (u z))
      (mfderiv I 𝓘(ℝ, V) ψ (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I)))
  rw [hl, hl]
  exact congrArg (fun m : M ↦ form.eval₂ m
    (mfderivWithin 𝓘(ℝ, ℂ) I u S z (1 : ℂ))
    (mfderivWithin 𝓘(ℝ, ℂ) I u S z Complex.I)) (ψ.left_inv hx).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ V] [IsManifold I ∞ M] in
private theorem embedding_fderivWithin_le {ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3}
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) {u : ℂ → M} {S : Set ℂ}
    (hS : UniqueDiffOn ℝ S) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u S)
    (hm : MapsTo u S ψ.source) {z : ℂ} (hz : z ∈ S) {A : ℝ}
    (hA : ‖fderiv ℝ (e ∘ ψ.symm) (ψ (u z))‖ ≤ A) :
    ‖fderivWithin ℝ (e ∘ u) S z‖ ≤ A * ‖fderivWithin ℝ (ψ ∘ u) S z‖ := by
  have hd := (contMDiffOn_iff_contDiffOn.mp (ψ.contMDiffOn.comp hu hm)
    z hz).differentiableWithinAt (by norm_num)
  have he' : ContDiffOn ℝ 3 (e ∘ ψ.symm) ψ.target :=
    contMDiffOn_iff_contDiffOn.mp ((he.of_le (by simp)).comp_contMDiffOn ψ.symm.contMDiffOn)
  have hh := (he'.contDiffAt (ψ.open_target.mem_nhds (ψ.map_source (hm hz)))).differentiableAt
    (by norm_num)
  have hEq : EqOn ((e ∘ ψ.symm) ∘ (ψ ∘ u)) (e ∘ u) S :=
    fun w hw ↦ congrArg e (ψ.left_inv (hm hw))
  rw [← fderivWithin_congr hEq (hEq hz), fderivWithin_comp z hh.differentiableWithinAt hd
    (mapsTo_univ _ _) (hS z hz), fderivWithin_univ]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ V] in
private theorem chart_tames (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    {J₀ : SmoothAlmostComplexStructure I M} (htame : form.Tames J₀)
    {z : V} (hz : z ∈ ψ.target) {v : V} (hv : v ≠ 0) :
    0 < chartBilinearForm form ψ z v (J₀.chartPushforward ψ.toOpenPartialHomeomorph z v) := by
  have hx := ψ.map_target hz
  have hv' : mfderiv 𝓘(ℝ, V) I ψ.symm z v ≠ 0 := by
    intro h
    have hd : (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm z) (mfderiv 𝓘(ℝ, V) I ψ.symm z v) : V) = v :=
      ψ.mfderiv_apply_mfderiv_symm_apply (by norm_num) hz v
    rw [h, map_zero] at hd
    exact hv hd.symm
  rw [chartBilinearForm_apply, ← J₀.toContMDiff_chartPushforward 3,
    ContMDiffAlmostComplexStructure.chartPushforward_apply]
  have hleft (w : TangentSpace I (ψ.symm z)) :
      mfderiv 𝓘(ℝ, V) I ψ.symm z (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm z) w) = w := by
    have hl : mfderiv 𝓘(ℝ, V) I ψ.symm (ψ (ψ.symm z))
        (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm z) w) = w :=
      ψ.mfderiv_symm_apply_mfderiv_apply (by norm_num) hx w
    have hright : ψ (ψ.symm z) = z := ψ.right_inv hz
    rwa [hright] at hl
  let w := mfderiv 𝓘(ℝ, V) I ψ.symm z v
  change 0 < form.eval₂ (ψ.symm z) w (mfderiv 𝓘(ℝ, V) I ψ.symm z
    (mfderiv I 𝓘(ℝ, V) ψ (ψ.symm z) ((J₀.toContMDiff 3) (ψ.symm z) w)))
  rw [hleft, SmoothAlmostComplexStructure.toContMDiff_apply]
  exact (SmoothTwoForm.tames_iff.mp htame) _ _ hv'

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ V] in
private theorem chart_squares (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (J₀ : SmoothAlmostComplexStructure I M) {z : V} (hz : z ∈ ψ.target) (v : V) :
    let A := J₀.chartPushforward ψ.toOpenPartialHomeomorph
    A z (A z v) = -v := by
  simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
    (J₀.toContMDiff 3).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
      hz (ψ.mdifferentiableAt (by norm_num) (ψ.map_target hz))
      (ψ.symm.mdifferentiableAt (by norm_num) hz) v

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
private theorem chart_reg (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    (J₀ : SmoothAlmostComplexStructure I M) :
    ContDiffOn ℝ 2 (J₀.chartPushforward ψ.toOpenPartialHomeomorph) ψ.target := by
  rw [← SmoothAlmostComplexStructure.toContMDiff_chartPushforward (n := 2)]
  exact (J₀.toContMDiff 2).contDiffOn_chartPushforward
    ψ.contMDiffOn ψ.symm.contMDiffOn (by norm_num)

omit [FiniteDimensional ℝ V] in
private theorem coordinate_jet_continuous {C : Set (OnePoint ℕ)} {K : Set V}
    {A : OnePoint ℕ → V → V →L[ℝ] V}
    (h : ∀ k ≤ 2, ContinuousOn (fun q ↦ iteratedFDeriv ℝ k (A q.1) q.2) (C ×ˢ K)) :
    ContinuousOn (uncurry A) (C ×ˢ K) ∧
    ContinuousOn (fun q : OnePoint ℕ × V ↦ fderiv ℝ (A q.1) q.2) (C ×ˢ K) := by
  constructor
  · change ContinuousOn (fun q : OnePoint ℕ × V ↦ A q.1 q.2) (C ×ˢ K)
    simpa only [Function.comp_def, iteratedFDeriv_zero_eq_comp,
      LinearIsometryEquiv.apply_symm_apply]
      using (continuousMultilinearCurryFin0 ℝ V (V →L[ℝ] V)).continuous.comp_continuousOn
        (h 0 (by decide))
  · simpa only [Function.comp_def, continuousMultilinearCurryFin1_iteratedFDeriv_one]
      using (continuousMultilinearCurryFin1 ℝ V (V →L[ℝ] V)).continuous.comp_continuousOn
        (h 1 (by decide))

omit [FiniteDimensional ℝ V] in
private theorem exists_jet_bound {C : Set (OnePoint ℕ)} {K : Set V}
    {A : OnePoint ℕ → V → V →L[ℝ] V} (hC : IsCompact C) (hK : IsCompact K)
    (h : ∀ k ≤ 2, ContinuousOn (fun q ↦ iteratedFDeriv ℝ k (A q.1) q.2) (C ×ˢ K)) :
    ∃ b > 0, (∀ q ∈ C ×ˢ K, ‖A q.1 q.2‖ ≤ b) ∧
      (∀ q ∈ C ×ˢ K, ‖fderiv ℝ (A q.1) q.2‖ ≤ b) ∧
      ∀ q ∈ C ×ˢ K, ‖iteratedFDeriv ℝ 2 (A q.1) q.2‖ ≤ b := by
  obtain ⟨h₀, h₁⟩ := coordinate_jet_continuous h
  obtain ⟨b₀, hb₀⟩ := (hC.prod hK).exists_bound_of_continuousOn h₀
  obtain ⟨b₁, hb₁⟩ := (hC.prod hK).exists_bound_of_continuousOn
    (f := fun q : OnePoint ℕ × V ↦ fderiv ℝ (A q.1) q.2) h₁
  obtain ⟨b₂, hb₂⟩ := (hC.prod hK).exists_bound_of_continuousOn (h 2 le_rfl)
  exact ⟨max 1 (max b₀ (max b₁ b₂)), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun q hq ↦ (hb₀ q hq).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun q hq ↦ (hb₁ q hq).trans ((le_max_left _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _))),
    fun q hq ↦ (hb₂ q hq).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans (le_max_right _ _)))⟩

omit [FiniteDimensional ℝ E] in
private theorem exists_interior_chart_estimate (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hJ : ∀ p, form.Tames (J p))
    (ψ : OnePoint ℕ → PartialDiffeomorph I 𝓘(ℝ, V) M V 3)
    {C : Set (OnePoint ℕ)} {K : Set V} {U : Set M} (hC : IsCompact C) (hK : IsCompact K)
    (ht : ∀ p ∈ C, K ⊆ (ψ p).target) (hs : ∀ p ∈ C, U ⊆ (ψ p).source)
    (hm : ∀ p ∈ C, MapsTo (ψ p) U K)
    (hdata : let A p := (J p).chartPushforward (ψ p).toOpenPartialHomeomorph
      (∀ k ≤ 2, ContinuousOn (fun q ↦ iteratedFDeriv ℝ k (A q.1) q.2) (C ×ˢ K)) ∧
        ContinuousOn (fun q ↦ chartBilinearForm form (ψ q.1) q.2) (C ×ˢ K) ∧
        ContinuousOn (fun q ↦ fderiv ℝ (e ∘ (ψ q.1).symm) q.2) (C ×ˢ K)) :
    ∃ δ > 0, ∃ B > 0, ∀ ⦃p u z r R⦄, p ∈ C → 0 < r → r < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z R) → MapsTo u (ball z R) U →
      (∀ w ∈ ball z R, mfderiv 𝓘(ℝ, ℂ) I u w Complex.I =
        J p (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ))) →
      IntegrableOn (boundaryAreaDensity form u univ) (ball z r) →
      (∫ w in ball z r, boundaryAreaDensity form u univ w) < δ →
      r ^ 2 * ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤
        B * ∫ w in ball z r, boundaryAreaDensity form u univ w := by
  let A p := (J p).chartPushforward (ψ p).toOpenPartialHomeomorph
  let σ (q : OnePoint ℕ × V) := chartBilinearForm form (ψ q.1) q.2
  obtain ⟨hA₀, _⟩ := coordinate_jet_continuous (C := C) (K := K) (A := A) hdata.1
  obtain ⟨c, hc, hcoerce⟩ := (hC.prod hK).exists_pos_forall_mul_norm_sq_le
    (b := fun q ↦ ((ContinuousLinearMap.compL ℝ V V ℝ).flip (uncurry A q)).comp (σ q))
    (((ContinuousLinearMap.compL ℝ V V ℝ).flip.continuous.comp_continuousOn hA₀).clm_comp hdata.2.1)
    (fun q hq v hv ↦ chart_tames (ψ q.1) (hJ q.1) (ht _ hq.1 hq.2) hv)
  obtain ⟨b, hb, hb₀, hb₁, hb₂⟩ := exists_jet_bound (A := A) hC hK hdata.1
  obtain ⟨m, hm'⟩ := (hC.prod hK).exists_bound_of_continuousOn hdata.2.2
  let m' := 1 + |m|
  have hmp : 0 < m' := by dsimp [m']; positivity
  let a := 4 * b * b + 2 * b ^ 2 + 8 * b ^ 2 * b ^ 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let δ := c * (Real.pi / (8 * (a + 1)))
  let B := (m' * (1 + b)) ^ 2 * (8 / c / Real.pi)
  refine ⟨δ, by dsimp [δ]; positivity, B, by dsimp [B]; positivity, ?_⟩
  intro p u z r R hp hr hrR hu huU hCR hInt hsmall
  let g := ψ p ∘ u
  let E₀ := ∫ w in ball z r, boundaryAreaDensity form u univ w
  let Q := ∫ w in ball z r, ‖fderiv ℝ g w 1‖ ^ 2
  have hz : z ∈ ball z r := mem_ball_self hr
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR.le
  have hmaps := huU.mono_right (hs p hp)
  have hD (w : ℂ) (hw : w ∈ ball z R) :
      mfderivWithin 𝓘(ℝ, ℂ) I u (ball z R) w = mfderiv 𝓘(ℝ, ℂ) I u w :=
    mfderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)
  obtain ⟨hg, htr⟩ := chart_transport (form := form) (ψ p) (J p) isOpen_ball.uniqueDiffOn
    hu hmaps (fun w hw ↦ by rw [hD w hw]; exact hCR w hw)
  have htr' (w : ℂ) (hw : w ∈ ball z R) :
      fderiv ℝ g w Complex.I = A p (g w) (fderiv ℝ g w 1) ∧
      boundaryAreaDensity form u univ w = σ (p, g w) (fderiv ℝ g w 1)
        (A p (g w) (fderiv ℝ g w 1)) := by
    have h := htr w hw
    dsimp only at h
    rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds hw)] at h
    exact ⟨h.1, by simpa only [boundaryAreaDensity, hD w hw, mfderivWithin_univ] using h.2⟩
  have hK' (w : ℂ) (hw : w ∈ ball z r) : g w ∈ K := hm p hp (huU (hsub hw))
  have hcont := (hg.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).clm_apply
    (continuousOn_const (c := (1 : ℂ))) |>.mono (closedBall_subset_ball hrR)
  have hQint : IntegrableOn (fun w ↦ ‖fderiv ℝ g w 1‖ ^ 2) (ball z r) :=
    (hcont.norm.pow 2).integrableOn_compact (isCompact_closedBall _ _)
      |>.mono_set ball_subset_closedBall
  have hQ : c * Q ≤ E₀ := by
    rw [show Q = _ from rfl, ← integral_const_mul]
    exact setIntegral_mono_on (hQint.const_mul c) hInt measurableSet_ball fun w hw ↦ by
      rw [(htr' w (hsub hw)).2]
      exact hcoerce (p, g w) ⟨hp, hK' w hw⟩ (fderiv ℝ g w 1)
  have hQn : 0 ≤ Q := by positivity
  have hsmallQ : Q < Real.pi / (8 * (a + 1)) :=
    lt_of_mul_lt_mul_left (hQ.trans_lt hsmall) hc.le
  have htest : 8 * a * Q < Real.pi := by
    have h := (lt_div_iff₀ (by positivity : 0 < 8 * (a + 1))).mp hsmallQ
    linarith
  have hmean := pi_mul_sq_mul_norm_fderiv_one_sq_le_eight_mul_setIntegral_ball
    hr.le (hg.mono hsub) hcont (fun w hw ↦ (htr' w (hsub hw)).1)
    (fun w hw ↦ (chart_reg (ψ p) (J p)).contDiffAt
      ((ψ p).open_target.mem_nhds (ht p hp (hK' w hw))))
    (fun w hw ↦ chart_squares (ψ p) (J p) (ht p hp (hK' w hw)))
    (fun w hw ↦ hb₀ (p, g w) ⟨hp, hK' w hw⟩)
    (fun w hw ↦ hb₁ (p, g w) ⟨hp, hK' w hw⟩)
    (fun w hw ↦ hb₂ (p, g w) ⟨hp, hK' w hw⟩) htest
  have hsq : r ^ 2 * ‖fderiv ℝ g z 1‖ ^ 2 ≤ (8 / c / Real.pi) * E₀ := by
    have hq' : Q ≤ E₀ / c := (le_div_iff₀ hc).2 (by linarith only [hQ])
    calc
      _ = (Real.pi * r ^ 2 * ‖fderiv ℝ g z 1‖ ^ 2) / Real.pi := by field_simp
      _ ≤ (8 * Q) / Real.pi := div_le_div_of_nonneg_right hmean Real.pi_pos.le
      _ ≤ (8 * (E₀ / c)) / Real.pi := by gcongr
      _ = _ := by ring
  have hh := embedding_fderivWithin_le he isOpen_ball.uniqueDiffOn hu hmaps (hsub hz) (A := m')
    ((hm' (p, g z) ⟨hp, hK' z hz⟩).trans (by dsimp [m']; linarith [le_abs_self m]))
  rw [fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hsub hz)),
    fderivWithin_of_mem_nhds (isOpen_ball.mem_nhds (hsub hz))] at hh
  have hop := (fderiv ℝ g z).norm_le_of_apply_I_eq (htr' z (hsub hz)).1
    (hb₀ (p, g z) ⟨hp, hK' z hz⟩) le_rfl
  have hfull : ‖fderiv ℝ (e ∘ u) z‖ ≤ m' * (1 + b) * ‖fderiv ℝ g z 1‖ := by
    simpa only [mul_assoc] using hh.trans (mul_le_mul_of_nonneg_left hop hmp.le)
  calc
    _ ≤ r ^ 2 * (m' * (1 + b) * ‖fderiv ℝ g z 1‖) ^ 2 := by gcongr
    _ = (m' * (1 + b)) ^ 2 * (r ^ 2 * ‖fderiv ℝ g z 1‖ ^ 2) := by ring
    _ ≤ B * E₀ := by
      simpa only [B, mul_assoc] using mul_le_mul_of_nonneg_left hsq (sq_nonneg _)

omit [FiniteDimensional ℝ E] in
private theorem exists_boundary_chart_estimate {n : ℕ} (he : ContMDiff I 𝓘(ℝ, W) ∞ e)
    (hJ : ∀ p, form.Tames (J p))
    (ψ : OnePoint ℕ → PartialDiffeomorph I 𝓘(ℝ, BoundaryCoordinates n)
      M (BoundaryCoordinates n) 3)
    {L U : Set M} {C : Set (OnePoint ℕ)} {K : Set (BoundaryCoordinates n)}
    (hC : IsCompact C) (hK : IsCompact K)
    (ht : ∀ p ∈ C, K ⊆ (ψ p).target) (hs : ∀ p ∈ C, U ⊆ (ψ p).source)
    (hm : ∀ p ∈ C, MapsTo (ψ p) U K)
    (hL : ∀ p ∈ C, (ψ p).toOpenPartialHomeomorph.IsImage L (boundaryPlane n))
    (hstd : ∀ p ∈ C, ∀ z ∈ (ψ p).target ∩ (boundaryPlane n : Set _),
      (J p).chartPushforward (ψ p).toOpenPartialHomeomorph z = boundaryStandardComplex n)
    (hdata : let A p := (J p).chartPushforward (ψ p).toOpenPartialHomeomorph
      (∀ k ≤ 2, ContinuousOn (fun q ↦ iteratedFDeriv ℝ k (A q.1) q.2) (C ×ˢ K)) ∧
        ContinuousOn (fun q ↦ chartBilinearForm form (ψ q.1) q.2) (C ×ˢ K) ∧
        ContinuousOn (fun q ↦ fderiv ℝ (e ∘ (ψ q.1).symm) q.2) (C ×ˢ K)) :
    ∃ δ > 0, ∃ B > 0, ∀ ⦃p u x z r R ρ⦄, p ∈ C →
      x.im = 0 → 0 ≤ z.im → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball x R) →
      MapsTo u (boundaryHalfPlane ∩ ball x R) U →
      (∀ w ∈ boundaryHalfPlane ∩ ball x R,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
          J p (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w ∈ ball x r, w.im = 0 → u w ∈ L) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) (boundaryHalfPlane ∩ ball x r) →
      (∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w) < δ →
      ρ ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        B * ∫ w in boundaryHalfPlane ∩ ball x r,
          boundaryAreaDensity form u boundaryHalfPlane w := by
  let A p := (J p).chartPushforward (ψ p).toOpenPartialHomeomorph
  let σ (q : OnePoint ℕ × BoundaryCoordinates n) := chartBilinearForm form (ψ q.1) q.2
  obtain ⟨hA₀, hA₁⟩ := coordinate_jet_continuous (C := C) (K := K) (A := A) hdata.1
  obtain ⟨δ, hδ, B, hB, hmv⟩ := exists_uniform_boundary_meanValue_of_compact_family
    (A := A) (σ := σ) (W := fun p ↦ (ψ p).target) (L := boundaryPlane n)
    hC hK (fun p _ ↦ (ψ p).open_target) ht (fun p _ ↦ chart_reg (ψ p) (J p))
    hA₀ hA₁ (hdata.1 2 le_rfl) hdata.2.1
    (fun q hq v hv ↦ chart_tames (ψ q.1) (hJ q.1) (ht _ hq.1 hq.2) hv)
    (fun p hp z hz ↦ chart_squares (ψ p) (J p) (ht p hp hz))
    (fun p hp z hz v hv w hw ↦ by
      change ⟪v, A p z w⟫_ℝ = 0
      rw [show A p z = _ from hstd p hp z ⟨hz.2, hz.1⟩]
      exact inner_boundaryStandardComplex hv hw)
  obtain ⟨m, hbound⟩ := (hC.prod hK).exists_bound_of_continuousOn hdata.2.2
  let m' := 1 + |m|
  have hm' : 0 < m' := by dsimp [m']; positivity
  let B' := m' ^ 2 * B / Real.pi
  refine ⟨δ, hδ, B', by dsimp [B']; positivity, ?_⟩
  intro p u x z r R ρ hp hx hz hρ hrR hballs hu huU hCR huL hInt hsmall
  let T := boundaryHalfPlane ∩ ball x R
  let S := boundaryHalfPlane ∩ ball x r
  let g := ψ p ∘ u
  let D y := fderivWithin ℝ g boundaryHalfPlane y
  let E₀ := ∫ w in S, boundaryAreaDensity form u boundaryHalfPlane w
  have hsub : S ⊆ T := inter_subset_inter_right _ (ball_subset_ball hrR.le)
  have hT : UniqueDiffOn ℝ T := (uniqueDiffOn_setOfPred_le_im 0).inter isOpen_ball
  have hmaps := huU.mono_right (hs p hp)
  have hD (w : ℂ) (hw : w ∈ T) :
      mfderivWithin 𝓘(ℝ, ℂ) I u T w = mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w :=
    mfderivWithin_inter (isOpen_ball.mem_nhds hw.2)
  obtain ⟨hg, htr⟩ := chart_transport (form := form) (ψ p) (J p) hT hu hmaps
    (fun w hw ↦ by rw [hD w hw]; exact hCR w hw)
  have htr' (w : ℂ) (hw : w ∈ T) :
      D w Complex.I = A p (g w) (D w 1) ∧
      boundaryAreaDensity form u boundaryHalfPlane w = σ (p, g w) (D w 1) (A p (g w) (D w 1)) := by
    have h := htr w hw
    dsimp only at h
    rw [fderivWithin_inter (isOpen_ball.mem_nhds hw.2)] at h
    exact ⟨h.1, by simpa only [boundaryAreaDensity, hD w hw] using h.2⟩
  have hmeas : MeasurableSet S :=
    (isClosed_le continuous_const Complex.continuous_im).measurableSet.inter measurableSet_ball
  have heq := fun w hw ↦ (htr' w (hsub hw)).2
  have hE : (∫ w in S, σ (p, g w) (D w 1) (A p (g w) (D w 1))) = E₀ :=
    (setIntegral_congr_fun hmeas heq).symm
  have hK' : MapsTo g S K := fun w hw ↦ hm p hp (huU (hsub hw))
  have hloc := hmv hp hx hz hρ hrR hballs hg (fun w hw ↦ (htr' w (hsub hw)).1)
    (fun w hw hwi ↦ (hL p hp (hmaps (hsub ⟨hwi.ge, hw⟩))).mpr (huL w hw hwi)) hK'
    (hInt.congr_fun heq hmeas) (hE.symm ▸ hsmall)
  rw [hE] at hloc
  have hzS : z ∈ S := ⟨hz, hballs (mem_ball_self hρ)⟩
  have hh := embedding_fderivWithin_le he hT hu hmaps (hsub hzS) (A := m')
    ((hbound (p, g z) ⟨hp, hK' hzS⟩).trans (by dsimp [m']; linarith [le_abs_self m]))
  rw [fderivWithin_inter (isOpen_ball.mem_nhds (hsub hzS).2),
    fderivWithin_inter (isOpen_ball.mem_nhds (hsub hzS).2)] at hh
  calc
    _ ≤ ρ ^ 2 * (m' * ‖D z‖) ^ 2 := by gcongr
    _ = m' ^ 2 * (Real.pi * ρ ^ 2 * ‖D z‖ ^ 2) / Real.pi := by field_simp
    _ ≤ m' ^ 2 * (B * E₀) / Real.pi := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hloc (sq_nonneg _)) Real.pi_pos.le
    _ = B' * E₀ := by dsimp [B']; ring

end MeanValue

section Manifold

variable {E H M W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} {J : OnePoint ℕ → SmoothAlmostComplexStructure I M} {e : M → W}

/-- Near each target point, the ambient interior mean-value estimate has one chart window
and one pair of constants for all sufficiently late members of a converging tame family. -/
theorem exists_eventually_uniform_interior_area_estimate
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hJ : ∀ p, form.Tames (J p)) (x : M)
    (hconv : ∀ z ∈ (extChartAt I x).target,
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart x) ((J OnePoint.infty).inChart x)
        (𝓝 OnePoint.infty) z) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ δ > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      ∀ ⦃u z r R⦄, 0 < r → r < R →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (ball z R) → MapsTo u (ball z R) U →
      (∀ w ∈ ball z R, mfderiv 𝓘(ℝ, ℂ) I u w Complex.I =
        J p (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (1 : ℂ))) →
      IntegrableOn (boundaryAreaDensity form u univ) (ball z r) →
      (∫ w in ball z r, boundaryAreaDensity form u univ w) < δ →
      r ^ 2 * ‖fderiv ℝ (e ∘ u) z‖ ^ 2 ≤
        B * ∫ w in ball z r, boundaryAreaDensity form u univ w := by
  let V := EuclideanSpace ℝ (Fin (finrank ℝ E))
  let L : E ≃L[ℝ] V := ContinuousLinearEquiv.ofFinrankEq (by simp [V, finrank_euclideanSpace])
  obtain ⟨ψ, S, T, hS, hxS, hSχ, hT, hxT, hx, ha, hb⟩ := exists_fixedCharts (I := I) x L
  obtain ⟨U, K, C, T', hU, hxU, hK, hKT, hT', hTT, hC, hCn, hpatch, hjets⟩ :=
    exists_chartWindow x ψ hS hxS hSχ hT hxT hx ha hb hconv
  obtain ⟨hA, hσ, hE⟩ := continuousOn_chart_data form he x ψ J hT' (mem_of_mem_nhds hCn) hCn
    (fun p hp ↦ (hpatch p hp).2.2) (fun z hz ↦ ha z (hTT hz)) hjets
  have hsub : C ×ˢ K ⊆ C ×ˢ T' := prod_mono subset_rfl hKT
  obtain ⟨δ, hδ, B, hB, hmv⟩ := exists_interior_chart_estimate he hJ ψ hC hK
    (fun p hp z hz ↦ ((hpatch p hp).2.2 (hKT hz)).1) (fun p hp ↦ (hpatch p hp).2.1)
    (fun p hp ↦ (hpatch p hp).1)
    ⟨fun k hk ↦ (hA k hk).mono hsub, hσ.mono hsub, hE.mono hsub⟩
  refine ⟨U, hU, hxU, δ, hδ, B, hB, Filter.Eventually.mono hCn ?_⟩
  exact fun p hp u z r R ↦ @hmv p u z r R hp

variable {F H' N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {hω : form.IsNondegenerate} {i : N → M}

/-- Near each point of the embedded Lagrangian, the ambient half-disc mean-value estimate
has one target neighborhood and one pair of constants for a converging tame family. -/
theorem exists_eventually_uniform_boundary_area_estimate
    (he : ContMDiff I 𝓘(ℝ, W) ∞ e) (hJ : ∀ p, form.Tames (J p))
    (hL : hω.IsLagrangianEmbedding I' i) (y : N)
    (hconv : ∀ z ∈ (extChartAt I (i y)).target,
      TendstoContDiffAt ℝ 3 (fun p ↦ (J p).inChart (i y)) ((J OnePoint.infty).inChart (i y))
        (𝓝 OnePoint.infty) z) :
    ∃ U : Set M, IsOpen U ∧ i y ∈ U ∧ ∃ δ > 0, ∃ B > 0, ∀ᶠ p in 𝓝 OnePoint.infty,
      ∀ ⦃u x z r R ρ⦄, x.im = 0 → 0 ≤ z.im → 0 < ρ → r < R → ball z ρ ⊆ ball x r →
      ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ ball x R) →
      MapsTo u (boundaryHalfPlane ∩ ball x R) U →
      (∀ w ∈ boundaryHalfPlane ∩ ball x R,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w Complex.I =
          J p (u w) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane w (1 : ℂ))) →
      (∀ w ∈ ball x r, w.im = 0 → u w ∈ range i) →
      IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane) (boundaryHalfPlane ∩ ball x r) →
      (∫ w in boundaryHalfPlane ∩ ball x r, boundaryAreaDensity form u boundaryHalfPlane w) < δ →
      ρ ^ 2 * ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        B * ∫ w in boundaryHalfPlane ∩ ball x r,
          boundaryAreaDensity form u boundaryHalfPlane w := by
  obtain ⟨ψ, S, T, hS, hyS, hSχ, hT, hyT, hy, ha, hb⟩ :=
    exists_adaptedCharts hL (hJ OnePoint.infty) y hconv
  obtain ⟨U, K, C, T', hU, hyU, hK, hKT, hT', hTT, hC, hCn, hpatch, hjets⟩ :=
    exists_chartWindow (i y) ψ hS hyS hSχ hT hyT
      (hy.mono fun _ hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1⟩) ha hb hconv
  let C' := C ∩ {p | (ψ p).toOpenPartialHomeomorph.IsImage (range i)
    (boundaryPlane (finrank ℝ F)) ∧
    ∀ z ∈ (ψ p).target ∩ (boundaryPlane (finrank ℝ F) : Set _),
      (J p).chartPushforward (ψ p).toOpenPartialHomeomorph z =
        boundaryStandardComplex (finrank ℝ F)}
  have hC'n : C' ∈ 𝓝 OnePoint.infty := inter_mem hCn (hy.mono fun _ hp ↦ hp.2.2.2.2.2)
  have hC' := isCompact_onePoint_of_mem_infty (mem_of_mem_nhds hC'n)
  obtain ⟨hA, hσ, hE⟩ := continuousOn_chart_data form he (i y) ψ J hT'
    (mem_of_mem_nhds hC'n) hC'n (fun p hp ↦ (hpatch p hp.1).2.2)
    (fun z hz ↦ ha z (hTT hz)) hjets
  have hsub : C' ×ˢ K ⊆ C' ×ˢ T' := prod_mono subset_rfl hKT
  obtain ⟨δ, hδ, B, hB, hmv⟩ := exists_boundary_chart_estimate he hJ ψ hC' hK
    (fun p hp z hz ↦ ((hpatch p hp.1).2.2 (hKT hz)).1) (fun p hp ↦ (hpatch p hp.1).2.1)
    (fun p hp ↦ (hpatch p hp.1).1) (fun p hp ↦ hp.2.1) (fun p hp ↦ hp.2.2)
    ⟨fun k hk ↦ (hA k hk).mono hsub, hσ.mono hsub, hE.mono hsub⟩
  refine ⟨U, hU, hyU, δ, hδ, B, hB, Filter.Eventually.mono hC'n ?_⟩
  exact fun p hp u x z r R ρ ↦ @hmv p u x z r R ρ hp

end Manifold

end JainFirst
