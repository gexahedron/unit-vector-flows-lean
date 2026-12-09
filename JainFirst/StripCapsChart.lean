module

public import JainFirst.StripCapsRadial
import all JainFirst.StripCapsRadial
public import JainFirst.StripRelativeClassSmooth
import all JainFirst.StripRelativeClassSmooth
public import JainFirst.LagrangianBoundaryEnergy
import all JainFirst.StripEndEnergy
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import Mathlib.Geometry.Manifold.SmoothEmbedding

/-!
# Smooth caps in simultaneous boundary charts

A sufficiently small slice in a chart centred at an intersection point contracts radially
inside that chart. The two linear boundary planes ensure that both boundary curves remain on
their labels. Smoothness on the closed strip is enough: the transverse parameter is flattened
before contraction. The resulting caps are smooth on the whole plane, and their boundary
curves are smooth as curves into the boundary submanifolds.
-/

public noncomputable section

open Filter Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The coordinate curve of a vertical strip slice. -/
def stripCapSlice (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (u : ℝ × ℝ → M) (a : ℝ) (t : ℝ) : V := ψ (u (a, t))

/-- A radial cap read back in the original manifold. -/
def stripChartCap (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (u : ℝ × ℝ → M) (a : ℝ) (z : ℝ × ℝ) : M :=
  ψ.symm (stripCapRadial (stripCapSlice ψ u a) z)

/-- A strip smooth on the closed band gives a coordinate slice smooth on the closed interval. -/
theorem contDiffOn_stripCapSlice {k : ℕ∞} (hk : (k : ℕ∞ω) ≤ ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn P I k u S) (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source) :
    ContDiffOn ℝ k (stripCapSlice ψ u a) T := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) P k (fun t : ℝ ↦ (a, t)) :=
    (show ContDiff ℝ k (fun t : ℝ ↦ (a, t)) from
      contDiff_const.prodMk contDiff_id).contMDiff
  exact contMDiffOn_iff_contDiffOn.mp
    ((ψ.contMDiffOn.of_le hk).comp (hu.comp hline.contMDiffOn
      (fun _ ht ↦ ⟨mem_univ _, ht⟩)) hψ)

/-- A small coordinate slice has a globally smooth radial cap in the manifold. -/
theorem contMDiff_stripChartCap
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a r : ℝ}
    (hu : ContMDiffOn P I ∞ u S) (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source)
    (hball : Metric.ball (0 : V) r ⊆ ψ.target)
    (hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u a t‖ < r) :
    ContMDiff P I ∞ (stripChartCap ψ u a) := by
  have hv := contDiffOn_stripCapSlice le_rfl ψ hu hψ
  exact ψ.symm.contMDiffOn.comp_contMDiff (contDiff_stripCapRadial hv).contMDiff
    (fun z ↦ hball (stripCapRadial_mem_ball hsmall z))

/-- The centre side of a chart cap is the intersection point. -/
theorem stripChartCap_zero
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {x : M} (hx : x ∈ ψ.source)
    (hcentre : ψ x = 0) (u : ℝ × ℝ → M) (a t : ℝ) :
    stripChartCap ψ u a (0, t) = x := by
  change ψ.symm (stripCapRadial (stripCapSlice ψ u a) (0, t)) = x
  rw [stripCapRadial_zero, ← hcentre]
  exact ψ.left_inv hx

/-- The attaching side of a chart cap is the flattened strip slice. -/
theorem stripChartCap_one
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a : ℝ}
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source) (t : ℝ) :
    stripChartCap ψ u a (1, t) = u (a, Real.smoothTransition t) := by
  change ψ.symm (stripCapRadial (stripCapSlice ψ u a) (1, t)) = _
  rw [stripCapRadial_one]
  exact ψ.left_inv (hψ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

/-- After its attaching side, the radial cap is constant in the radial direction. -/
theorem stripChartCap_of_one_le
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a : ℝ}
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source) {r : ℝ} (hr : 1 ≤ r) (t : ℝ) :
    stripChartCap ψ u a (r, t) = u (a, Real.smoothTransition t) := by
  change ψ.symm (Real.smoothTransition r • ψ (u (a, Real.smoothTransition t))) = _
  rw [Real.smoothTransition.one_of_one_le hr, one_smul]
  exact ψ.left_inv (hψ _ ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)

/-- The bottom curve of a chart cap stays on its original boundary label. -/
theorem stripChartCap_bottom_mem
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a r : ℝ}
    {L : Set M} {Q : Submodule ℝ V}
    (hL : ψ.toOpenPartialHomeomorph.IsImage L Q)
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source) (hu₀ : u (a, 0) ∈ L)
    (hball : Metric.ball (0 : V) r ⊆ ψ.target)
    (hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u a t‖ < r) (s : ℝ) :
    stripChartCap ψ u a (s, 0) ∈ L := by
  apply (hL.symm_apply_mem_iff (hball (stripCapRadial_mem_ball hsmall (s, 0)))).mpr
  exact stripCapRadial_bottom_mem ((hL.apply_mem_iff (hψ 0 ⟨le_rfl, zero_le_one⟩)).mpr hu₀) s

/-- The top curve of a chart cap stays on its original boundary label. -/
theorem stripChartCap_top_mem
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a r : ℝ}
    {L : Set M} {Q : Submodule ℝ V}
    (hL : ψ.toOpenPartialHomeomorph.IsImage L Q)
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source) (hu₁ : u (a, 1) ∈ L)
    (hball : Metric.ball (0 : V) r ⊆ ψ.target)
    (hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u a t‖ < r) (s : ℝ) :
    stripChartCap ψ u a (s, 1) ∈ L := by
  apply (hL.symm_apply_mem_iff (hball (stripCapRadial_mem_ball hsmall (s, 1)))).mpr
  exact stripCapRadial_top_mem ((hL.apply_mem_iff (hψ 1 ⟨zero_le_one, le_rfl⟩)).mpr hu₁) s

section BoundaryCurves

variable {F H' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'}
  {L : Set M} [ChartedSpace H' L]

/-- Ambient smoothness of a curve with values in a smoothly embedded label implies intrinsic
smoothness. This supplies the smooth labelled side chains of a cap. -/
theorem contMDiff_stripCap_labelCurve
    (hL : IsSmoothEmbedding I' I ∞ (Subtype.val : L → M))
    {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ c) (hmem : ∀ s, c s ∈ L) :
    ContMDiff 𝓘(ℝ, ℝ) I' ∞ (fun s ↦ (⟨c s, hmem s⟩ : L)) := by
  exact (ContMDiff.iff_comp_isImmersion hL.isImmersion).mpr
    ⟨hc.continuous.subtype_mk hmem, hc⟩

end BoundaryCurves

/-- Differentiating a coordinate slice within the interval is the vertical derivative of
the coordinate strip within the closed band. -/
theorem derivWithin_stripCapSlice
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a t : ℝ}
    (hu : ContMDiffOn P I 1 u S) (ht : t ∈ T) (hψ : u (a, t) ∈ ψ.source) :
    derivWithin (stripCapSlice ψ u a) T t =
      fderivWithin ℝ (ψ ∘ u) S (a, t) (0, 1) := by
  have hg : DifferentiableWithinAt ℝ (ψ ∘ u) S (a, t) :=
    ((ψ.mdifferentiableAt (by simp) hψ).comp_mdifferentiableWithinAt (a, t)
      (hu.mdifferentiableOn one_ne_zero (a, t) ⟨mem_univ _, ht⟩)).differentiableWithinAt
  have hline : HasDerivAt (fun t : ℝ ↦ (a, t)) (0, 1) t :=
    (hasDerivAt_const t a).prodMk (hasDerivAt_id t)
  exact (hg.hasFDerivWithinAt.comp_hasDerivWithinAt t hline.hasDerivWithinAt
    (fun _ ht ↦ ⟨mem_univ _, ht⟩)).derivWithin (uniqueDiffOn_Icc_zero_one t ht)

/-- A C¹ bound on the coordinate strip bounds both the value and the derivative of its
boundary slice. -/
theorem stripCapSlice_c1_le
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℝ × ℝ → M} {a ε : ℝ}
    (hu : ContMDiffOn P I 1 u S) (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source)
    (hbound : ∀ t ∈ T,
      ‖ψ (u (a, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (a, t)‖ ≤ ε) :
    (∀ t ∈ T, ‖stripCapSlice ψ u a t‖ ≤ ε) ∧
      ∀ t ∈ T, ‖derivWithin (stripCapSlice ψ u a) T t‖ ≤ ε := by
  constructor
  · intro t ht
    exact (le_add_of_nonneg_right (norm_nonneg _)).trans (hbound t ht)
  · intro t ht
    rw [derivWithin_stripCapSlice ψ hu ht (hψ t ht)]
    calc
      _ ≤ ‖fderivWithin ℝ (ψ ∘ u) S (a, t)‖ * ‖((0, 1) : ℝ × ℝ)‖ :=
        (fderivWithin ℝ (ψ ∘ u) S (a, t)).le_opNorm _
      _ = ‖fderivWithin ℝ (ψ ∘ u) S (a, t)‖ := by simp
      _ ≤ ε := (le_add_of_nonneg_left (norm_nonneg _)).trans (hbound t ht)

section Area

variable [IsManifold I ∞ M]

/-- In simultaneous Darboux coordinates, a chart cap has exactly the area density of its
radial coordinate cap. -/
theorem planeAreaDensity_stripChartCap
    {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {u : ℝ × ℝ → M} {a r : ℝ} (hu : ContMDiffOn P I 1 u S)
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source)
    (hball : Metric.ball (0 : V) r ⊆ ψ.target)
    (hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u a t‖ < r) (z : ℝ × ℝ) :
    planeAreaDensity form.val (stripChartCap ψ u a) z =
      stripAreaDensity σ (stripCapRadial (stripCapSlice ψ u a)) z := by
  let g := stripCapRadial (stripCapSlice ψ u a)
  have hg := contDiff_stripCapRadial (contDiffOn_stripCapSlice (by simp) ψ hu hψ)
  have hgz : g z ∈ ψ.target := hball (stripCapRadial_mem_ball hsmall z)
  have hD (w : ℝ × ℝ) :
      mfderiv P I (stripChartCap ψ u a) z w =
        mfderiv 𝓘(ℝ, V) I ψ.symm (g z) (fderiv ℝ g z w) := by
    have h := mfderiv_comp z (ψ.symm.mdifferentiableAt (by simp) hgz)
      (hg.contMDiff.mdifferentiableAt one_ne_zero)
    rw [mfderiv_eq_fderiv] at h
    exact congrArg (fun A : (ℝ × ℝ) →L[ℝ] TangentSpace I (ψ.symm (g z)) ↦ A w) h
  rw [planeAreaDensity, ← form.eval₂_apply, hD, hD]
  change form.eval₂ (ψ.symm (g z)) _ _ = σ (fderiv ℝ g z (1, 0)) (fderiv ℝ g z (0, 1))
  exact (hform _ (ψ.symm.map_source hgz) _ _).trans
    (congrArg₂ (fun v w : V ↦ σ v w)
      (ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hgz _)
      (ψ.mfderiv_apply_mfderiv_symm_apply (by simp) hgz _))

/-- The integral of a chart cap is the integral of its radial coordinate cap. -/
theorem integral_planeAreaDensity_stripChartCap
    {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {u : ℝ × ℝ → M} {a r : ℝ} (hu : ContMDiffOn P I 1 u S)
    (hψ : ∀ t ∈ T, u (a, t) ∈ ψ.source)
    (hball : Metric.ball (0 : V) r ⊆ ψ.target)
    (hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u a t‖ < r) :
    (∫ z in unitSquare, planeAreaDensity form.val (stripChartCap ψ u a) z) =
      ∫ z in T ×ˢ T, stripAreaDensity σ (stripCapRadial (stripCapSlice ψ u a)) z := by
  exact integral_congr_ae (Filter.Eventually.of_forall
    (planeAreaDensity_stripChartCap ψ hform hu hψ hball hsmall))

/-- Coordinate C¹ convergence to zero implies convergence of the actual manifold cap areas
to zero. Chart containment and a fixed small target ball are obtained from the convergence. -/
theorem tendsto_integral_stripChartCap_zero_of_c1
    [FiniteDimensional ℝ V]
    {α : Type*} {l : Filter α} {a ε : α → ℝ}
    {form : SmoothTwoForm I M} {σ : SymplecticForm V}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hcentre : (0 : V) ∈ ψ.target)
    (hform : ∀ y ∈ ψ.source, ∀ v w : TangentSpace I y,
      form.eval₂ y v w = σ (mfderiv I 𝓘(ℝ, V) ψ y v) (mfderiv I 𝓘(ℝ, V) ψ y w))
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 2 u S)
    (hlim : Tendsto ε l (𝓝 0))
    (hcoord : ∀ᶠ i in l, ∀ t ∈ T, u (a i, t) ∈ ψ.source ∧
      ‖ψ (u (a i, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (a i, t)‖ ≤ ε i) :
    Tendsto (fun i ↦ ∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψ u (a i)) z) l (𝓝 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hcentre)
  obtain ⟨K, _, hK⟩ := exists_stripCapRadial_area_bound σ
  have hbound : ∀ᶠ i in l, ‖∫ z in unitSquare,
      planeAreaDensity form.val (stripChartCap ψ u (a i)) z‖ ≤ K * ε i ^ 2 := by
    filter_upwards [hcoord, hlim.eventually (gt_mem_nhds hr)] with i hi hir
    have hs : ∀ t ∈ T, u (a i, t) ∈ ψ.source := fun t ht ↦ (hi t ht).1
    have hC := stripCapSlice_c1_le ψ (hu.of_le (by norm_num)) hs (fun t ht ↦ (hi t ht).2)
    have hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u (a i) t‖ < r :=
      fun t ht ↦ (hC.1 t ht).trans_lt hir
    rw [integral_planeAreaDensity_stripChartCap ψ hform (hu.of_le (by norm_num))
      hs hball hsmall, Real.norm_eq_abs]
    exact hK _ (ε i) (contDiffOn_stripCapSlice (by norm_num) ψ hu hs)
      ((norm_nonneg _).trans (hC.1 0 ⟨le_rfl, zero_le_one⟩)) hC.1 hC.2
  apply squeeze_zero_norm' hbound
  simpa using (tendsto_const_nhds.mul (hlim.pow 2) :
    Tendsto (fun i ↦ K * ε i ^ 2) l (𝓝 (K * 0 ^ 2)))

end Area

/-- Slices that become uniformly small in a centred chart eventually have smooth chart caps
whose two horizontal boundary curves remain on their respective labels. -/
theorem eventually_stripChartCap_smooth_boundary
    {α : Type*} {l : Filter α} {a ε : α → ℝ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) (hcentre : (0 : V) ∈ ψ.target)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I ∞ u S)
    {L₀ L₁ : Set M} {Q₀ Q₁ : Submodule ℝ V}
    (hL₀ : ψ.toOpenPartialHomeomorph.IsImage L₀ Q₀)
    (hL₁ : ψ.toOpenPartialHomeomorph.IsImage L₁ Q₁)
    (hb₀ : ∀ s, u (s, 0) ∈ L₀) (hb₁ : ∀ s, u (s, 1) ∈ L₁)
    (hlim : Tendsto ε l (𝓝 0))
    (hcoord : ∀ᶠ i in l, ∀ t ∈ T,
      u (a i, t) ∈ ψ.source ∧ ‖ψ (u (a i, t))‖ ≤ ε i) :
    ∀ᶠ i in l, ContMDiff P I ∞ (stripChartCap ψ u (a i)) ∧
      (∀ s, stripChartCap ψ u (a i) (s, 0) ∈ L₀) ∧
      (∀ s, stripChartCap ψ u (a i) (s, 1) ∈ L₁) ∧
      ∀ t, stripChartCap ψ u (a i) (1, t) = u (a i, Real.smoothTransition t) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hcentre)
  filter_upwards [hcoord, hlim.eventually (gt_mem_nhds hr)] with i hi hir
  have hs : ∀ t ∈ T, u (a i, t) ∈ ψ.source := fun t ht ↦ (hi t ht).1
  have hsmall : ∀ t ∈ T, ‖stripCapSlice ψ u (a i) t‖ < r :=
    fun t ht ↦ ((hi t ht).2).trans_lt hir
  exact ⟨contMDiff_stripChartCap ψ hu hs hball hsmall,
    stripChartCap_bottom_mem ψ hL₀ hs (hb₀ _) hball hsmall,
    stripChartCap_top_mem ψ hL₁ hs (hb₁ _) hball hsmall, stripChartCap_one ψ hs⟩

end JainFirst
