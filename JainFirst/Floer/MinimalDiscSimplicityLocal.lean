module

public import JainFirst.Floer.DiscAnalysis
import TauCeti.Geometry.Symplectic.JHolomorphic.UniqueContinuation
import TauCeti.LinearAlgebra.Complex.Module
import TauCeti.Topology.Codiscrete
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Local nonconstancy and regular points of holomorphic discs

The normed-space unique-continuation theorem is applied in a target chart and propagated
through the connected open disc. A nonconstant disc therefore has a regular point in every
nonempty open subset of its interior. Its fibres meet compact interior subsets in finitely
many points. These conclusions require no decomposition or simplicity hypothesis.

The chart propagation follows the unique-continuation argument in the newer Tau Ceti file
`Geometry/Symplectic/JHolomorphic/RiemannSurface.lean`, specialized to the planar source and
using only the pinned normed-space theorem.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M} {u : Disc I L}

private theorem closedDisc_mem_nhds {z : ℂ} (hz : z ∈ openDisc) : closedDisc ∈ 𝓝 z :=
  mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall

/-- At an interior point of a holomorphic disc, the differential is injective exactly when
its value on the real unit vector is nonzero. -/
theorem Disc.IsHolomorphic.injective_mfderiv_iff (hu : u.IsHolomorphic J)
    {z : ℂ} (hz : z ∈ openDisc) :
    Injective (mfderiv 𝓘(ℝ, ℂ) I u z) ↔ mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) ≠ 0 := by
  let D : ℂ →L[ℝ] E := mfderiv 𝓘(ℝ, ℂ) I u z
  have hCR : D Complex.I = J (u z) (D 1) := hu z hz
  have hJ (v : E) : J (u z) (J (u z) v) = -v := congr($(J.square_neg (u z)) v)
  change Injective D ↔ D 1 ≠ 0
  refine ⟨fun hi h0 ↦ one_ne_zero (hi (h0.trans (map_zero D).symm)), fun h1 ↦ ?_⟩
  refine (injective_iff_map_eq_zero D).2 fun w hw ↦ ?_
  by_contra hw0
  have hD := LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero D.toLinearMap hCR hJ hw0 hw
  exact h1 (congrArg (fun f : ℂ →ₗ[ℝ] E ↦ f 1) hD)

private theorem mfderiv_eq_zero_of_one_eq_zero (hu : u.IsHolomorphic J)
    {z : ℂ} (hz : z ∈ openDisc) (h0 : mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) = 0) :
    mfderiv 𝓘(ℝ, ℂ) I u z = 0 := by
  apply ContinuousLinearMap.coe_injective
  exact LinearMap.eq_zero_of_apply_I_eq_of_apply_eq_zero
    (mfderiv 𝓘(ℝ, ℂ) I u z).toLinearMap (hu z hz)
    (fun v ↦ congr($(J.square_neg (u z)) v)) one_ne_zero h0

/-- The Cauchy–Riemann equation identifies the critical points with the zeros of the
differential on the real unit vector. -/
theorem Disc.IsHolomorphic.mfderiv_eq_zero_iff (hu : u.IsHolomorphic J)
    {z : ℂ} (hz : z ∈ openDisc) :
    mfderiv 𝓘(ℝ, ℂ) I u z = 0 ↔ mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) = 0 := by
  exact ⟨fun h ↦ congrArg (fun D : ℂ →L[ℝ] E ↦ D 1) h,
    mfderiv_eq_zero_of_one_eq_zero hu hz⟩

private theorem chartBall (hu : u.IsHolomorphic J) {z : ℂ} (hz : z ∈ openDisc) :
    ∃ r > 0, ball z r ⊆ openDisc ∧
      MapsTo u (ball z r) (extChartAt I (u z)).source ∧
      ContDiffOn ℝ 1 (extChartAt I (u z) ∘ u) (ball z r) ∧
      ∀ w ∈ ball z r,
        fderiv ℝ (extChartAt I (u z) ∘ u) w Complex.I =
          J.inChart (u z) ((extChartAt I (u z) ∘ u) w)
            (fderiv ℝ (extChartAt I (u z) ∘ u) w 1) := by
  have hc : ContinuousOn u openDisc := u.smooth.continuousOn.mono ball_subset_closedBall
  have hV : IsOpen (openDisc ∩ u ⁻¹' (extChartAt I (u z)).source) :=
    hc.isOpen_inter_preimage isOpen_ball (isOpen_extChartAt_source (u z))
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 hV z ⟨hz, mem_extChartAt_source (u z)⟩
  have hD : ball z r ⊆ closedDisc :=
    (hsub.trans inter_subset_left).trans ball_subset_closedBall
  have hmap : MapsTo u (ball z r) (extChartAt I (u z)).source :=
    fun _ hw ↦ (hsub hw).2
  refine ⟨r, hr, hsub.trans inter_subset_left, hmap, ?_, ?_⟩
  · have hchart : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I (u z))
        (extChartAt I (u z)).source := by
      simpa only [extChartAt_source] using contMDiffOn_extChartAt (I := I) (x := u z)
    exact (contMDiffOn_iff_contDiffOn.1 (hchart.comp (u.smooth.mono hD) hmap)).of_le (by simp)
  · intro w hw
    exact J.fderiv_extChartAt_comp_apply_eq_inChart (u z)
      (hc.continuousAt (isOpen_ball.mem_nhds (hsub hw).1)) (hmap hw) (hu w (hsub hw).1)

variable [FiniteDimensional ℝ E] [I.Boundaryless]

private theorem chart_unique_continuation
    {z y : ℂ} {a : M} {r : ℝ}
    (hmap : MapsTo u (ball z r) (extChartAt I (u z)).source)
    (hcd : ContDiffOn ℝ 1 (extChartAt I (u z) ∘ u) (ball z r))
    (hCR : ∀ w ∈ ball z r,
      fderiv ℝ (extChartAt I (u z) ∘ u) w Complex.I =
        J.inChart (u z) ((extChartAt I (u z) ∘ u) w)
          (fderiv ℝ (extChartAt I (u z) ∘ u) w 1))
    (hy : y ∈ ball z r) (hya : ∀ᶠ w in 𝓝 y, u w = a) :
    EqOn u (fun _ ↦ a) (ball z r) := by
  have ha : a ∈ (extChartAt I (u z)).source := hya.self_of_nhds ▸ hmap hy
  have hat := (extChartAt I (u z)).map_source ha
  have hJ := ((J.contDiffOn_inChart (u z)).contDiffAt
    ((isOpen_extChartAt_target (u z)).mem_nhds hat)).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hJJ : J.inChart (u z) (extChartAt I (u z) a) ∘L
      J.inChart (u z) (extChartAt I (u z) a) = -ContinuousLinearMap.id ℝ E := by
    ext v
    exact J.inChart_inChart (u z) hat v
  have heq := eqOn_const_of_cauchyRiemann_of_eventually_eq hJ.exists_lipschitzOnWith
    hJJ isOpen_ball (convex_ball _ _).isPreconnected hcd hCR hy
    (hya.mono fun _ hw ↦ congrArg (extChartAt I (u z)) hw)
  exact fun w hw ↦ (extChartAt I (u z)).injOn (hmap hw) ha (heq hw)

/-- A holomorphic disc constant near one interior point is constant on the entire closed disc.
The statement includes the boundary, by continuity. -/
theorem Disc.IsHolomorphic.eqOn_closedDisc_of_eventuallyEq_const (hu : u.IsHolomorphic J)
    {z : ℂ} (hz : z ∈ openDisc) {a : M} (h0 : ∀ᶠ w in 𝓝 z, u w = a) :
    EqOn u (fun _ ↦ a) closedDisc := by
  let S := {w ∈ openDisc | ∀ᶠ v in 𝓝 w, u v = a}
  have hS : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun w hw ↦ ?_
    filter_upwards [isOpen_ball.mem_nhds hw.1, hw.2.eventually_nhds] with v hv heq
    exact ⟨hv, heq⟩
  have hclosed : closure S ∩ openDisc ⊆ S := by
    rintro w ⟨hwS, hwD⟩
    obtain ⟨r, hr, hsub, hmap, hcd, hCR⟩ := chartBall hu hwD
    obtain ⟨y, hyB, hyS⟩ := mem_closure_iff.1 hwS (ball w r) isOpen_ball (mem_ball_self hr)
    have heq := chart_unique_continuation hmap hcd hCR hyB hyS.2
    exact ⟨hwD, eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) heq⟩
  have hall : openDisc ⊆ S := (convex_ball (0 : ℂ) 1).isPreconnected
    |>.subset_of_closure_inter_subset hS ⟨z, hz, hz, h0⟩ hclosed
  have heq : EqOn u (fun _ ↦ a) openDisc := fun w hw ↦ (hall hw).2.self_of_nhds
  have hcl : closure openDisc = closedDisc := closure_ball (0 : ℂ) one_ne_zero
  exact heq.of_subset_closure u.smooth.continuousOn continuousOn_const
    ball_subset_closedBall (by rw [hcl])

/-- A nonconstant holomorphic disc cannot be constant near an interior point. -/
theorem Disc.IsHolomorphic.not_eventuallyEq_const (hu : u.IsHolomorphic J)
    (hnc : u.Nonconstant) {z : ℂ} (hz : z ∈ openDisc) (a : M) :
    ¬ ∀ᶠ w in 𝓝 z, u w = a := by
  intro h0
  have heq := hu.eqOn_closedDisc_of_eventuallyEq_const hz h0
  obtain ⟨v, w, hne⟩ := hnc
  exact hne ((heq v.property).trans (heq w.property).symm)

/-- Every nonempty open subset of the interior of a nonconstant holomorphic disc contains
a point where its differential on `1` is nonzero. -/
theorem Disc.IsHolomorphic.exists_regular_mem_open (hu : u.IsHolomorphic J)
    (hnc : u.Nonconstant) {W : Set ℂ} (hW : IsOpen W) (hWD : W ⊆ openDisc)
    (hne : W.Nonempty) : ∃ z ∈ W, mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ) ≠ 0 := by
  by_contra! hzero
  obtain ⟨z, hzW⟩ := hne
  obtain ⟨r, hr, hsub, hmap, hcd, hCR⟩ := chartBall hu (hWD hzW)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 (hW.mem_nhds hzW)
  let B := ball z (min r ε)
  have hBr : B ⊆ ball z r := ball_subset_ball (min_le_left _ _)
  have hBW : B ⊆ W := (ball_subset_ball (min_le_right _ _)).trans hεW
  have hzB : z ∈ B := mem_ball_self (lt_min hr hε)
  have hfd : EqOn (fderiv ℝ (extChartAt I (u z) ∘ u)) 0 B := by
    intro w hw
    have hdu := mfderiv_eq_zero_of_one_eq_zero hu (hWD (hBW hw)) (hzero w (hBW hw))
    ext v
    rw [(u.smooth.continuousOn.continuousAt
      (closedDisc_mem_nhds (hWD (hBW hw)))).fderiv_extChartAt_comp_apply (hmap (hBr hw)), hdu]
    exact map_zero _
  have heq : EqOn u (fun _ ↦ u z) B := by
    intro w hw
    apply (extChartAt I (u z)).injOn (hmap (hBr hw)) (mem_extChartAt_source (u z))
    exact isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
      ((hcd.mono hBr).differentiableOn one_ne_zero) hfd hw hzB
  exact hu.not_eventuallyEq_const hnc (hWD hzW) (u z)
    (eventuallyEq_of_mem (isOpen_ball.mem_nhds hzB) heq)

/-- The immersed points of a nonconstant holomorphic disc are dense in its interior. -/
theorem Disc.IsHolomorphic.dense_immersed (hu : u.IsHolomorphic J) (hnc : u.Nonconstant) :
    openDisc ⊆ closure {z ∈ openDisc | Injective (mfderiv 𝓘(ℝ, ℂ) I u z)} := by
  intro z hz
  refine mem_closure_iff.2 fun W hW hzW ↦ ?_
  obtain ⟨w, hw, hreg⟩ := hu.exists_regular_mem_open hnc (hW.inter isOpen_ball)
    inter_subset_right ⟨z, hzW, hz⟩
  exact ⟨w, hw.1, hw.2, (hu.injective_mfderiv_iff hw.2).2 hreg⟩

/-- Interior fibres of a nonconstant holomorphic disc are discrete. This conclusion imposes
no condition on possible accumulation at the boundary circle. -/
theorem Disc.IsHolomorphic.compl_fiber_mem_codiscreteWithin (hu : u.IsHolomorphic J)
    (hnc : u.Nonconstant) (a : M) : {z | u z ≠ a} ∈ codiscreteWithin openDisc := by
  refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun z hz ↦ ?_
  by_cases hza : u z = a
  · obtain ⟨r, hr, hsub, hmap, hcd, hCR⟩ := chartBall hu hz
    have ht := (extChartAt I (u z)).map_source (mem_extChartAt_source (u z))
    have hJ := ((J.contDiffOn_inChart (u z)).contDiffAt
      ((isOpen_extChartAt_target (u z)).mem_nhds ht)).of_le
      (show (1 : ℕ∞ω) ≤ ∞ by simp)
    have hJJ : J.inChart (u z) (extChartAt I (u z) (u z)) ∘L
        J.inChart (u z) (extChartAt I (u z) (u z)) = -ContinuousLinearMap.id ℝ E := by
      ext v
      exact J.inChart_inChart (u z) ht v
    have hne : ∃ w ∈ ball z r,
        (extChartAt I (u z) ∘ u) w ≠ extChartAt I (u z) (u z) := by
      by_contra! h
      apply hu.not_eventuallyEq_const hnc hz (u z)
      refine eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun w hw ↦ ?_
      exact (extChartAt I (u z)).injOn (hmap hw) (mem_extChartAt_source (u z)) (h w hw)
    have hdiscrete := setOf_ne_mem_codiscreteWithin_of_cauchyRiemann
      hJ.exists_lipschitzOnWith hJJ isOpen_ball (convex_ball _ _).isPreconnected hcd hCR hne
    have hevent := isOpen_ball.inter_mem_nhdsNE_of_mem_codiscreteWithin hdiscrete
      (mem_ball_self hr)
    filter_upwards [hevent] with w hw
    exact Or.inl fun hwa ↦ hw.2 (congrArg (extChartAt I (u z)) (hwa.trans hza.symm))
  · filter_upwards [nhdsWithin_le_nhds
      ((u.smooth.continuousOn.continuousAt (closedDisc_mem_nhds hz)).eventually_ne hza)] with w hw
    exact Or.inl hw

/-- Each fibre of a nonconstant holomorphic disc meets a compact interior subset in finitely
many points. Boundary fibres are deliberately not included in this assertion. -/
theorem Disc.IsHolomorphic.finite_fiber_inter_compact (hu : u.IsHolomorphic J)
    (hnc : u.Nonconstant) {K : Set ℂ} (hK : IsCompact K) (hKD : K ⊆ openDisc) (a : M) :
    (K ∩ u ⁻¹' {a}).Finite := by
  apply hK.finite_inter_of_compl_mem_codiscreteWithin hKD
  change {z | u z ≠ a} ∈ codiscreteWithin openDisc
  exact hu.compl_fiber_mem_codiscreteWithin hnc a

/-- Injectivity on the closed source implies the project's dense-injective-point simplicity
condition for a nonconstant holomorphic disc. -/
theorem Disc.IsHolomorphic.simple_of_injOn (hu : u.IsHolomorphic J) (hnc : u.Nonconstant)
    (hinj : InjOn u closedDisc) : u.Simple := by
  apply (hu.dense_immersed hnc).trans (closure_mono ?_)
  rintro z ⟨hz, hreg⟩
  exact ⟨hz, hreg, fun w hw heq ↦ hinj hw (ball_subset_closedBall hz) heq⟩

end JainFirst.Floer
