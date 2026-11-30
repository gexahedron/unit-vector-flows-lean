module

public import JainFirst.StripRegularityContinuation
public import Mathlib.Topology.OpenPartialHomeomorph.Defs
import all JainFirst.StripRegularityContinuation
import Mathlib.Topology.Connected.Basic

/-!
# Nonlinear unique continuation through multiple target charts

The local equation is `u_s + J(z,u) u_t + F(z,u) = 0`. Its lower order term need
only be `C¹`; it need not be the Hamiltonian vector field of a constant symplectic form.
This permits the actual coordinate expressions of a manifold equation. Subtracting
two solutions gives the Cauchy--Riemann differential inequality already proved in UREG.
Local continuation in a chart then propagates equality through a connected domain.
No single chart is required to contain either entire image.
-/

public noncomputable section

open Filter Function Metric Set TauCeti Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- The difference of two local semilinear strip solutions satisfies a Cauchy--Riemann
inequality near any coincidence. The coefficient and the lower order term are only `C¹`. -/
theorem exists_norm_CR_sub_le_of_semilinear
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {u v : ℝ × ℝ → V}
    {J : (ℝ × ℝ) × V → V →L[ℝ] V} {F : (ℝ × ℝ) × V → V} {z₀ : ℝ × ℝ}
    (hz₀ : z₀ ∈ Ω) (hJ : ContDiffAt ℝ 1 J (z₀, u z₀))
    (hF : ContDiffAt ℝ 1 F (z₀, u z₀)) (hu : ContDiffOn ℝ 1 u Ω)
    (hv : ContDiffOn ℝ 1 v Ω)
    (hFu : ∀ z ∈ Ω, fderiv ℝ u z stdComplexLineReal +
      J (z, u z) (fderiv ℝ u z stdComplexLineImag) + F (z, u z) = 0)
    (hFv : ∀ z ∈ Ω, fderiv ℝ v z stdComplexLineReal +
      J (z, v z) (fderiv ℝ v z stdComplexLineImag) + F (z, v z) = 0)
    (heq : u z₀ = v z₀) :
    ∃ C, ∀ᶠ z in 𝓝 z₀,
      ‖fderiv ℝ (u - v) z stdComplexLineReal +
        J (z, u z) (fderiv ℝ (u - v) z stdComplexLineImag)‖ ≤ C * ‖(u - v) z‖ := by
  have huc := hu.continuousOn.continuousAt (hΩ.mem_nhds hz₀)
  have hvc := hv.continuousOn.continuousAt (hΩ.mem_nhds hz₀)
  obtain ⟨LJ, hLJ⟩ := exists_eventually_norm_sub_le hJ huc hvc heq
  obtain ⟨LF, hLF⟩ := exists_eventually_norm_sub_le hF huc hvc heq
  have hvt : ContinuousAt (fun z ↦ fderiv ℝ v z stdComplexLineImag) z₀ :=
    ((hv.continuousOn_fderiv_of_isOpen hΩ le_rfl).continuousAt
      (hΩ.mem_nhds hz₀)).clm_apply continuousAt_const
  refine ⟨LF + LJ * (‖fderiv ℝ v z₀ stdComplexLineImag‖ + 1), ?_⟩
  filter_upwards [hΩ.mem_nhds hz₀, hLJ, hLF,
    hvt.norm.eventually (gt_mem_nhds (lt_add_one _))] with z hz hJz hFz hvtz
  have hud := (hu.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hvd := (hv.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  have hkey : fderiv ℝ (u - v) z stdComplexLineReal +
      J (z, u z) (fderiv ℝ (u - v) z stdComplexLineImag) =
        -(F (z, u z) - F (z, v z)) -
          (J (z, u z) - J (z, v z)) (fderiv ℝ v z stdComplexLineImag) := by
    simp only [fderiv_sub hud hvd, sub_apply, map_sub]
    have hu₀ := hFu z hz
    have hv₀ := hFv z hz
    linear_combination (norm := module) hu₀ - hv₀
  rw [hkey, Pi.sub_apply]
  calc
    _ ≤ ‖F (z, u z) - F (z, v z)‖ +
        ‖J (z, u z) - J (z, v z)‖ * ‖fderiv ℝ v z stdComplexLineImag‖ := by
      exact (norm_sub_le _ _).trans (by
        rw [norm_neg]
        exact add_le_add le_rfl ((J (z, u z) - J (z, v z)).le_opNorm _))
    _ ≤ LF * ‖u z - v z‖ +
        LJ * ‖u z - v z‖ * (‖fderiv ℝ v z₀ stdComplexLineImag‖ + 1) := by
      gcongr
    _ = _ := by ring

/-- Nonlinear unique continuation for a semilinear strip equation in a vector-space chart. -/
theorem eqOn_of_semilinear_strip_eq
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {u v : ℝ × ℝ → V} {J : (ℝ × ℝ) × V → V →L[ℝ] V}
    {F : (ℝ × ℝ) × V → V}
    (hJ : ∀ z ∈ Ω, ContDiffAt ℝ 1 J (z, u z))
    (hJJ : ∀ z ∈ Ω, J (z, u z) ∘L J (z, u z) = -ContinuousLinearMap.id ℝ V)
    (hF : ∀ z ∈ Ω, ContDiffAt ℝ 1 F (z, u z))
    (hu : ContDiffOn ℝ 1 u Ω) (hv : ContDiffOn ℝ 1 v Ω)
    (hFu : ∀ z ∈ Ω, fderiv ℝ u z stdComplexLineReal +
      J (z, u z) (fderiv ℝ u z stdComplexLineImag) + F (z, u z) = 0)
    (hFv : ∀ z ∈ Ω, fderiv ℝ v z stdComplexLineReal +
      J (z, v z) (fderiv ℝ v z stdComplexLineImag) + F (z, v z) = 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (h₀ : EqOn u v U) : EqOn u v Ω := by
  have hJu : ContDiffOn ℝ 1 (fun z ↦ J (z, u z)) Ω := fun z hz ↦
    (hJ z hz).comp₂_contDiffWithinAt contDiffWithinAt_id (hu z hz)
  have h : EqOn (u - v) 0 Ω :=
    eqOn_zero_of_contDiffOn_of_eqOn_zero_of_norm_fderiv_le hΩ hΩc
      hJu hJJ (hu.sub hv)
      (fun z hz h ↦ exists_norm_CR_sub_le_of_semilinear hΩ hz (hJ z hz) (hF z hz)
        hu hv hFu hFv (sub_eq_zero.1 h)) hU hUne hUΩ
      (fun z hz ↦ sub_eq_zero.2 (h₀ hz))
  exact fun z hz ↦ sub_eq_zero.1 (h hz)

/-- Unique continuation for local semilinear strip equations on a manifold described by
arbitrary covering charts. The hypotheses state the actual equations and their `C¹`
coefficients in every chart; local continuation is proved, rather than assumed.
The target images may meet arbitrarily many charts. -/
theorem eqOn_of_chartwise_semilinear_strip_eq
    {M : Type*} [TopologicalSpace M] [T2Space M]
    (ψ : M → OpenPartialHomeomorph M V) (hψ : ∀ a, a ∈ (ψ a).source)
    (J : M → (ℝ × ℝ) × V → V →L[ℝ] V) (F : M → (ℝ × ℝ) × V → V)
    (hJ : ∀ a, ContDiffOn ℝ 1 (J a) (univ ×ˢ (ψ a).target))
    (hJJ : ∀ a z y, y ∈ (ψ a).target →
      J a (z, y) ∘L J a (z, y) = -ContinuousLinearMap.id ℝ V)
    (hF : ∀ a, ContDiffOn ℝ 1 (F a) (univ ×ˢ (ψ a).target))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {u v : ℝ × ℝ → M} (hu : ContinuousOn u Ω) (hv : ContinuousOn v Ω)
    (huc : ∀ a, ContDiffOn ℝ 1 (ψ a ∘ u) (Ω ∩ u ⁻¹' (ψ a).source))
    (hvc : ∀ a, ContDiffOn ℝ 1 (ψ a ∘ v) (Ω ∩ v ⁻¹' (ψ a).source))
    (hFu : ∀ a z, z ∈ Ω → u z ∈ (ψ a).source →
      fderiv ℝ (ψ a ∘ u) z stdComplexLineReal +
        J a (z, ψ a (u z)) (fderiv ℝ (ψ a ∘ u) z stdComplexLineImag) +
          F a (z, ψ a (u z)) = 0)
    (hFv : ∀ a z, z ∈ Ω → v z ∈ (ψ a).source →
      fderiv ℝ (ψ a ∘ v) z stdComplexLineReal +
        J a (z, ψ a (v z)) (fderiv ℝ (ψ a ∘ v) z stdComplexLineImag) +
          F a (z, ψ a (v z)) = 0)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (h₀ : EqOn u v U) : EqOn u v Ω := by
  let Z := interior (Ω ∩ {z | u z = v z})
  have hZ : IsOpen Z := isOpen_interior
  have hEqZ : EqOn u v Z := fun z hz ↦ (interior_subset hz).2
  have hUZ : U ⊆ Z := interior_maximal (fun z hz ↦ ⟨hUΩ hz, h₀ hz⟩) hU
  have hall : Ω ⊆ Z := hΩc.subset_of_closure_inter_subset hZ
      (hUne.mono fun z hz ↦ ⟨hUΩ hz, hUZ hz⟩) fun z hz ↦ by
    have : (𝓝[Z] z).NeBot := mem_closure_iff_clusterPt.mp hz.1
    have heq : u z = v z := tendsto_nhds_unique_of_eventuallyEq
      ((hu.continuousAt (hΩ.mem_nhds hz.2)).mono_left nhdsWithin_le_nhds)
      ((hv.continuousAt (hΩ.mem_nhds hz.2)).mono_left nhdsWithin_le_nhds)
      (hEqZ.eventuallyEq_of_mem self_mem_nhdsWithin)
    let a := u z
    let N := (Ω ∩ u ⁻¹' (ψ a).source) ∩ (Ω ∩ v ⁻¹' (ψ a).source)
    have hNo : IsOpen N := (hu.isOpen_inter_preimage hΩ (ψ a).open_source).inter
      (hv.isOpen_inter_preimage hΩ (ψ a).open_source)
    have hzv : v z ∈ (ψ a).source := by rw [← heq]; exact hψ a
    have hzN : z ∈ N := ⟨⟨hz.2, hψ a⟩, ⟨hz.2, hzv⟩⟩
    obtain ⟨r, hr, hW⟩ := Metric.isOpen_iff.1 hNo z hzN
    have hucW := (huc a).mono (fun w hw ↦ (hW hw).1)
    have hvcW := (hvc a).mono (fun w hw ↦ (hW hw).2)
    have hcoords : EqOn (ψ a ∘ u) (ψ a ∘ v) (ball z r) :=
      eqOn_of_semilinear_strip_eq isOpen_ball (convex_ball z r).isPreconnected
        (fun w hw ↦ (hJ a).contDiffAt ((isOpen_univ.prod (ψ a).open_target).mem_nhds
          ⟨mem_univ _, (ψ a).map_source (hW hw).1.2⟩))
        (fun w hw ↦ hJJ a w _ ((ψ a).map_source (hW hw).1.2))
        (fun w hw ↦ (hF a).contDiffAt ((isOpen_univ.prod (ψ a).open_target).mem_nhds
          ⟨mem_univ _, (ψ a).map_source (hW hw).1.2⟩)) hucW hvcW
        (fun w hw ↦ hFu a w (hW hw).1.1 (hW hw).1.2)
        (fun w hw ↦ hFv a w (hW hw).2.1 (hW hw).2.2)
        (isOpen_ball.inter hZ) (mem_closure_iff.1 hz.1 (ball z r) isOpen_ball
          (mem_ball_self hr)) inter_subset_left
        (fun w hw ↦ congrArg (ψ a) (hEqZ hw.2))
    apply mem_interior_iff_mem_nhds.2
    exact mem_of_superset (ball_mem_nhds z hr) fun w hw ↦
      ⟨(hW hw).1.1, (ψ a).injOn (hW hw).1.2 (hW hw).2.2 (hcoords hw)⟩
  exact fun z hz ↦ hEqZ (hall hz)

end JainFirst.UREG
