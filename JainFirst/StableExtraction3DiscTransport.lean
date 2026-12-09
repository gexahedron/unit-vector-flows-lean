module

public import JainFirst.StableExtraction3Automorphisms
public import JainFirst.HigherConvergenceBasic
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# Transport of a half-plane C¹ limit to the punctured disc

The inverse Cayley map is fixed while the sequence varies. Composition therefore
transports locally uniform convergence of both values and derivatives. The
derivative of each reparametrized disc is read within the entire closed disc;
the derivative of the limit is read within the disc minus the omitted point.
-/

public noncomputable section

open ContinuousLinearMap Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

namespace JainFirst.StableExtraction

private def discInverseCayley (z : ℂ) : ℂ := I * (1 + z) / (1 - z)

private theorem discInverseCayley_mapsTo :
    MapsTo discInverseCayley Floer.closedDisc boundaryHalfPlane := by
  intro z hz
  by_cases hz₁ : z = 1
  · simp [discInverseCayley, hz₁, boundaryHalfPlane]
  · exact bijOn_I_mul_one_add_div_one_sub_closedBall_sdiff.mapsTo ⟨hz, hz₁⟩

private theorem discInverseCayley_contDiffAt {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ discInverseCayley z := by
  have h : ContDiffAt ℂ ∞ discInverseCayley z :=
    (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id)).div
      (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.2 hz.symm)
  exact h.restrict_scalars ℝ

private theorem locallyUniform_clm_comp_right
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {L : ℕ → ℂ → V →L[ℝ] W} {l : ℂ → V →L[ℝ] W}
    {P : ℂ → ℂ →L[ℝ] V} {T : Set ℂ}
    (hL : TendstoLocallyUniformlyOn L l atTop T)
    (hl : ContinuousOn l T) (hP : ContinuousOn P T) :
    TendstoLocallyUniformlyOn (fun n z ↦ (L n z).comp (P z))
      (fun z ↦ (l z).comp (P z)) atTop T := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have hj := HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hL (hl x hx)
  have hp := (hP x hx).tendsto.comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[T] x) (𝓝[T] x))
  have hc : Continuous (fun q : (V →L[ℝ] W) × (ℂ →L[ℝ] V) ↦ q.1.comp q.2) :=
    continuous_fst.clm_comp continuous_snd
  have h₁ := (hc.tendsto _).comp (hj.prodMk_nhds hp)
  have h₂ := ((hl.clm_comp hP) x hx).tendsto.comp
    (tendsto_snd : Tendsto Prod.snd ((atTop : Filter ℕ) ×ˢ 𝓝[T] x) (𝓝[T] x))
  exact (h₂.prodMk_nhds h₁).mono_right (nhds_le_uniformity _)

/-- An embedded C¹ half-plane limit becomes an embedded C¹ disc limit away from
`1` after the explicit genuine disc automorphisms. The limiting disc is required
only to agree with the half-plane through the Cayley map. -/
theorem embedded_C1_disc_convergence_of_halfPlane_limit
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : ℕ → ℂ → W} {v d : ℂ → W} {ζ : ℕ → ℂ} {ε : ℕ → ℝ}
    (hζ : ∀ n, ‖ζ n‖ = 1) (hε : ∀ n, 0 < ε n)
    (hf : ∀ n, ContDiffOn ℝ 1 (f n) Floer.closedDisc)
    (hv : ContDiffOn ℝ 1 v boundaryHalfPlane)
    (hrel : ∀ z ∈ boundaryHalfPlane, d ((z - I) / (z + I)) = v z)
    (hval : TendstoLocallyUniformlyOn
      (fun n ↦ f n ∘ halfPlaneRescale (ζ n) (ε n)) v atTop boundaryHalfPlane)
    (hder : TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ (f n ∘ halfPlaneRescale (ζ n) (ε n)) boundaryHalfPlane)
      (fderivWithin ℝ v boundaryHalfPlane) atTop boundaryHalfPlane) :
    TendstoLocallyUniformlyOn
      (fun n ↦ f n ∘ (discRescalingAutomorphism (ζ n) (ε n) (hζ n) (hε n)).toFun)
      d atTop (Floer.closedDisc \ ({1} : Set ℂ)) ∧
    TendstoLocallyUniformlyOn
      (fun n ↦ fderivWithin ℝ
        (f n ∘ (discRescalingAutomorphism (ζ n) (ε n) (hζ n) (hε n)).toFun)
          Floer.closedDisc)
      (fderivWithin ℝ d (Floer.closedDisc \ ({1} : Set ℂ))) atTop
        (Floer.closedDisc \ ({1} : Set ℂ)) := by
  let T := Floer.closedDisc \ ({1} : Set ℂ)
  let c := discInverseCayley
  let g (n : ℕ) := halfPlaneRescale (ζ n) (ε n)
  let ρ (n : ℕ) := discRescalingAutomorphism (ζ n) (ε n) (hζ n) (hε n)
  have hD : UniqueDiffOn ℝ Floer.closedDisc :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)
  have hT : UniqueDiffOn ℝ T := hD.inter isClosed_singleton.isOpen_compl
  have hH : UniqueDiffOn ℝ boundaryHalfPlane := uniqueDiffOn_setOfPred_le_im 0
  have hcm : MapsTo c T boundaryHalfPlane := discInverseCayley_mapsTo.mono_left sdiff_subset
  have hc : ContDiffOn ℝ ∞ c T := fun z hz ↦
    (discInverseCayley_contDiffAt hz.2).contDiffWithinAt
  have heq (n : ℕ) : EqOn ((f n ∘ g n) ∘ c) (f n ∘ (ρ n).toFun) T := by
    intro z hz
    exact congrArg (f n)
      (discRescalingAutomorphism_eq_halfPlaneRescale (ζ n) (ε n) (hζ n) (hε n) hz.2).symm
  have hd : EqOn (v ∘ c) d T := by
    intro z hz
    obtain ⟨w, hw, hwz⟩ := bijOn_sub_I_div_add_I_im_nonneg.surjOn hz
    rw [← hwz]
    change v (I * (1 + (w - I) / (w + I)) / (1 - (w - I) / (w + I))) = _
    rw [I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hw)]
    exact (hrel w hw).symm
  have hg (n : ℕ) : ContDiffOn ℝ 1 (f n ∘ g n) boundaryHalfPlane :=
    (hf n).comp ((contDiffOn_halfPlaneRescale (hε n).le).of_le (by simp))
      (mapsTo_halfPlaneRescale (hζ n) (hε n).le)
  have hread (n : ℕ) (z : ℂ) (hz : z ∈ T) :
      fderivWithin ℝ (f n ∘ (ρ n).toFun) Floer.closedDisc z =
        (fderivWithin ℝ (f n ∘ g n) boundaryHalfPlane (c z)).comp (fderiv ℝ c z) := by
    have hnear : (f n ∘ (ρ n).toFun) =ᶠ[𝓝[Floer.closedDisc] z] (f n ∘ g n) ∘ c := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds hz.2)] with y hy hy₁
      exact (heq n ⟨hy, hy₁⟩).symm
    rw [hnear.fderivWithin_eq_of_mem hz.1]
    exact (((hg n).differentiableOn_one _ (hcm hz)).hasFDerivWithinAt.comp z
      ((discInverseCayley_contDiffAt hz.2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      discInverseCayley_mapsTo).fderivWithin (hD z hz.1)
  have hreadv (z : ℂ) (hz : z ∈ T) :
      fderivWithin ℝ d T z =
        (fderivWithin ℝ v boundaryHalfPlane (c z)).comp (fderiv ℝ c z) := by
    rw [← fderivWithin_congr' hd hz]
    exact ((hv.differentiableOn_one _ (hcm hz)).hasFDerivWithinAt.comp z
      ((discInverseCayley_contDiffAt hz.2).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
      hcm).fderivWithin (hT z hz)
  have hl : ContinuousOn (fun z ↦ fderivWithin ℝ v boundaryHalfPlane (c z)) T :=
    (hv.continuousOn_fderivWithin hH (by simp)).comp hc.continuousOn hcm
  have hp : ContinuousOn (fderiv ℝ c) T := fun z hz ↦
    ((discInverseCayley_contDiffAt hz.2).continuousAt_fderiv (by simp)).continuousWithinAt
  refine ⟨?_, ?_⟩
  · exact ((hval.comp c hcm hc.continuousOn).congr
      (fun n z hz ↦ heq n hz)).congr_right hd
  · exact (locallyUniform_clm_comp_right (hder.comp c hcm hc.continuousOn) hl hp).congr
      (fun n z hz ↦ (hread n z hz).symm) |>.congr_right
        (fun z hz ↦ (hreadv z hz).symm)

end JainFirst.StableExtraction
