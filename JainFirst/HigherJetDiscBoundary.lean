module

public import JainFirst.HigherJetManifoldHalfPlane
public import JainFirst.HigherJetChartChanges
public import JainFirst.Floer.Disc
public import JainFirst.HigherConvergenceBasic
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Higher jets at the boundary of the closed disc

Fixed Cayley coordinates flatten the source boundary. The manifold half-plane
estimate supplies a common all-order window, and fixed source and target changes
transport its jets to every prescribed canonical target chart.
-/

public noncomputable section

open Complex ContinuousLinearMap Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.HigherConvergence

private theorem mfderivWithin_comp_complex_mul
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {Iₘ : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {u : ℂ → M} {g : ℂ → ℂ} {T S : Set ℂ} {z : ℂ}
    (hT : UniqueDiffWithinAt ℝ T z) (hm : MapsTo g T S)
    (hg : DifferentiableAt ℂ g z) (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) Iₘ u S (g z))
    (q : ℂ) :
    mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u ∘ g) T z q =
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ u S (g z) (deriv g z * q) := by
  have hg' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z :=
    (hg.restrictScalars ℝ).mdifferentiableAt
  have h := mfderivWithin_comp z hu hg'.mdifferentiableWithinAt hm hT.uniqueMDiffWithinAt
  have hd := hg.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hgd : (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g T z q : ℂ) = deriv g z * q := by
    rw [mfderivWithin_eq_fderivWithin]
    change fderivWithin ℝ g T z q = _
    rw [hd.hasFDerivWithinAt.fderivWithin hT]
    exact mul_comm _ _
  exact (DFunLike.congr_fun h (show TangentSpace 𝓘(ℝ, ℂ) z from q)).trans (by
    rw [ContinuousLinearMap.comp_apply, hgd])

variable {E H M F H' N W : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {Iₘ : ModelWithCorners ℝ E H} [Iₘ.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At every boundary point of a uniformly converging sequence of smooth discs,
embedded first-derivative bounds imply local all-order jets in any canonical target
chart containing the limit value. The source radius is independent of the order. -/
theorem exists_local_boundary_disc_jets_of_embedded_gradient
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    {u : ℕ → ℂ → M} {v : ℂ → M}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (u n) (closedBall 0 1))
    (hCR : ∀ n, ∀ z ∈ closedBall 0 1,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z (1 : ℂ)))
    (huL : ∀ n, MapsTo (u n) (sphere 0 1) (range i))
    (hconv : ∀ k : ℕ, ∀ (p : M) y, y ∈ (extChartAt Iₘ p).target →
      TendstoContDiffAt ℝ k (fun n => (J n).inChart p) (J₀.inChart p) atTop y)
    (hv : ContinuousOn v (closedBall 0 1))
    (hval : TendstoUniformlyOn u v atTop (closedBall 0 1))
    (hgrad : ∃ B, ∀ n, ∀ z ∈ closedBall 0 1,
      ‖fderivWithin ℝ (e ∘ u n) (closedBall 0 1) z‖ ≤ B)
    {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1) (p : M)
    (hvp : v x ∈ (extChartAt Iₘ p).source) :
    ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop, ∀ z ∈ closedBall 0 1 ∩ closedBall x r,
      ‖iteratedFDerivWithin ℝ k (extChartAt Iₘ p ∘ u n) (closedBall 0 1) z‖ ≤ B := by
  let D := closedBall (0 : ℂ) 1
  let HP := boundaryHalfPlane
  have hxD : x ∈ D := sphere_subset_closedBall hx
  have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  have hxne : x ≠ 0 := norm_ne_zero_iff.1 (hxn.symm ▸ one_ne_zero)
  have huniq : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)
  have hHP : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hLclosed := (isCompact_range hL.isImmersion.contMDiff.continuous).isClosed
  obtain ⟨a, ha⟩ := hLclosed.mem_of_tendsto (hval.tendsto_at hxD)
    (Eventually.of_forall fun n => huL n hx)
  have hjoint := tendsto_values_of_tendstoLocallyUniformlyOn hxD
    hval.tendstoLocallyUniformlyOn (hv x hxD)
  let g (z : ℂ) := x * (I - z) / (z + I)
  let c (z : ℂ) := I * (x - z) / (x + z)
  let O := {z : ℂ | z + I ≠ 0}
  have hO : IsOpen O := (continuous_id.add continuous_const).isOpen_preimage _ isOpen_ne
  have hgA (z : ℂ) (hz : z ∈ O) : AnalyticAt ℂ g z :=
    (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      (analyticAt_id.add analyticAt_const) hz
  have hgsm : ContDiffOn ℝ ∞ g O := fun z hz =>
    ((hgA z hz).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  have hgHP (z : ℂ) (hz : z ∈ HP) : z ∈ O := add_I_ne_zero_of_im_nonneg hz
  have hgm : MapsTo g HP D := fun z hz => mem_closedBall_zero_iff.2
    (norm_mul_I_sub_div_add_I_le_one hxn.le hz)
  have hgsmHP : ContDiffOn ℝ ∞ g HP := hgsm.mono hgHP
  have hg0 : g 0 = x := by simp [g, I_ne_zero]
  have hgt : Tendsto g (𝓝[HP] 0) (𝓝[D] x) := by
    rw [← hg0]
    exact ((hgsmHP 0 (by change 0 ≤ (0 : ℂ).im; simp)).continuousWithinAt).tendsto_nhdsWithin hgm
  let w (n : ℕ) := u n ∘ g
  have hw (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ ∞ (w n) HP :=
    (hu n).comp hgsmHP.contMDiffOn hgm
  have hwjoint : Tendsto (fun q : ℕ × ℂ => w q.1 q.2)
      (atTop ×ˢ 𝓝[HP] 0) (𝓝 (i a)) := by
    simpa only [w, Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, ha] using
      hjoint.comp (tendsto_id.prodMap hgt)
  have hwCR (n : ℕ) (z : ℂ) (hz : z ∈ HP) :
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (w n) HP z I =
        J n (w n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (w n) HP z (1 : ℂ)) := by
    let Dn : ℂ →L[ℝ] TangentSpace Iₘ (u n (g z)) :=
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) D (g z)
    let A := (J n).toEndomorphism (u n (g z))
    have h := mfderivWithin_comp_complex_mul (hHP z hz) hgm
      (hgA z (hgHP z hz)).differentiableAt
      ((hu n).mdifferentiableOn (by simp) _ (hgm hz))
    have hcr : Dn I = A (Dn 1) := hCR n _ (hgm hz)
    have hsq (ξ : TangentSpace Iₘ (u n (g z))) : A (A ξ) = -ξ := (J n).apply_apply _ ξ
    let Dv : ℂ →L[ℝ] TangentSpace Iₘ (u n (g z)) :=
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (w n) HP z
    have hone : Dv 1 = Dn (deriv g z) := by
      have h' : Dv 1 = Dn (deriv g z * 1) := h 1
      rwa [mul_one] at h'
    exact (h I).trans
      ((Dn.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap) hcr hsq _).trans
        (congrArg A hone.symm))
  have hwL (n : ℕ) (z : ℂ) (hz : z.im = 0) : w n z ∈ range i := by
    apply huL n
    rw [mem_sphere_zero_iff_norm]
    have heq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
    change ‖x * (I - z) / (z + I)‖ = 1
    rw [norm_div, norm_mul, hxn, one_mul, norm_sub_rev, heq]
    exact norm_sub_I_div_norm_add_I_ofReal _
  have hF (n : ℕ) : ContDiffOn ℝ ∞ (e ∘ u n) D := contMDiffOn_iff_contDiffOn.1
    (he'.contMDiff.comp_contMDiffOn (hu n))
  have hchain (n : ℕ) (z : ℂ) (hz : z ∈ HP) :
      fderivWithin ℝ (e ∘ w n) HP z =
        (fderivWithin ℝ (e ∘ u n) D (g z)).comp (fderiv ℝ g z) :=
    (((hF n).differentiableOn (by simp) _ (hgm hz)).hasFDerivWithinAt.comp z
      ((hgA z (hgHP z hz)).differentiableAt.restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt
      hgm).fderivWithin (hHP z hz)
  obtain ⟨B, hB⟩ := hgrad
  have hwbd : ∀ K, IsCompact K → K ⊆ HP ∩ univ → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ w n) HP z‖ ≤ C := by
    intro K hK hKS
    have hd : ContinuousOn (fderiv ℝ g) K := fun z hz =>
      ((hgsm.contDiffAt (hO.mem_nhds (hgHP z (hKS hz).1))).continuousAt_fderiv
        (by simp)).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hd
    refine ⟨|B| * |C|, fun n z hz => ?_⟩
    rw [hchain n z (hKS hz).1]
    exact (opNorm_comp_le _ _).trans (mul_le_mul
      ((hB n _ (hgm (hKS hz).1)).trans (le_abs_self _))
      ((hC z hz).trans (le_abs_self _)) (norm_nonneg _) (by positivity))
  have hflat := exists_local_halfPlane_jets_of_embedded_gradient he he' hL hJ₀
    isOpen_univ (mem_univ (0 : ℂ)) (by simp) a
    (fun n => by simpa only [inter_univ] using hw n)
    (fun n z hz => hwCR n z hz.1) (fun n z _ hz => hwL n z hz)
    (fun k => hconv k (i a)) hwbd
    (by simpa only [inter_univ, HP, Function.comp_def] using
      he.continuous.continuousAt.tendsto.comp hwjoint)
  obtain ⟨R, hR, hchart⟩ := exists_eventual_smooth_chart_window
    (mem_extChartAt_source (i a)) hw hwjoint
  have hcx : c x = 0 := by simp [c]
  let Oc := {z : ℂ | x + z ≠ 0}
  have hOc : IsOpen Oc := (continuous_const.add continuous_id).isOpen_preimage _ isOpen_ne
  have hxx : x + x ≠ 0 := by
    simpa only [two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hxne
  have hxc : x ∈ Oc := hxx
  have hcA (z : ℂ) (hz : z ∈ Oc) : AnalyticAt ℂ c z :=
    (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      (analyticAt_const.add analyticAt_id) hz
  have hcsm : ContDiffOn ℝ ∞ c Oc := fun z hz =>
    ((hcA z hz).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  have hcm : MapsTo c D HP := fun z hz => im_I_mul_sub_div_add_nonneg
    ((mem_closedBall_zero_iff.1 hz).trans hxn.ge)
  have hsource := exists_local_jets_comp_source huniq isClosed_closedBall hHP hOc hxc hcsm hcx hcm
    ⟨R, hR, hchart.mono fun n hn => hn.2⟩ hflat
  obtain ⟨r, hr, hrOc⟩ := Metric.isOpen_iff.1 hOc x hxc
  have heq : ∀ᶠ n in atTop, EqOn
      ((extChartAt Iₘ (i a) ∘ w n) ∘ c) (extChartAt Iₘ (i a) ∘ u n) (D ∩ ball x r) :=
    Eventually.of_forall fun n z hz => by
      change extChartAt Iₘ (i a) (u n (g (c z))) = extChartAt Iₘ (i a) (u n z)
      rw [show g (c z) = z from mul_I_sub_I_mul_sub_div_add_div_add_I hxne (hrOc hz.2)]
  have hbase := exists_local_jets_congr hr heq hsource
  apply exists_local_canonical_jets_change_chart huniq (p := i a)
    (by rw [← ha]; exact mem_extChartAt_source (i a)) hvp hu hjoint hbase

end JainFirst.HigherConvergence
