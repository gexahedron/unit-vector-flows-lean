module

public import JainFirst.UniformEllipticHalfPlane
public import JainFirst.UniformEllipticSource
public import JainFirst.CompactnessG3dDiscLimit
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.LinearAlgebra.Complex.Module

/-!
# Boundary derivative equicontinuity on the punctured closed disc

Cayley coordinates flatten the source boundary. The moving target charts are supplied by
the geometric half-plane theorem. A fixed inverse Cayley map transports the within
derivatives back to the disc and the filter is restricted to the punctured disc.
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
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold Iₘ ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

set_option maxHeartbeats 800000 in
/-- The boundary equicontinuity premise of varying-disc compactness follows from C³
convergence of the structures, locally uniform value convergence in the embedding, and
local bounds for its first derivatives off the exceptional finite set. -/
theorem equicontinuousWithinAt_embedded_fderivWithin_of_boundary_disc
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    {u : ℕ → ℂ → M} {Z : Finset ℂ} {w : ℂ → W}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u n) (closedBall 0 1))
    (hCR : ∀ n, ∀ z ∈ closedBall 0 1,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z (1 : ℂ)))
    (huL : ∀ n, MapsTo (u n) (sphere 0 1) (range i))
    (hconv : ∀ (p : M) y, y ∈ (extChartAt Iₘ p).target →
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    (hw : ContinuousOn w (closedBall 0 1 \ ↑Z))
    (hlim : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) w atTop (closedBall 0 1 \ ↑Z))
    (hbd : ∀ K, IsCompact K → K ⊆ closedBall 0 1 \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) (closedBall 0 1) z‖ ≤ C)
    {x : ℂ} (hx : x ∈ sphere (0 : ℂ) 1 \ ↑Z) :
    EquicontinuousWithinAt (fun n ↦ fderivWithin ℝ (e ∘ u n) (closedBall 0 1))
      (closedBall 0 1 \ ↑Z) x := by
  let D := closedBall (0 : ℂ) 1
  let P := D \ (Z : Set ℂ)
  let HP := boundaryHalfPlane
  have hxD : x ∈ D := sphere_subset_closedBall hx.1
  have hxP : x ∈ P := ⟨hxD, hx.2⟩
  have hxn : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx.1
  have hxne : x ≠ 0 := norm_ne_zero_iff.1 (hxn.symm ▸ one_ne_zero)
  have huniq : UniqueDiffOn ℝ D := uniqueDiffOn_convex (convex_closedBall _ _) (by
    rw [interior_closedBall _ one_ne_zero]
    exact ⟨0, mem_ball_self one_pos⟩)
  have hHP : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hF (n : ℕ) : ContDiffOn ℝ 2 (e ∘ u n) D := contMDiffOn_iff_contDiffOn.mp
    ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hu n).of_le (by norm_num)))
  have hwL : w x ∈ range (e ∘ i) := by
    have hc := isCompact_range (he.continuous.comp hL.isImmersion.contMDiff.continuous)
    exact hc.isClosed.mem_of_tendsto (hlim.tendsto_at hxP)
      (Eventually.of_forall fun n ↦ by
        obtain ⟨a, ha⟩ := huL n hx.1
        exact ⟨a, congrArg e ha⟩)
  obtain ⟨a, ha⟩ := hwL
  change e (i a) = w x at ha
  let g (z : ℂ) := x * (I - z) / (z + I)
  let c (z : ℂ) := I * (x - z) / (x + z)
  let O := {z : ℂ | z + I ≠ 0}
  have hO : IsOpen O := (continuous_id.add continuous_const).isOpen_preimage
    _ isOpen_ne
  have hgA (z : ℂ) (hz : z ∈ O) : AnalyticAt ℂ g z :=
    (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      (analyticAt_id.add analyticAt_const) hz
  have hgsm : ContDiffOn ℝ 3 g O := fun z hz ↦
    ((hgA z hz).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  have hgHP (z : ℂ) (hz : z ∈ HP) : z ∈ O := add_I_ne_zero_of_im_nonneg hz
  have hgm : MapsTo g HP D := fun z hz ↦ mem_closedBall_zero_iff.2
    (norm_mul_I_sub_div_add_I_le_one hxn.le hz)
  have hgsmHP : ContDiffOn ℝ 3 g HP := hgsm.mono hgHP
  have hg0 : g 0 = x := by simp [g, I_ne_zero]
  have hc0 : c x = 0 := by simp [c]
  let Ω := O ∩ g ⁻¹' (Z : Set ℂ)ᶜ
  have hΩ : IsOpen Ω := hgsm.continuousOn.isOpen_inter_preimage hO
    Z.finite_toSet.isClosed.isOpen_compl
  have h0Ω : (0 : ℂ) ∈ Ω := ⟨by simp [O], by
    change g 0 ∉ (Z : Set ℂ)
    rw [hg0]
    exact hx.2⟩
  have hgmP : MapsTo g (HP ∩ Ω) P := fun z hz ↦ ⟨hgm hz.1, hz.2.2⟩
  have hgt : Tendsto g (𝓝[HP ∩ Ω] 0) (𝓝[P] x) := by
    rw [← hg0]
    exact (hgsm.contDiffAt (hO.mem_nhds h0Ω.1)).continuousAt.continuousWithinAt
      |>.tendsto_nhdsWithin hgmP
  have hvals : Tendsto (fun p : ℕ × ℂ ↦ e (u p.1 (g p.2)))
      (atTop ×ˢ 𝓝[HP ∩ Ω] 0) (𝓝 (e (i a))) := by
    rw [ha]
    exact (tendsto_values_of_tendstoLocallyUniformlyOn hxP hlim (hw x hxP)).comp
      (tendsto_id.prodMap hgt)
  let v (n : ℕ) := u n ∘ g
  have hvsm (n : ℕ) : ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (v n) HP :=
    (hu n).comp hgsmHP.contMDiffOn hgm
  have hgdiff (z : ℂ) (hz : z ∈ HP) : DifferentiableAt ℂ g z :=
    (hgA z (hgHP z hz)).differentiableAt
  have hvCR (n : ℕ) (z : ℂ) (hz : z ∈ HP) :
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (v n) HP z I =
        J n (v n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (v n) HP z (1 : ℂ)) := by
    let Dn : ℂ →L[ℝ] TangentSpace Iₘ (u n (g z)) :=
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) D (g z)
    let A := (J n).toEndomorphism (u n (g z))
    have h := mfderivWithin_comp_complex_mul (hHP z hz) hgm (hgdiff z hz)
      ((hu n).mdifferentiableOn (by norm_num) _ (hgm hz))
    have hcr : Dn I = A (Dn 1) := hCR n _ (hgm hz)
    have hsq (ξ : TangentSpace Iₘ (u n (g z))) : A (A ξ) = -ξ := (J n).apply_apply _ ξ
    let Dv : ℂ →L[ℝ] TangentSpace Iₘ (u n (g z)) :=
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (v n) HP z
    have hone : Dv 1 = Dn (deriv g z) := by
      have h' : Dv 1 = Dn (deriv g z * 1) := h 1
      rwa [mul_one] at h'
    exact (h I).trans
      ((Dn.toLinearMap.apply_mul_I_eq_of_apply_I_eq (A := A.toLinearMap) hcr hsq _).trans
        (congrArg A hone.symm))
  have hvL (n : ℕ) (z : ℂ) (hz : z.im = 0) : v n z ∈ range i := by
    apply huL n
    rw [mem_sphere_zero_iff_norm]
    have heq : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz]
    change ‖x * (I - z) / (z + I)‖ = 1
    rw [norm_div, norm_mul, hxn, one_mul, norm_sub_rev, heq]
    exact norm_sub_I_div_norm_add_I_ofReal _
  have hchain (n : ℕ) (z : ℂ) (hz : z ∈ HP) :
      fderivWithin ℝ (e ∘ v n) HP z =
        (fderivWithin ℝ (e ∘ u n) D (g z)).comp (fderiv ℝ g z) :=
    (((hF n).differentiableOn (by norm_num) _ (hgm hz)).hasFDerivWithinAt.comp z
      ((hgdiff z hz).restrictScalars ℝ).hasFDerivAt.hasFDerivWithinAt hgm).fderivWithin
        (hHP z hz)
  have hvbd : ∀ K, IsCompact K → K ⊆ HP ∩ Ω → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ v n) HP z‖ ≤ C := by
    intro K hK hKS
    have hgK : ContinuousOn g K := hgsm.continuousOn.mono fun z hz ↦ (hKS hz).2.1
    obtain ⟨B, hB⟩ := hbd (g '' K) (hK.image_of_continuousOn hgK)
      (fun z hz ↦ by obtain ⟨y, hy, rfl⟩ := hz; exact hgmP (hKS hy))
    have hgD : ContinuousOn (fderiv ℝ g) K := fun z hz ↦
      ((hgsm.contDiffAt (hO.mem_nhds (hKS hz).2.1)).continuousAt_fderiv
        (by norm_num)).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hgD
    refine ⟨|B| * |C|, fun n z hz ↦ ?_⟩
    rw [hchain n z (hKS hz).1]
    exact (opNorm_comp_le _ _).trans (mul_le_mul
      ((hB n _ (mem_image_of_mem _ hz)).trans (le_abs_self _))
      ((hC z hz).trans (le_abs_self _)) (norm_nonneg _) (by positivity))
  have he := equicontinuousWithinAt_embedded_fderivWithin_of_boundary_halfPlane
    he he' hL hJ₀ hΩ h0Ω (by simp) a
    (fun n ↦ (hvsm n).mono inter_subset_left) (fun n z hz ↦ hvCR n z hz.1)
    (fun n z _ hz ↦ hvL n z hz) (hconv (i a)) hvbd hvals
  have hcx : x + x ≠ 0 := by
    simpa only [two_mul] using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hxne
  have hcA : AnalyticAt ℂ c x :=
    (analyticAt_const.mul (analyticAt_const.sub analyticAt_id)).div
      (analyticAt_const.add analyticAt_id) hcx
  have hcsm : ContDiffAt ℝ 2 c x :=
    (hcA.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hcm : MapsTo c D HP := fun z hz ↦ im_I_mul_sub_div_add_nonneg
    ((mem_closedBall_zero_iff.1 hz).trans hxn.ge)
  have hct : Tendsto c (𝓝[D] x) (𝓝[HP ∩ Ω] 0) := by
    rw [nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (hΩ.mem_nhds h0Ω)), ← hc0]
    exact hcsm.continuousAt.continuousWithinAt.tendsto_nhdsWithin hcm
  have hgc : ∀ᶠ z in 𝓝[D] x, g (c z) = z := by
    filter_upwards [nhdsWithin_le_nhds
      ((continuous_const.add continuous_id).continuousAt.eventually_ne hcx)] with z hz
    exact mul_I_sub_I_mul_sub_div_add_div_add_I hxne hz
  have hzeroHP : (0 : ℂ) ∈ HP := by change 0 ≤ (0 : ℂ).im; simp
  obtain ⟨B, hB⟩ := hvbd {0} isCompact_singleton
    (singleton_subset_iff.2 ⟨hzeroHP, h0Ω⟩)
  have hout := equicontinuousWithinAt_fderivWithin_of_source_inverse
    (f := fun n ↦ e ∘ u n) (D := D) (S := HP) (T := HP ∩ Ω) (B := B) hxD huniq
    (fun n ↦ contMDiffOn_iff_contDiffOn.mp
      ((he'.contMDiff.of_le (by simp)).comp_contMDiffOn ((hvsm n).of_le (by norm_num)))
      |>.differentiableOn_one)
    hcsm hc0 hcm hgc hct he (fun n ↦ hB n 0 rfl)
  rw [Metric.uniformity_basis_dist.equicontinuousWithinAt_iff_right] at hout ⊢
  exact fun ε hε ↦ (hout ε hε).filter_mono (nhdsWithin_mono x sdiff_subset)

/-- The full derivative equicontinuity input of embedded disc compactness. Interior
points use the fixed-chart estimate, and boundary points use converging adapted charts.
The derivatives are taken within the closed disc and the filter omits the finite set. -/
theorem equicontinuousOn_embedded_fderivWithin_of_varying_discs
    {e : M → W} (he : IsEmbedding e) (he' : IsImmersion Iₘ 𝓘(ℝ, W) ∞ e)
    {form : SmoothTwoForm Iₘ M} {hω : form.IsNondegenerate} {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i)
    {J : ℕ → SmoothAlmostComplexStructure Iₘ M}
    {J₀ : SmoothAlmostComplexStructure Iₘ M} (hJ₀ : form.Tames J₀)
    {u : ℕ → ℂ → M} {Z : Finset ℂ} {w : ℂ → W}
    (hu : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) Iₘ 3 (u n) (closedBall 0 1))
    (hCR : ∀ n, ∀ z ∈ closedBall 0 1,
      mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z I =
        J n (u n z) (mfderivWithin 𝓘(ℝ, ℂ) Iₘ (u n) (closedBall 0 1) z (1 : ℂ)))
    (huL : ∀ n, MapsTo (u n) (sphere 0 1) (range i))
    (hconv : ∀ (p : M) y, y ∈ (extChartAt Iₘ p).target →
      TendstoContDiffAt ℝ 3 (fun n ↦ (J n).inChart p) (J₀.inChart p) atTop y)
    (hw : ContinuousOn w (closedBall 0 1 \ ↑Z))
    (hwM : MapsTo w (closedBall 0 1 \ ↑Z) (range e))
    (hlim : TendstoLocallyUniformlyOn (fun n ↦ e ∘ u n) w atTop (closedBall 0 1 \ ↑Z))
    (hbd : ∀ K, IsCompact K → K ⊆ closedBall 0 1 \ ↑Z → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ u n) (closedBall 0 1) z‖ ≤ C) :
    EquicontinuousOn (fun n ↦ fderivWithin ℝ (e ∘ u n) (closedBall 0 1))
      (closedBall 0 1 \ ↑Z) := by
  intro x hx
  by_cases hxi : x ∈ interior (closedBall (0 : ℂ) 1)
  · exact equicontinuousWithinAt_embedded_fderivWithin_of_interior_disc he he' hu hCR
      (fun p y hy ↦ (hconv p y hy).of_le (by decide : 1 ≤ 3)) hw hwM hlim hbd ⟨hxi, hx.2⟩
  · have hxs : x ∈ sphere (0 : ℂ) 1 := mem_sphere.2
      (le_antisymm (mem_closedBall.1 hx.1) (le_of_not_gt fun h ↦ hxi (by
        rw [interior_closedBall _ one_ne_zero]
        exact mem_ball.2 h)))
    exact equicontinuousWithinAt_embedded_fderivWithin_of_boundary_disc he he' hL hJ₀
      hu hCR huL hconv hw hlim hbd ⟨hxs, hx.2⟩

end JainFirst.HigherConvergence
