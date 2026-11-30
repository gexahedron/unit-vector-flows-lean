module

public import JainFirst.NativeStripGraphWithin
public import JainFirst.OnePointRealAxis
public import JainFirst.BoundaryBootstrapRemoval
import all JainFirst.StableExtraction3Source
import all JainFirst.LagrangianBoundaryEnergy
import Mathlib.Analysis.Complex.Convex

/-!
# Finite-area boundary filling for the actual strip-time equation

In the half-plane coordinate, the graph boundary lies in the compact real
axis times the actual vertical brane. Both the lower time and the reflected
upper time are retained by allowing a real affine function of height.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "S²" => OnePoint ℂ
local notation "HP" => boundaryHalfPlane

private theorem halfPlane_punctured_neBot {z : ℂ} (hz : z.im = 0) :
    (𝓝[HP \ {z}] z).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.1
  apply Metric.mem_closure_iff.2
  intro r hr
  let w := z + (r / 2) • Complex.I
  have hwi : w.im = r / 2 := by
    simp [w, hz, Complex.real_smul]
  have hwn : w ≠ z := by
    intro h
    rw [h, hz] at hwi
    linarith
  have hw : w ∈ HP := by
    change 0 ≤ w.im
    rw [hwi]
    exact (half_pos hr).le
  refine ⟨w, ⟨hw, hwn⟩, ?_⟩
  rw [dist_comm, dist_eq_norm, show w - z = (r / 2) • Complex.I by dsimp [w]; abel,
    norm_smul, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
  exact half_lt_self hr

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  {form : SmoothTwoForm I M} (D : StripData form) {j : N → M}

/-- A closed half-plane puncture in the actual time-dependent homogeneous
strip equation is smoothly removable. The filling lies on the same brane
at the puncture and solves the literal original equation within the half-plane. -/
theorem exists_nativeStripTime_boundary_filling
    (hω : form.IsSymplectic) (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (a b : ℝ) {u : ℂ → M} {z₀ : ℂ} (hz₀ : z₀.im = 0) {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn Iℂ I 3 u (HP ∩ (ball z₀ R \ {z₀})))
    (hCR : ∀ z ∈ HP ∩ (ball z₀ R \ {z₀}), mfderivWithin Iℂ I u HP z Complex.I =
      D.complexStructure.freezeSmooth (a + b * z.im) (u z) (mfderivWithin Iℂ I u HP z (1 : ℂ)))
    (huL : ∀ z ∈ ball z₀ R \ {z₀}, z.im = 0 → u z ∈ range j)
    (harea : IntegrableOn (boundaryAreaDensity form u HP) (HP ∩ ball z₀ R)) :
    ∃ q ∈ range j, Tendsto u (𝓝[HP \ {z₀}] z₀) (𝓝 q) ∧
      ∃ r ∈ Ioo 0 R,
        ContMDiffOn Iℂ I ∞ (Function.update u z₀ q) (HP ∩ ball z₀ r) ∧
        ∀ z ∈ HP ∩ ball z₀ r, mfderivWithin Iℂ I (Function.update u z₀ q) HP z Complex.I =
          D.complexStructure.freezeSmooth (a + b * z.im) (Function.update u z₀ q z)
            (mfderivWithin Iℂ I (Function.update u z₀ q) HP z (1 : ℂ)) := by
  classical
  obtain ⟨τ₀, hτ₀⟩ := exists_nativeStripTime_compactification z₀
  let τ : C^∞⟮Iℂ, S²; 𝓘(ℝ), ℝ⟯ :=
    ⟨fun x ↦ a + b * τ₀ x, contMDiff_const.add (contMDiff_const.mul τ₀.contMDiff)⟩
  obtain ⟨r₀, hr₀, hτr⟩ := Metric.mem_nhds_iff.1 hτ₀
  let r := min R r₀ / 2
  have hr : 0 < r := half_pos (lt_min hR hr₀)
  have hrR : r < R := (half_lt_self (lt_min hR hr₀)).trans_le (min_le_left _ _)
  have hrτ : r < r₀ := (half_lt_self (lt_min hR hr₀)).trans_le (min_le_right _ _)
  have htime (z : ℂ) (hz : z ∈ ball z₀ r) : τ (z : S²) = a + b * z.im := by
    change a + b * τ₀ (z : S²) = _
    rw [hτr (ball_subset_ball hrτ.le hz)]
  let U := HP ∩ (ball z₀ r \ {z₀})
  have hUR : U ⊆ HP ∩ (ball z₀ R \ {z₀}) := fun _ hz ↦
    ⟨hz.1, ball_subset_ball hrR.le hz.2.1, hz.2.2⟩
  have hD : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hder (z : ℂ) (hz : z ∈ U) : MDifferentiableWithinAt Iℂ I u HP z := by
    apply (((hu.mono hUR) z hz).mdifferentiableWithinAt (by norm_num)).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz.2))
  let g (z : ℂ) : S² × M := ((z : S²), u z)
  have hcoe : ContMDiff Iℂ Iℂ ∞ ((↑) : ℂ → S²) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hg : ContMDiffOn Iℂ ((Iℂ).prod I) 3 g U :=
    (hcoe.of_le (by simp)).contMDiffOn.prodMk (hu.mono hUR)
  let J := nativeStripTimeGraphStructure D τ
  have hCRg (z : ℂ) (hz : z ∈ U) : mfderivWithin Iℂ ((Iℂ).prod I) g HP z Complex.I =
      J (g z) (mfderivWithin Iℂ ((Iℂ).prod I) g HP z (1 : ℂ)) :=
    (nativeStripGraphWithin_equation_iff D τ (htime z hz.2.1) (hD z hz.1) (hder z hz)).2
      (hCR z (hUR hz))
  let S := HP ∩ ball z₀ r
  have hHP : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hK : IsCompact (HP ∩ closedBall z₀ r) :=
    (isCompact_closedBall _ _).of_isClosed_subset (hHP.inter isClosed_closedBall) inter_subset_right
  have harea₁ : IntegrableOn (boundaryAreaDensity OnePoint.fubiniStudyForm
      ((↑) : ℂ → S²) HP) S :=
    ((StableExtraction.continuousOn_boundaryAreaDensity OnePoint.fubiniStudyForm hD
      (hcoe.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn).mono inter_subset_left).integrableOn_compact
      hK |>.mono_set (inter_subset_inter_right _ ball_subset_closedBall)
  have hareaG : IntegrableOn (boundaryAreaDensity (OnePoint.fubiniStudyForm.prod form) g HP) S := by
    apply (harea₁.add (harea.mono_set (inter_subset_inter_right _ (ball_subset_ball hrR.le)))).congr
    have hne : ∀ᵐ z ∂volume, z ≠ z₀ := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem (hHP.measurableSet.inter measurableSet_ball),
      ae_mono (Measure.restrict_le_self (s := S)) hne] with z hz hz'
    exact (nativeStripGraphWithin_areaDensity (form := form) (hD z hz.1)
      (hder z ⟨hz.1, hz.2, hz'⟩)).symm
  let k := Prod.map onePointRealAxis j
  have hk : (OnePoint.isSymplectic_fubiniStudyForm.prod hω).isNondegenerate.IsLagrangianEmbedding
      ((𝓘(ℝ)).prod I') k := onePointRealAxis_lagrangian.prodMap hL
  have hgL (z : ℂ) (hz : z ∈ ball z₀ r \ {z₀}) (hzi : z.im = 0) : g z ∈ range k := by
    obtain ⟨x, hx⟩ := onePointRealAxis_mem_range hzi
    obtain ⟨y, hy⟩ := huL z ⟨ball_subset_ball hrR.le hz.1, hz.2⟩ hzi
    exact ⟨(x, y), Prod.ext hx hy⟩
  obtain ⟨q, hqL, hq, _, s, hs, hsm, hqCR⟩ :=
    exists_smooth_lagrangian_boundary_filling_of_isClosed
      (OnePoint.isSymplectic_fubiniStudyForm.prod hω).isNondegenerate
      (OnePoint.isSymplectic_fubiniStudyForm.prod hω).isClosed
      (nativeStripTimeGraphStructure_tames D τ) hk hz₀ hr hg hCRg hgL hareaG
  let : (𝓝[HP \ {z₀}] z₀).NeBot := halfPlane_punctured_neBot hz₀
  have hq₁ : q.1 = (z₀ : S²) := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp hq)
    ((OnePoint.continuous_coe.tendsto z₀).mono_left nhdsWithin_le_nhds)
  have hq₂ : q.2 ∈ range j := by
    obtain ⟨p, hp⟩ := hqL
    exact ⟨p.2, congrArg Prod.snd hp⟩
  let v := Function.update u z₀ q.2
  have hupdate : Function.update g z₀ q = fun z : ℂ ↦ ((z : S²), v z) := by
    funext z
    by_cases hz : z = z₀
    · subst z
      simp [v, ← hq₁]
    · simp [g, v, Function.update_of_ne hz]
  rw [hupdate] at hsm
  have hv : ContMDiffOn Iℂ I ∞ v (HP ∩ ball z₀ s) := contMDiff_snd.comp_contMDiffOn hsm
  refine ⟨q.2, hq₂, continuous_snd.continuousAt.tendsto.comp hq,
    s, ⟨hs.1, hs.2.trans hrR⟩, hv, ?_⟩
  intro z hz
  have hd : MDifferentiableWithinAt Iℂ I v HP z :=
    ((hv z hz).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2)))
  have he := hqCR z hz
  rw [hupdate] at he
  exact (nativeStripGraphWithin_equation_iff D τ (htime z (ball_subset_ball hs.2.le hz.2))
    (hD z hz.1) hd).1 he

end JainFirst.Floer
