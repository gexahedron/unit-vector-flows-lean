module

public import JainFirst.Unconditional.CrossBlock.Compactness.BoundaryPuncture
public import JainFirst.CompactnessG3cGlobalRemoval
public import JainFirst.RelativePrimitive
public import JainFirst.BoundaryBootstrapRemoval
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Removal of a boundary puncture, confined to a compact region of a noncompact target

Confined copies (package P3 of `research/agents/cross_block_bubbles/compactness/PLAN.md`) of

* `JainFirst.exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive`
  (`CompactnessG3cGlobalRemoval`);
* `JainFirst.exists_continuousOn_update_lagrangian_boundary_of_isClosed` (`RelativePrimitive`);
* `JainFirst.exists_smooth_lagrangian_boundary_filling_of_isClosed` (`BoundaryBootstrapRemoval`).

Neither the target nor the Lagrangian carrier is compact. The half-disc takes values in a compact
set `K`, the Lagrangian `range i` is closed, and a smooth embedding `e` of the target into a
finite-dimensional normed space is given. The embedding replaces the Whitney embedding of a compact
target and makes the target Hausdorff and second countable, so no such instances are assumed. The
bound on the derivative of the relative primitive is taken over the compact set
`e '' (range i ∩ K)`. The limit at the puncture lies on the Lagrangian and in `K`.
-/

@[expose] public noncomputable section

open Complex Filter Manifold MeasureTheory Metric Module Set TauCeti TopologicalSpace Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CrossBlock.Confined

variable {E F H G M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ F G}
  [I.Boundaryless] [I'.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  {u : ℂ → M} {x₀ : ℂ} {R : ℝ}

/-- Confined form of `JainFirst.exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive`:
continuous removal of a boundary puncture of a finite-area half-disc with values in a compact set
`K` and boundary on a closed Lagrangian, given a relative primitive near the image of a smooth
embedding into a finite-dimensional normed space. The limit lies on the Lagrangian and in `K`. -/
theorem exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive_confined
    (hω : form.IsNondegenerate) (hJ : form.Tames J) {i : N → M}
    (hL : hω.IsLagrangianEmbedding I' i) (hC : IsClosed (range i))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {e : M → V}
    (hemb : IsEmbedding e) (he : ContMDiff I 𝓘(ℝ, V) ∞ e) {K : Set M} (hK : IsCompact K)
    (hPrimitive : ∃ (U : Opens M) (W : Set V) (θ : V → V [⋀^Fin 1]→L[ℝ] ℝ),
      range i ⊆ U ∧ IsOpen W ∧ MapsTo e U W ∧ ContDiffOn ℝ ∞ θ W ∧
      (∀ x ∈ range i, θ (e x) = 0) ∧
      (∀ (x : M) (_ : x ∈ U) (v w : TangentSpace I x),
        extDeriv θ (e x) ![mfderiv I 𝓘(ℝ, V) e x v, mfderiv I 𝓘(ℝ, V) e x w] =
          form.eval₂ x v w)) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    (huK : MapsTo u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})) K) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧ q ∈ K := by
  classical
  obtain ⟨U, W, θ, hLU, hW, heW, hθ, hθL, hdθ⟩ := hPrimitive
  have hcompact : IsCompact (e '' (range i ∩ K)) :=
    (hK.inter_left hC).image he.continuous
  have hCW : (e '' (range i ∩ K)) ⊆ W :=
    image_subset_iff.2 (fun x hx ↦ heW (hLU hx.1))
  have hθD := hθ.continuousOn_fderiv_of_isOpen hW (by simp)
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn (hθD.mono hCW)
  let B' := |B| + 1
  let W₀ := W ∩ (fun v ↦ ‖fderiv ℝ θ v‖) ⁻¹' Iio B'
  have hW₀ : IsOpen W₀ := hθD.norm.isOpen_inter_preimage hW isOpen_Iio
  let U₀ := (U : Set M) ∩ e ⁻¹' W₀
  have hU₀ : IsOpen U₀ := U.isOpen.inter (hW₀.preimage he.continuous)
  have hL₀ : range i ∩ K ⊆ U₀ := fun x hx ↦ ⟨hLU hx.1, heW (hLU hx.1),
    (hB _ (mem_image_of_mem e hx)).trans_lt (by dsimp [B']; linarith [le_abs_self B])⟩
  have hnear := eventually_boundaryPuncture_mem_lagrangianNeighborhood_confined hJ hL hC
    hemb he hK hx₀ hR hu hCR huL henergy huK hU₀ hL₀
  rw [eventually_nhdsWithin_iff] at hnear
  obtain ⟨s, hs, hsmall⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  let r := min s R
  have hr : r ∈ Ioc 0 R := ⟨lt_min hs hR, min_le_right _ _⟩
  let O := ball x₀ r \ {x₀}
  let S := boundaryHalfPlane ∩ O
  have hO : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  have hsub : S ⊆ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}) :=
    inter_subset_inter_right _ (sdiff_subset_sdiff_left (ball_subset_ball hr.2))
  have hmap (z : ℂ) (hz : z ∈ S) : u z ∈ U₀ :=
    hsmall z (ball_subset_ball (min_le_left _ _) hz.2.1) ⟨hz.1, hz.2.2⟩
  let f := e ∘ u
  let g := boundaryAreaDensity form u boundaryHalfPlane
  have huS := hu.mono hsub
  have hf : ContDiffOn ℝ 2 f S :=
    contMDiffOn_iff_contDiffOn.mp
      ((he.of_le (by simp)).comp_contMDiffOn (huS.of_le (by norm_num)))
  have hg := continuousOn_boundaryAreaDensity_of_punctured_map (form := form)
    hO huS (fun z hz ↦ hCR z (hsub hz))
  have hfW : MapsTo f S W := fun z hz ↦ (hmap z hz).2.1
  have hηD (z : ℂ) (hz : z ∈ S) : ‖fderiv ℝ θ (f z)‖ ≤ B' :=
    (mem_Iio.1 (hmap z hz).2.2).le
  have hg0 (z : ℂ) (hz : z ∈ S) : 0 ≤ g z := by
    dsimp [g]
    rw [boundaryAreaDensity, hCR z (hsub hz)]
    by_cases hv : mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ) = 0
    · simp [hv]
    · exact ((SmoothTwoForm.tames_iff.mp hJ) _ _ hv).le
  have hgeq (z : ℂ) (hz : z ∈ S) :
      extDeriv θ (f z) ![fderivWithin ℝ f boundaryHalfPlane z 1,
        fderivWithin ℝ f boundaryHalfPlane z Complex.I] = g z := by
    have huniq : UniqueDiffOn ℝ S := (uniqueDiffOn_setOfPred_le_im 0).inter hO
    have hd := mfderivWithin_comp (u := univ) z
      (he.mdifferentiableAt (by simp)).mdifferentiableWithinAt
      (huS.mdifferentiableOn (by norm_num) z hz) (mapsTo_univ _ _)
      (huniq.uniqueMDiffOn z hz)
    rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin,
      fderivWithin_inter (hO.mem_nhds hz.2), mfderivWithin_inter (hO.mem_nhds hz.2)] at hd
    have hd' (v : ℂ) : fderivWithin ℝ f boundaryHalfPlane z v =
        mfderiv I 𝓘(ℝ, V) e (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z v) :=
      DFunLike.congr_fun hd (show TangentSpace 𝓘(ℝ, ℂ) z from v)
    rw [hd', hd']
    exact hdθ _ (hmap z hz).1 _ _
  obtain ⟨D, hD, hcompare⟩ :=
    exists_boundaryAmbient_deriv_sq_le_areaDensity_confined hJ hemb he hK
  have hL' (z : ℂ) (hz : z ∈ O) (him : z.im = 0) : θ (f z) = 0 :=
    hθL _ (huL z ⟨ball_subset_ball hr.2 hz.1, hz.2⟩ him)
  have hcompare' : ∀ z ∈ boundaryHalfPlane ∩ O,
      ‖fderivWithin ℝ (e ∘ u) boundaryHalfPlane z‖ ^ 2 ≤
        D * boundaryAreaDensity form u boundaryHalfPlane z :=
    fun z hz ↦ hcompare hO huS (fun z hz ↦ hCR z (hsub hz)) z hz (huK (hsub hz))
  have hH : {z : ℂ | x₀.im ≤ z.im} = boundaryHalfPlane := by simp [boundaryHalfPlane, hx₀]
  have hB' : 0 ≤ B' := by dsimp [B']; positivity
  obtain ⟨α, hα, hEuler⟩ := exists_boundaryHalfDisc_areaEuler_of_relativePrimitive
    (x₀ := x₀) (f := f) (η := θ) (g := g) hB' hD.le hW
    (by simpa only [hH, S, O] using hf) (hθ.of_le (by simp))
    (by simpa only [hH, S, O] using hfW) (by simpa only [hH, S, O, g] using hg)
    (by simpa only [hH, g] using
      henergy.mono_set (inter_subset_inter_right _ (ball_subset_ball hr.2)))
    (by simpa only [hH, S, O] using hg0)
    (fun z hz _ ↦ by simpa only [hH] using hgeq z (by simpa only [hH] using hz))
    (fun z hz hiz ↦ hL' z hz (hiz.trans hx₀))
    (by simpa only [hH, S, O] using hηD) (by simpa only [hH, S, O, g, f] using hcompare')
  refine exists_continuousOn_update_lagrangian_boundary_of_areaEuler_confined hJ hL hC
    hemb he hK hx₀ hR hu hCR huL henergy huK ⟨r, hr, α, hα, ?_⟩
  simpa only [hH, g] using hEuler

/-- Confined form of `JainFirst.exists_continuousOn_update_lagrangian_boundary_of_isClosed`:
on a symplectic manifold with a smooth embedding into a finite-dimensional normed space, a
finite-area `J`-holomorphic half-disc for a taming almost complex structure, with values in a
compact set `K`, punctured at a boundary point and with boundary on a closed embedded Lagrangian,
converges at the puncture to a point of the Lagrangian in `K` and extends continuously to the full
half-disc. The target is Hausdorff and second countable because it embeds in the normed space. -/
theorem exists_continuousOn_update_lagrangian_boundary_of_isClosed_confined
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : M → W}
    (he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e) {K : Set M} (hK : IsCompact K) {i : N → M}
    (hC : IsClosed (range i))
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    (huK : MapsTo u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})) K) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧ q ∈ K := by
  have : T2Space M := he.isEmbedding.t2Space
  have : SecondCountableTopology M := he.isEmbedding.secondCountableTopology
  have : Nonempty M := ⟨u x₀⟩
  exact exists_continuousOn_update_lagrangian_boundary_of_relativePrimitive_confined hω hJ hL hC
    he.isEmbedding he.contMDiff hK
    (exists_relativePrimitive_comp_isSmoothEmbedding hω hclosed hL he)
    hx₀ hR hu hCR huL henergy huK

/-- The punctured closed upper half-plane accumulates at each of its real points. -/
private theorem boundaryPuncture_nhdsWithin_neBot {x₀ : ℂ} (hx₀ : x₀.im = 0) :
    NeBot (𝓝[boundaryHalfPlane \ {x₀}] x₀) := by
  let ray (s : ℝ) := x₀ + (s : ℂ)
  have hray : Tendsto ray (𝓝[>] 0) (𝓝[boundaryHalfPlane \ {x₀}] x₀) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous ray).tendsto' 0 x₀ (by simp [ray])), ?_⟩
    exact eventually_mem_nhdsWithin.mono fun s hs ↦
      ⟨by simp [ray, boundaryHalfPlane, hx₀], by simpa [ray] using (mem_Ioi.1 hs).ne'⟩
  exact hray.neBot

/-- **Confined smooth boundary removal.** Confined form of
`JainFirst.exists_smooth_lagrangian_boundary_filling_of_isClosed`: a finite-area boundary puncture
with values in a compact set `K` of a symplectic target, with boundary on a closed embedded
Lagrangian, has a smooth filling on a smaller half-disc. The filling value lies on the Lagrangian
and in `K`. A smooth embedding of the target into a finite-dimensional normed space replaces the
Whitney embedding of a compact target; it also makes the target Hausdorff and second countable. -/
theorem exists_smooth_lagrangian_boundary_filling_of_isClosed_confined
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W] {e : M → W}
    (he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e) {K : Set M} (hK : IsCompact K) {i : N → M}
    (hC : IsClosed (range i))
    (hω : form.IsNondegenerate) (hclosed : form.IsClosed) (hJ : form.Tames J)
    (hL : hω.IsLagrangianEmbedding I' i) (hx₀ : x₀.im = 0) (hR : 0 < R)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})))
    (hCR : ∀ z ∈ boundaryHalfPlane ∩ (ball x₀ R \ {x₀}),
      mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
        J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)))
    (huL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = 0 → u z ∈ range i)
    (henergy : IntegrableOn (boundaryAreaDensity form u boundaryHalfPlane)
      (boundaryHalfPlane ∩ ball x₀ R))
    (huK : MapsTo u (boundaryHalfPlane ∩ (ball x₀ R \ {x₀})) K) :
    ∃ q ∈ range i, Tendsto u (𝓝[boundaryHalfPlane \ {x₀}] x₀) (𝓝 q) ∧
      ContinuousOn (Function.update u x₀ q) (boundaryHalfPlane ∩ ball x₀ R) ∧
      (∃ r ∈ Ioo 0 R,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Function.update u x₀ q)
          (boundaryHalfPlane ∩ ball x₀ r) ∧
        ∀ z ∈ boundaryHalfPlane ∩ ball x₀ r,
          mfderivWithin 𝓘(ℝ, ℂ) I (Function.update u x₀ q) boundaryHalfPlane z Complex.I =
            J (Function.update u x₀ q z)
              (mfderivWithin 𝓘(ℝ, ℂ) I (Function.update u x₀ q) boundaryHalfPlane z
                (1 : ℂ))) ∧
      q ∈ K := by
  obtain ⟨q, hq, hlim, -, hqK⟩ := exists_continuousOn_update_lagrangian_boundary_of_isClosed_confined
    he hK hC hω hclosed hJ hL hx₀ hR hu hCR huL henergy huK
  obtain ⟨q', hq', hlim', hc', hsmooth⟩ := exists_smooth_lagrangian_boundary_filling_of_tendsto
    hω hJ hL hx₀ hR hq hlim hu hCR huL henergy
  have := boundaryPuncture_nhdsWithin_neBot hx₀
  have : T2Space M := he.isEmbedding.t2Space
  have hqq : q' = q := tendsto_nhds_unique hlim' hlim
  exact ⟨q', hq', hlim', hc', hsmooth, by rw [hqq]; exact hqK⟩

end JainFirst.Unconditional.CrossBlock.Confined
