module

public import JainFirst.Unconditional.CrossBlock.Compactness.Basic
public import JainFirst.Unconditional.CrossBlock.Compactness.PunctureLimit
public import JainFirst.Unconditional.CrossBlock.Compactness.BoundaryRemoval
public import JainFirst.HomogeneousStripFilledLimit
import all JainFirst.HomogeneousStripFilledLimit
import all JainFirst.HomogeneousStripClosedLimit
import all JainFirst.NativeStripClosedEdgeFilling
import all JainFirst.NativeStripBoundaryFilling
import all JainFirst.StableExtraction3Source
import all JainFirst.StripBubble3Boundary
import all JainFirst.StableExtractionReparametrize
import all JainFirst.StripCompactnessRescaling
import all JainFirst.LagrangianBoundaryEnergy
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all TauCeti.Geometry.Manifold.Instances.OnePoint.Tangent.Basic
import Mathlib.Analysis.Complex.Convex
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Fillings of strip limits with values in a compact region

Package P5a (second half) of `research/agents/cross_block_bubbles/compactness/PLAN.md`.

Confined copies of `NativeStripInteriorFilling:37`, `NativeStripBoundaryFilling:65`,
`NativeStripClosedEdgeFilling:68` and `HomogeneousStripFilledLimit:111`. The base proofs fill a puncture of the
time-dependent strip equation through the graph `z ↦ (z, u z)` in `OnePoint ℂ × M`, and apply the compact-target
removal theorems to that graph. Here the target `M` is not compact:

* the graph takes values in the compact set `univ ×ˢ K` of `OnePoint ℂ × M`, where `K` is a compact set containing
  the values of the map;
* the product `OnePoint ℂ × M` has the smooth embedding of `exists_onePoint_prod_embedding` (package P0), the
  Whitney embedding of the sphere times the given smooth embedding `e` of `M`;
* the removal theorems are the confined ones of packages P2 (`exists_contMDiffOn_update_of_finite_area_confined`)
  and P3 (`exists_smooth_lagrangian_boundary_filling_of_isClosed_confined`); the latter needs the closedness of the
  graph label `range (Prod.map onePointRealAxis j)`, which follows from the closedness of `range j`;
* the filled value lies in `K` (from the confined removal theorems), so the filled limit takes values in `K`.

Otherwise the proofs are the base proofs.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace JainFirst.Unconditional.CrossBlock.Confined

open JainFirst.Floer StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false

local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "S²" => OnePoint ℂ
local notation "HP" => boundaryHalfPlane
local notation "U" => (Complex.im ⁻¹' Ioo (0 : ℝ) 1)

section Graph

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  {form : SmoothTwoForm I M} (D : StripData form)

/-- `NativeStripInteriorFilling:37`, confined: a finite-area puncture of the actual strip-time-dependent
homogeneous equation, with values in a compact set `K`, is smoothly removable on a smaller ball; the filled value
lies in `K`. The graph in `OnePoint ℂ × M` takes values in `univ ×ˢ K`. -/
theorem exists_nativeStripTime_interior_filling_confined
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e) {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) {u : ℂ → M} {z₀ : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn Iℂ I 3 u (ball z₀ R \ {z₀}))
    (hCR : ∀ z ∈ ball z₀ R \ {z₀}, mfderiv Iℂ I u z Complex.I =
      D.complexStructure.freezeSmooth z.im (u z) (mfderiv Iℂ I u z (1 : ℂ)))
    (harea : IntegrableOn (boundaryAreaDensity form u univ) (ball z₀ R \ {z₀}))
    (huK : MapsTo u (ball z₀ R \ {z₀}) K) :
    ∃ r ∈ Ioo 0 R, ∃ q ∈ K, Tendsto u (𝓝[≠] z₀) (𝓝 q) ∧
      let v := Function.update u z₀ q
      ContMDiffOn Iℂ I ∞ v (ball z₀ r) ∧
        ∀ z ∈ ball z₀ r, mfderiv Iℂ I v z Complex.I =
          D.complexStructure.freezeSmooth z.im (v z) (mfderiv Iℂ I v z (1 : ℂ)) := by
  classical
  obtain ⟨n, e', he'emb, he'imm⟩ := exists_onePoint_prod_embedding he.isEmbedding he.isImmersion
  obtain ⟨τ, hτ⟩ := exists_nativeStripTime_compactification z₀
  obtain ⟨r₀, hr₀, hτr⟩ := Metric.mem_nhds_iff.1 hτ
  let r := min R r₀ / 2
  have hr : 0 < r := half_pos (lt_min hR hr₀)
  have hrR : r < R := (half_lt_self (lt_min hR hr₀)).trans_le (min_le_left _ _)
  have hrτ : r < r₀ := (half_lt_self (lt_min hR hr₀)).trans_le (min_le_right _ _)
  have htime (z : ℂ) (hz : z ∈ ball z₀ r) : τ (z : S²) = z.im :=
    hτr (ball_subset_ball hrτ.le hz)
  let V := ball z₀ r \ {z₀}
  have hV : IsOpen V := isOpen_ball.sdiff isClosed_singleton
  have hVR : V ⊆ ball z₀ R \ {z₀} := fun _ hz ↦ ⟨ball_subset_ball hrR.le hz.1, hz.2⟩
  let g (z : ℂ) : S² × M := ((z : S²), u z)
  have hcoe : ContMDiff Iℂ Iℂ ∞ ((↑) : ℂ → S²) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hg : ContMDiffOn Iℂ ((Iℂ).prod I) 3 g V :=
    (hcoe.of_le (by simp)).contMDiffOn.prodMk (hu.mono hVR)
  have hder (z : ℂ) (hz : z ∈ V) : MDifferentiableAt Iℂ I u z :=
    ((hu.mono hVR).contMDiffAt (hV.mem_nhds hz)).mdifferentiableAt (by norm_num)
  let J := nativeStripTimeGraphStructure D τ
  have hCRg (z : ℂ) (hz : z ∈ V) : mfderiv Iℂ ((Iℂ).prod I) g z Complex.I =
      J (g z) (mfderiv Iℂ ((Iℂ).prod I) g z (1 : ℂ)) :=
    (nativeStripGraph_equation_iff D τ (htime z hz.1) (hder z hz)).2 (hCR z (hVR hz))
  have harea₁ : IntegrableOn (boundaryAreaDensity OnePoint.fubiniStudyForm
      ((↑) : ℂ → S²) univ) V :=
    (StableExtraction.continuousOn_boundaryAreaDensity OnePoint.fubiniStudyForm
      uniqueDiffOn_univ (hcoe.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn).mono
        (subset_univ (closedBall z₀ r)) |>.integrableOn_compact (isCompact_closedBall _ _) |>.mono_set
          (fun _ hz ↦ ball_subset_closedBall hz.1)
  have hareaG : IntegrableOn (boundaryAreaDensity (OnePoint.fubiniStudyForm.prod form) g univ) V := by
    apply (harea₁.add (harea.mono_set hVR)).congr
    exact ae_restrict_of_forall_mem hV.measurableSet fun z hz ↦
      (nativeStripGraph_areaDensity (form := form) (hder z hz)).symm
  -- confinement: the graph takes values in the compact set `univ ×ˢ K`
  have hgK : MapsTo g V ((univ : Set S²) ×ˢ K) := fun z hz ↦ ⟨mem_univ _, huK (hVR hz)⟩
  obtain ⟨q, hqK, hq, hsm, hqCR⟩ := exists_contMDiffOn_update_of_finite_area_confined
    he'emb he'imm.contMDiff (isCompact_univ.prod hK)
    (OnePoint.isSymplectic_fubiniStudyForm.prod hω) (nativeStripTimeGraphStructure_tames D τ)
    hr hg hCRg hareaG hgK
  have hq₁ : q.1 = (z₀ : S²) := tendsto_nhds_unique
    (continuous_fst.continuousAt.tendsto.comp hq)
    ((OnePoint.continuous_coe.tendsto z₀).mono_left nhdsWithin_le_nhds)
  let v := Function.update u z₀ q.2
  have hupdate : Function.update g z₀ q = fun z : ℂ ↦ ((z : S²), v z) := by
    funext z
    by_cases hz : z = z₀
    · subst z
      exact by simp [v, ← hq₁]
    · simp [g, v, Function.update_of_ne hz]
  change ContMDiffOn Iℂ ((Iℂ).prod I) ∞ (Function.update g z₀ q) (ball z₀ r) at hsm
  rw [hupdate] at hsm
  have hv : ContMDiffOn Iℂ I ∞ v (ball z₀ r) := contMDiff_snd.comp_contMDiffOn hsm
  refine ⟨r, ⟨hr, hrR⟩, q.2, hqK.2, continuous_snd.continuousAt.tendsto.comp hq, hv, ?_⟩
  intro z hz
  have hq' := hqCR z hz
  change mfderiv Iℂ ((Iℂ).prod I) (Function.update g z₀ q) z Complex.I =
    J (Function.update g z₀ q z) (mfderiv Iℂ ((Iℂ).prod I) (Function.update g z₀ q) z (1 : ℂ)) at hq'
  rw [hupdate] at hq'
  exact (nativeStripGraph_equation_iff D τ (htime z hz)
    ((hv.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))).1 hq'

variable {F H' N : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {j : N → M}

/-- `NativeStripBoundaryFilling:65`, confined: a closed half-plane puncture of the actual time-dependent
homogeneous equation, with values in a compact set `K` and boundary on a closed Lagrangian `range j`, is smoothly
removable; the filled value lies on the brane and in `K`. The graph label `range (Prod.map onePointRealAxis j)` is
closed and the graph takes values in `univ ×ˢ K`. -/
theorem exists_nativeStripTime_boundary_filling_confined [FiniteDimensional ℝ W]
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e) {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hC : IsClosed (range j))
    (a b : ℝ) {u : ℂ → M} {z₀ : ℂ} (hz₀ : z₀.im = 0) {R : ℝ} (hR : 0 < R)
    (hu : ContMDiffOn Iℂ I 3 u (HP ∩ (ball z₀ R \ {z₀})))
    (hCR : ∀ z ∈ HP ∩ (ball z₀ R \ {z₀}), mfderivWithin Iℂ I u HP z Complex.I =
      D.complexStructure.freezeSmooth (a + b * z.im) (u z) (mfderivWithin Iℂ I u HP z (1 : ℂ)))
    (huL : ∀ z ∈ ball z₀ R \ {z₀}, z.im = 0 → u z ∈ range j)
    (harea : IntegrableOn (boundaryAreaDensity form u HP) (HP ∩ ball z₀ R))
    (huK : MapsTo u (HP ∩ (ball z₀ R \ {z₀})) K) :
    ∃ q ∈ range j, Tendsto u (𝓝[HP \ {z₀}] z₀) (𝓝 q) ∧ q ∈ K ∧
      ∃ r ∈ Ioo 0 R,
        ContMDiffOn Iℂ I ∞ (Function.update u z₀ q) (HP ∩ ball z₀ r) ∧
        ∀ z ∈ HP ∩ ball z₀ r, mfderivWithin Iℂ I (Function.update u z₀ q) HP z Complex.I =
          D.complexStructure.freezeSmooth (a + b * z.im) (Function.update u z₀ q z)
            (mfderivWithin Iℂ I (Function.update u z₀ q) HP z (1 : ℂ)) := by
  classical
  obtain ⟨n, e', he'emb, he'imm⟩ := exists_onePoint_prod_embedding he.isEmbedding he.isImmersion
  have he' : IsSmoothEmbedding ((Iℂ).prod I) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × W) ∞ e' :=
    ⟨he'imm, he'emb⟩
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
  let V := HP ∩ (ball z₀ r \ {z₀})
  have hVR : V ⊆ HP ∩ (ball z₀ R \ {z₀}) := fun _ hz ↦
    ⟨hz.1, ball_subset_ball hrR.le hz.2.1, hz.2.2⟩
  have hD : UniqueDiffOn ℝ HP := uniqueDiffOn_setOfPred_le_im 0
  have hder (z : ℂ) (hz : z ∈ V) : MDifferentiableWithinAt Iℂ I u HP z := by
    apply (((hu.mono hVR) z hz).mdifferentiableWithinAt (by norm_num)).mono_of_mem_nhdsWithin
    exact inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds ((isOpen_ball.sdiff isClosed_singleton).mem_nhds hz.2))
  let g (z : ℂ) : S² × M := ((z : S²), u z)
  have hcoe : ContMDiff Iℂ Iℂ ∞ ((↑) : ℂ → S²) := by
    simpa using ((OnePoint.contMDiff_coe (𝕜 := ℂ)).restrictScalars ℝ).of_le
      (show (∞ : ℕ∞ω) ≤ ω from le_top)
  have hg : ContMDiffOn Iℂ ((Iℂ).prod I) 3 g V :=
    (hcoe.of_le (by simp)).contMDiffOn.prodMk (hu.mono hVR)
  let J := nativeStripTimeGraphStructure D τ
  have hCRg (z : ℂ) (hz : z ∈ V) : mfderivWithin Iℂ ((Iℂ).prod I) g HP z Complex.I =
      J (g z) (mfderivWithin Iℂ ((Iℂ).prod I) g HP z (1 : ℂ)) :=
    (nativeStripGraphWithin_equation_iff D τ (htime z hz.2.1) (hD z hz.1) (hder z hz)).2
      (hCR z (hVR hz))
  let S := HP ∩ ball z₀ r
  have hHP : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hKS : IsCompact (HP ∩ closedBall z₀ r) :=
    (isCompact_closedBall _ _).of_isClosed_subset (hHP.inter isClosed_closedBall) inter_subset_right
  have harea₁ : IntegrableOn (boundaryAreaDensity OnePoint.fubiniStudyForm
      ((↑) : ℂ → S²) HP) S :=
    ((StableExtraction.continuousOn_boundaryAreaDensity OnePoint.fubiniStudyForm hD
      (hcoe.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn).mono inter_subset_left).integrableOn_compact
      hKS |>.mono_set (inter_subset_inter_right _ ball_subset_closedBall)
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
  -- the graph label is closed: the compact real axis times the closed label `range j`
  have hkC : IsClosed (range k) := by
    rw [range_prodMap]
    exact (isCompact_range onePointRealAxis_contMDiff.continuous).isClosed.prod hC
  have hgL (z : ℂ) (hz : z ∈ ball z₀ r \ {z₀}) (hzi : z.im = 0) : g z ∈ range k := by
    obtain ⟨x, hx⟩ := onePointRealAxis_mem_range hzi
    obtain ⟨y, hy⟩ := huL z ⟨ball_subset_ball hrR.le hz.1, hz.2⟩ hzi
    exact ⟨(x, y), Prod.ext hx hy⟩
  -- confinement: the graph takes values in the compact set `univ ×ˢ K`
  have hgK : MapsTo g V ((univ : Set S²) ×ˢ K) := fun z hz ↦ ⟨mem_univ _, huK (hVR hz)⟩
  obtain ⟨q, hqL, hq, _, ⟨s, hs, hsm, hqCR⟩, hqK⟩ :=
    exists_smooth_lagrangian_boundary_filling_of_isClosed_confined he' (isCompact_univ.prod hK) hkC
      (OnePoint.isSymplectic_fubiniStudyForm.prod hω).isNondegenerate
      (OnePoint.isSymplectic_fubiniStudyForm.prod hω).isClosed
      (nativeStripTimeGraphStructure_tames D τ) hk hz₀ hr hg hCRg hgL hareaG hgK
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
  refine ⟨q.2, hq₂, continuous_snd.continuousAt.tendsto.comp hq, hqK.2,
    s, ⟨hs.1, hs.2.trans hrR⟩, hv, ?_⟩
  intro z hz
  have hd : MDifferentiableWithinAt Iℂ I v HP z :=
    ((hv z hz).mdifferentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (isOpen_ball.mem_nhds hz.2)))
  have he₂ := hqCR z hz
  rw [hupdate] at he₂
  exact (nativeStripGraphWithin_equation_iff D τ (htime z (ball_subset_ball hs.2.le hz.2))
    (hD z hz.1) hd).1 he₂

end Graph

section Edge

variable {E H M W F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {form : SmoothTwoForm I M} {D : StripData form} {j : N → M}

/-- `NativeStripClosedEdgeFilling:68`, confined: an isolated point on the actual lower or upper strip boundary of a
limit with values in a compact set `K` has a smooth filling on the original closed strip. The filled value lies on
the labelled brane and in `K`. -/
theorem exists_nativeStrip_closedEdge_filling_confined
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e) {K : Set M} (hK : IsCompact K)
    (hω : form.IsSymplectic) (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j)
    (hC : IsClosed (range j))
    (Z : Finset ℂ) {v : ℂ → M} {p : ℂ} (upper : Bool)
    (hp : p.im = if upper then 1 else 0)
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip \ (Z : Set ℂ)))
    (hCR : ∀ z ∈ complexStrip \ (Z : Set ℂ),
      mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z Complex.I =
        D.complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z (1 : ℂ)))
    (htrace : ∀ z ∈ complexStrip \ (Z : Set ℂ),
      z.im = (if upper then 1 else 0) → v z ∈ range j)
    (harea : IntegrableOn (boundaryAreaDensity form v (complexStrip \ (Z : Set ℂ)))
      (complexStrip \ (Z : Set ℂ)))
    (hvK : ∀ z ∈ complexStrip \ (Z : Set ℂ), v z ∈ K) :
    ∃ q ∈ range j, q ∈ K ∧ ∃ r > 0,
      ContMDiffOn Iℂ I ∞ (Function.update v p q) (complexStrip ∩ ball p r) := by
  let S := complexStrip \ (Z : Set ℂ)
  let g := boundaryAffine upper 0 1
  let x := g p
  have hgi : Involutive g := closedLimit_edge_involutive upper
  have hg := closedLimit_edge_contDiff upper
  have hgI : Isometry g := closedEdgeFilling_isometry upper
  have hx : x.im = 0 := by
    change (boundaryAffine upper 0 1 p).im = 0
    rw [closedLimit_edge_im, hp]
    cases upper <;> simp
  let G : ℂ ≃ₜ ℂ :=
    { toEquiv := { toFun := g, invFun := g, left_inv := hgi, right_inv := hgi }
      continuous_toFun := hg.continuous
      continuous_invFun := hg.continuous }
  let T := g ⁻¹' (Z.erase p : Set ℂ)ᶜ ∩ {z : ℂ | z.im < 1 / 2}
  have hT : IsOpen T := ((Z.erase p).finite_toSet.isClosed.isOpen_compl.preimage
    hg.continuous).inter (isOpen_lt continuous_im continuous_const)
  have hxin : x ∈ T := ⟨by change g (g p) ∉ Z.erase p; rw [hgi p]; simp,
    by change x.im < 1 / 2; rw [hx]; norm_num⟩
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.1 hT x hxin
  let B := ball x R \ {x}
  let Wd := HP ∩ B
  have hB : IsOpen B := isOpen_ball.sdiff isClosed_singleton
  have hWm : MeasurableSet Wd := (isClosed_le continuous_const continuous_im).measurableSet.inter
    hB.measurableSet
  let a : ℝ := if upper then 1 else 0
  let b : ℝ := if upper then -1 else 1
  have htime (z : ℂ) : (g z).im = a + b * z.im := by
    rw [closedLimit_edge_im]
    cases upper <;> simp [a, b, sub_eq_add_neg]
  have hm : MapsTo g Wd S := by
    intro z hz
    have htz : z ∈ T := hRsub hz.2.1
    have h₀ : 0 ≤ z.im := hz.1
    have h₁ : z.im < 1 / 2 := htz.2
    refine ⟨?_, ?_⟩
    · change (g z).im ∈ Icc (0 : ℝ) 1
      rw [closedLimit_edge_im]
      cases upper <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> linarith
    · intro hgZ
      have hneq : g z ≠ p := fun h ↦ hz.2.2 (hgi.injective (h.trans (hgi p).symm))
      exact htz.1 (Finset.mem_erase.2 ⟨hneq, hgZ⟩)
  have huniq : UniqueDiffOn ℝ Wd := (uniqueDiffOn_setOfPred_le_im 0).inter hB
  have hdb (z : ℂ) := (hasDerivAt_boundaryAffine upper 0 1 z).differentiableAt
  have hmd (z : ℂ) (hz : z ∈ Wd) := hv.mdifferentiableOn (by simp) _ (hm hz)
  have hd (z : ℂ) (hz : z ∈ Wd) :
      mfderivWithin Iℂ I (v ∘ g) Wd z = mfderivWithin Iℂ I (v ∘ g) HP z :=
    mfderivWithin_inter (hB.mem_nhds hz.2)
  have hCR' (z : ℂ) (hz : z ∈ Wd) : mfderivWithin Iℂ I (v ∘ g) HP z Complex.I =
      D.complexStructure.freezeSmooth (a + b * z.im) ((v ∘ g) z)
        (mfderivWithin Iℂ I (v ∘ g) HP z (1 : ℂ)) := by
    have h := StableExtraction.cauchyRiemann_comp_complex (huniq z hz) hm (hdb z)
      (hmd z hz) (hCR _ (hm hz))
    rwa [hd z hz, htime] at h
  have hmass : IntegrableOn (boundaryAreaDensity form (v ∘ g) HP) (HP ∩ ball x R) := by
    have hc : IntegrableOn ((boundaryAreaDensity form v S) ∘ g) Wd :=
      (((closedEdgeFilling_measurePreserving upper).integrableOn_image G.measurableEmbedding).1
        (harea.mono_set (image_subset_iff.2 hm)))
    have hc' : IntegrableOn (boundaryAreaDensity form (v ∘ g) HP) Wd := by
      apply hc.congr_fun _ hWm
      intro z hz
      have h := StableExtraction.boundaryAreaDensity_comp_complex form (huniq z hz) hm
        (hdb z) (hmd z hz)
      rw [boundaryAreaDensity, hd z hz, (hasDerivAt_boundaryAffine upper 0 1 z).deriv] at h
      cases upper <;> simpa [boundaryAreaDensity, Function.comp_def] using h.symm
    apply hc'.congr_set_ae
    have hnull : ∀ᵐ z : ℂ ∂volume, z ≠ x := ae_iff.2 (by simp)
    filter_upwards [hnull] with z hz
    simp [Wd, B, hz]
  have hv' : ContMDiffOn Iℂ I 3 (v ∘ g) Wd :=
    (hv.comp hg.contMDiff.contMDiffOn hm).of_le (by simp)
  have htrace' (z : ℂ) (hz : z ∈ B) (hz₀ : z.im = 0) : (v ∘ g) z ∈ range j := by
    have hw : z ∈ Wd := ⟨by change 0 ≤ z.im; rw [hz₀], hz⟩
    apply htrace (g z) (hm hw)
    rw [htime, hz₀, mul_zero, add_zero]
  -- confinement: the reflected half-disc takes values in `K`
  have hvK' : MapsTo (v ∘ g) Wd K := fun z hz ↦ hvK (g z) (hm hz)
  obtain ⟨q, hq, _, hqK, r, hr, hw, _⟩ :=
    exists_nativeStripTime_boundary_filling_confined D he hK hω hL hC a b hx hR hv' hCR' htrace'
      hmass hvK'
  refine ⟨q, hq, hqK, r, hr.1, ?_⟩
  have hback : MapsTo g (complexStrip ∩ ball p r) (HP ∩ ball x r) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · have hz' : z.im ∈ Icc (0 : ℝ) 1 := hz.1
      change 0 ≤ (g z).im
      rw [closedLimit_edge_im]
      cases upper
      · exact hz'.1
      · exact sub_nonneg.2 hz'.2
    · change dist (g z) (g p) < r
      rw [hgI.dist_eq]
      exact hz.2
  have hsm := hw.comp hg.contMDiff.contMDiffOn hback
  have heq : (Function.update (v ∘ g) x q) ∘ g = Function.update v p q := by
    funext z
    by_cases hz : z = p
    · subst z
      simp [x]
    have hgz : g z ≠ x := fun h ↦ hz (hgi.injective h)
    simp [Function.comp_def, Function.update_of_ne hz, Function.update_of_ne hgz, hgi z]
  rwa [heq] at hsm

end Edge

section FilledLimit

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : StripData form}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {L₀ L₁ : Set M}

/-- `HomogeneousStripFilledLimit:111`, confined: the principal smooth limit with values in a compact set `K` fills
all finite concentration points at once. Its original labels, equation and total smooth area are preserved, and the
filled limit takes values in `K` on the closed strip. -/
theorem exists_homogeneousStrip_filled_limit_confined
    {e : M → W} (he : IsSmoothEmbedding I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsSymplectic) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁) (hC₀ : IsClosed L₀) (hC₁ : IsClosed L₁)
    {K : Set M} (hK : IsCompact K)
    (Z : Finset ℂ) (hZS : (Z : Set ℂ) ⊆ complexStrip) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip \ (Z : Set ℂ)))
    (hCR : ∀ z ∈ complexStrip \ (Z : Set ℂ),
      mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z Complex.I =
        D.complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z (1 : ℂ)))
    (htrace₀ : ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 0 → v z ∈ L₀)
    (htrace₁ : ∀ z ∈ complexStrip \ (Z : Set ℂ), z.im = 1 → v z ∈ L₁)
    (harea : IntegrableOn (boundaryAreaDensity form v univ) (U \ (Z : Set ℂ)))
    (hvK : ∀ z ∈ complexStrip \ (Z : Set ℂ), v z ∈ K) :
    ∃ w : ℂ → M, EqOn w v (Z : Set ℂ)ᶜ ∧ ContMDiffOn Iℂ I ∞ w complexStrip ∧
      (∀ z ∈ complexStrip,
        mfderivWithin Iℂ I w complexStrip z Complex.I = D.complexStructure.freezeSmooth z.im
          (w z) (mfderivWithin Iℂ I w complexStrip z (1 : ℂ))) ∧
      (∀ z : ℂ, z.im = 0 → w z ∈ L₀) ∧ (∀ z : ℂ, z.im = 1 → w z ∈ L₁) ∧
      IntegrableOn (boundaryAreaDensity form w complexStrip) complexStrip ∧
      (∫ z in complexStrip, boundaryAreaDensity form w complexStrip z) =
        ∫ z in U \ (Z : Set ℂ), boundaryAreaDensity form v univ z ∧
      ∀ z ∈ complexStrip, w z ∈ K := by
  have hC₀' : IsClosed (range j₀) := hL₀ ▸ hC₀
  have hC₁' : IsClosed (range j₁) := hL₁ ▸ hC₁
  let S := complexStrip \ (Z : Set ℂ)
  let Ω := U \ (Z : Set ℂ)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hΩ : IsOpen Ω := hU.sdiff Z.finite_toSet.isClosed
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hd (z : ℂ) (hz : z ∈ Ω) : mfderivWithin Iℂ I v S z = mfderiv Iℂ I v z :=
    mfderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hz) hΩS)
  have hvCR (z : ℂ) (hz : z ∈ Ω) : mfderiv Iℂ I v z Complex.I =
      D.complexStructure.freezeSmooth z.im (v z) (mfderiv Iℂ I v z (1 : ℂ)) := by
    have h := hCR z (hΩS hz)
    rwa [hd z hz] at h
  have hareaS : IntegrableOn (boundaryAreaDensity form v S) S := by
    have hC : EqOn (boundaryAreaDensity form v univ) (boundaryAreaDensity form v S) Ω := by
      intro z hz
      simp only [boundaryAreaDensity, mfderivWithin_univ, hd z hz]
    apply (harea.congr_fun hC hΩ.measurableSet).congr_set_ae
    have hAE := nativeStrip_closed_ae_open_offFinset Z
    filter_upwards [hAE] with z hz
    exact ⟨fun h : z ∈ S ↦ hz.mp h.1, fun h ↦ hΩS h⟩
  -- the prescribed value sets of the fillings also require values in `K`
  let L (z : ℂ) : Set M := (if z.im = 0 then L₀ else if z.im = 1 then L₁ else univ) ∩ K
  have hlocal (p : ℂ) (hp : p ∈ Z) : ∃ q ∈ L p, ∃ r > 0,
      ContMDiffOn Iℂ I ∞ (Function.update v p q) (complexStrip ∩ ball p r) := by
    have hp' : p.im ∈ Icc (0 : ℝ) 1 := hZS hp
    by_cases hp₀ : p.im = 0
    · obtain ⟨q, hq, hqK, r, hr, hsm⟩ := exists_nativeStrip_closedEdge_filling_confined he hK hω hj₀
        hC₀' Z false hp₀ hv hCR (fun z hz hzi ↦ hL₀ ▸ htrace₀ z hz hzi) hareaS hvK
      have hqL : q ∈ L p := by
        show q ∈ (if p.im = 0 then L₀ else if p.im = 1 then L₁ else univ) ∩ K
        rw [ite_eq_left hp₀]
        exact ⟨hL₀ ▸ hq, hqK⟩
      exact ⟨q, hqL, r, hr, hsm⟩
    by_cases hp₁ : p.im = 1
    · obtain ⟨q, hq, hqK, r, hr, hsm⟩ := exists_nativeStrip_closedEdge_filling_confined he hK hω hj₁
        hC₁' Z true hp₁ hv hCR (fun z hz hzi ↦ hL₁ ▸ htrace₁ z hz hzi) hareaS hvK
      have hqL : q ∈ L p := by
        show q ∈ (if p.im = 0 then L₀ else if p.im = 1 then L₁ else univ) ∩ K
        rw [ite_eq_right hp₀, ite_eq_left hp₁]
        exact ⟨hL₁ ▸ hq, hqK⟩
      exact ⟨q, hqL, r, hr, hsm⟩
    have hpU : p ∈ U := ⟨lt_of_le_of_ne hp'.1 (Ne.symm hp₀), lt_of_le_of_ne hp'.2 hp₁⟩
    let T := U ∩ (Z.erase p : Set ℂ)ᶜ
    have hT : IsOpen T := hU.inter (Z.erase p).finite_toSet.isClosed.isOpen_compl
    have hpT : p ∈ T := ⟨hpU, by simp⟩
    obtain ⟨R, hR, hRT⟩ := Metric.isOpen_iff.1 hT p hpT
    have hRS : ball p R \ {p} ⊆ Ω := by
      intro z hz
      refine ⟨(hRT hz.1).1, ?_⟩
      exact fun h ↦ (hRT hz.1).2 (Finset.mem_erase.2 ⟨hz.2, h⟩)
    obtain ⟨r, hr, q, hqK, _, hsm, _⟩ := exists_nativeStripTime_interior_filling_confined D he hK hω
      hR ((hv.mono (hRS.trans hΩS)).of_le (by simp))
      (fun z hz ↦ hvCR z (hRS hz)) (harea.mono_set hRS) (fun z hz ↦ hvK z (hΩS (hRS hz)))
    have hqL : q ∈ L p := by
      show q ∈ (if p.im = 0 then L₀ else if p.im = 1 then L₁ else univ) ∩ K
      rw [ite_eq_right hp₀, ite_eq_right hp₁]
      exact ⟨mem_univ q, hqK⟩
    exact ⟨q, hqL, r, hr.1, hsm.mono inter_subset_right⟩
  obtain ⟨w, hwv, hw, hwL⟩ := exists_smoothFill_finset Z L hv hlocal
  have hdweq (z : ℂ) (hz : z ∈ Ω) : mfderiv Iℂ I w z = mfderiv Iℂ I v z :=
    (eventuallyEq_of_mem (hΩ.mem_nhds hz) (fun _ h ↦ hwv h.2)).mfderiv_eq
  have hwCRo (z : ℂ) (hz : z ∈ Ω) : mfderiv Iℂ I w z Complex.I =
      D.complexStructure.freezeSmooth z.im (w z) (mfderiv Iℂ I w z (1 : ℂ)) := by
    rw [hdweq z hz, hwv hz.2]
    exact hvCR z hz
  have hwCR := homogeneousStrip_equationWithin_of_interior ∅
    (by simpa using hw) (fun z hz ↦ nativeStrip_equationOn_filled_interior Z
      (hw.mono hUS) hwCRo z hz.1)
  have baseEq (z : ℂ) (hz : z ∈ Ω) : boundaryAreaDensity form w complexStrip z =
      boundaryAreaDensity form v univ z := by
    rw [boundaryAreaDensity, boundaryAreaDensity, mfderivWithin_univ,
      mfderivWithin_of_mem_nhds (mem_of_superset (hU.mem_nhds hz.1) hUS),
      hdweq z hz, hwv hz.2]
  have hAE := nativeStrip_closed_ae_open_offFinset Z
  refine ⟨w, hwv, hw, ?_, ?_, ?_,
    (harea.congr_fun (fun z hz ↦ (baseEq z hz).symm) hΩ.measurableSet).congr_set_ae hAE,
    (setIntegral_congr_set hAE).trans (setIntegral_congr_fun hΩ.measurableSet baseEq), ?_⟩
  · simpa using hwCR
  · intro z hz
    by_cases hzZ : z ∈ Z
    · have h : w z ∈ (if z.im = 0 then L₀ else if z.im = 1 then L₁ else univ) ∩ K := hwL z hzZ
      rw [ite_eq_left hz] at h
      exact h.1
    rw [hwv hzZ]
    exact htrace₀ z ⟨by change z.im ∈ Icc (0 : ℝ) 1; rw [hz]; exact ⟨le_rfl, zero_le_one⟩, hzZ⟩ hz
  · intro z hz
    by_cases hzZ : z ∈ Z
    · have h : w z ∈ (if z.im = 0 then L₀ else if z.im = 1 then L₁ else univ) ∩ K := hwL z hzZ
      rw [ite_eq_right (by rw [hz]; norm_num), ite_eq_left hz] at h
      exact h.1
    rw [hwv hzZ]
    exact htrace₁ z ⟨by change z.im ∈ Icc (0 : ℝ) 1; rw [hz]; exact ⟨zero_le_one, le_rfl⟩, hzZ⟩ hz
  · intro z hz
    by_cases hzZ : z ∈ Z
    · have h : w z ∈ (if z.im = 0 then L₀ else if z.im = 1 then L₁ else univ) ∩ K := hwL z hzZ
      exact h.2
    rw [hwv hzZ]
    exact hvK z ⟨hz, hzZ⟩

end FilledLimit

end JainFirst.Unconditional.CrossBlock.Confined
