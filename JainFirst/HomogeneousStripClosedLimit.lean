module

public import JainFirst.HomogeneousStripEdgeJets
public import JainFirst.HomogeneousStripLimitEquation
import all JainFirst.StripBubble2Higher
import all JainFirst.StripBubble3Boundary
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-!
# The labelled smooth limit on the punctured closed strip

Local interior and edge estimates apply to the same subsequence. The literal
within derivative equation extends to both edges by continuity of the
actual tangent bundle sections.
-/

public noncomputable section

open Bundle Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

open StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local notation "Iℂ" => 𝓘(ℝ, ℂ)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form}

private theorem closedLimit_uniqueDiff (Z : Finset ℂ) :
    UniqueDiffOn ℝ (complexStrip \ (Z : Set ℂ)) :=
  uniqueDiffOn_strip.inter Z.finite_toSet.isClosed.isOpen_compl

private theorem closedLimit_tangent (Z : Finset ℂ) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip \ (Z : Set ℂ))) (a : ℂ) :
    ContMDiffOn Iℂ I.tangent 0
      (fun z ↦ (⟨v z, mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z a⟩ :
        TangentBundle I M)) (complexStrip \ (Z : Set ℂ)) := by
  let lift (z : ℂ) := (tangentBundleModelSpaceHomeomorph Iℂ).symm (z, a)
  have hl : Continuous lift := (tangentBundleModelSpaceHomeomorph Iℂ).symm.continuous.comp
    (continuous_id.prodMk continuous_const)
  exact contMDiffOn_zero_iff.2
    (((hv.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
      le_rfl (closedLimit_uniqueDiff Z).uniqueMDiffOn).comp hl.continuousOn (fun _ hz ↦ hz))

/-- Smoothness on the closed punctured source and the exact equation on its
interior give the exact within derivative equation at both actual edges. -/
theorem homogeneousStrip_equationWithin_of_interior
    (Z : Finset ℂ) {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexStrip \ (Z : Set ℂ)))
    (hCR : ∀ z ∈ {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ),
      mfderiv Iℂ I v z Complex.I = D.complexStructure.freezeSmooth z.im (v z)
        (mfderiv Iℂ I v z (1 : ℂ))) :
    ∀ z ∈ complexStrip \ (Z : Set ℂ),
      mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z Complex.I =
        D.complexStructure.freezeSmooth z.im (v z)
          (mfderivWithin Iℂ I v (complexStrip \ (Z : Set ℂ)) z (1 : ℂ)) := by
  let S := complexStrip \ (Z : Set ℂ)
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  let Ω := U \ (Z : Set ℂ)
  have hZ : IsClosed (Z : Set ℂ) := Z.finite_toSet.isClosed
  have hΩ : IsOpen Ω := (isOpen_Ioo.preimage continuous_im).sdiff hZ
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨Ioo_subset_Icc_self hz.1, hz.2⟩
  let d := mfderivWithin Iℂ I v S
  let f (z : ℂ) := (⟨v z, d z Complex.I⟩ : TangentBundle I M)
  let g (z : ℂ) := (⟨v z, D.complexStructure.tangentEndomorphism (z.im, v z)
    (d z (1 : ℂ))⟩ : TangentBundle I M)
  have hf : ContinuousOn f S := (closedLimit_tangent Z hv Complex.I).continuousOn
  have hp : ContMDiffOn Iℂ (𝓘(ℝ).prod I) 0 (fun z ↦ (z.im, v z)) S :=
    Complex.imCLM.contDiff.contMDiff.contMDiffOn.prodMk (hv.of_le (by simp))
  have hfield := D.complexStructure.contMDiff_tangentEndomorphism.of_le
    (show (0 : ℕ∞ω) ≤ ∞ by simp)
  have hg : ContinuousOn g S :=
    ((hfield.comp_contMDiffOn hp).clm_bundle_apply (closedLimit_tangent Z hv 1)).continuousOn
  have hEq : EqOn f g Ω := by
    intro z hz
    have hd : d z = mfderiv Iℂ I v z :=
      mfderivWithin_of_mem_nhds (mem_of_superset (hΩ.mem_nhds hz) hΩS)
    have hc := hCR z hz
    change _ = (D.complexStructure.freezeSmooth z.im).toEndomorphism _ _ at hc
    rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
      ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at hc
    change (⟨v z, d z Complex.I⟩ : TangentBundle I M) =
      ⟨v z, D.complexStructure.tangentEndomorphism _ (d z (1 : ℂ))⟩
    rw [hd, hc]
    rfl
  have hStrip : closure U = complexStrip := by
    rw [show U = Complex.im ⁻¹' Ioo (0 : ℝ) 1 from rfl,
      Complex.closure_preimage_im, closure_Ioo zero_ne_one]
    rfl
  have hclosure : S ⊆ closure Ω := by
    rw [show S = closure U ∩ (Z : Set ℂ)ᶜ from hStrip.symm ▸ rfl]
    exact hZ.isOpen_compl.closure_inter
  have heq := hEq.of_subset_closure hf hg hΩS hclosure
  intro z hz
  have h := congrArg (fun q : TangentBundle I M ↦ (q.2 : E)) (heq hz)
  change _ = (D.complexStructure.freezeSmooth z.im).toEndomorphism _ _
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply]
  exact h

private theorem closedLimit_edge_contDiff (upper : Bool) :
    ContDiff ℝ ∞ (boundaryAffine upper 0 1) := by
  cases upper
  · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + (1 : ℂ) * z)
    fun_prop
  · change ContDiff ℝ ∞ (fun z : ℂ ↦ (0 : ℂ) + Complex.I - (1 : ℂ) * z)
    fun_prop

private theorem closedLimit_edge_involutive (upper : Bool) :
    Involutive (boundaryAffine upper 0 1) := by
  intro z
  cases upper <;> simp [boundaryAffine]

private theorem closedLimit_edge_im (upper : Bool) (z : ℂ) :
    (boundaryAffine upper 0 1 z).im = (if upper then 1 - z.im else z.im) := by
  cases upper <;> simp [boundaryAffine]

omit [IsManifold I ∞ M] in
private theorem closedLimit_edge_smooth {S : Set ℂ} (hSS : S ⊆ complexStrip)
    (upper : Bool) {v : ℂ → M} {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ S)
    (hv : ContMDiffOn Iℂ I ∞ (v ∘ boundaryAffine upper 0 1)
      (boundaryHalfPlane ∩ ball (boundaryAffine upper 0 1 z) r)) :
    ContMDiffWithinAt Iℂ I ∞ v S z := by
  let g := boundaryAffine upper 0 1
  let T := boundaryHalfPlane ∩ ball (g z) r
  have hgi := closedLimit_edge_involutive upper
  have hg := closedLimit_edge_contDiff upper
  have hpre : g ⁻¹' ball (g z) r ∈ 𝓝 z :=
    hg.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ hr)
  have hmap : MapsTo g S boundaryHalfPlane := by
    intro w hw
    change 0 ≤ (g w).im
    have h := hSS hw
    change w.im ∈ Icc (0 : ℝ) 1 at h
    rw [closedLimit_edge_im]
    cases upper
    · exact h.1
    · exact sub_nonneg.2 h.2
  have hgT : g z ∈ T := ⟨hmap hz, mem_ball_self hr⟩
  let V := S ∩ (g ⁻¹' ball (g z) r)
  have hV : V ∈ 𝓝[S] z := inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds hpre)
  have hcomp := (hv (g z) hgT).comp z (hg.contMDiff.contMDiffAt.contMDiffWithinAt :
    ContMDiffWithinAt Iℂ Iℂ ∞ g V z) (show MapsTo g V T from
      fun w hw ↦ ⟨hmap hw.1, hw.2⟩)
  have heq : (v ∘ g) ∘ g = v := funext fun w ↦ congrArg v (hgi w)
  rw [heq] at hcomp
  exact hcomp.mono_of_mem_nhdsWithin hV

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  {W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]
  {L₀ L₁ : Set M} {input output : HamiltonianChord D L₀ L₁}

/-- Smoothness on the full punctured closed strip, the actual within equation
there, and all canonical interior jets for the original single sequence. -/
theorem homogeneousStrip_limit_closed_smooth
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hω : form.IsNondegenerate) {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.IsLagrangianEmbedding I₀ j₀) (hj₁ : hω.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (u : ℕ → Strip D input output) (hH : ∀ t x, D.hamiltonian (t, x) = 0)
    (Z : Finset ℂ) {v : ℂ → M}
    (hv : ContinuousOn v (complexStrip \ (Z : Set ℂ)))
    (hval : TendstoLocallyUniformlyOn (fun n ↦ (u n).complexMap) v atTop
      (complexStrip \ (Z : Set ℂ)))
    (hgrad : ∀ K, IsCompact K → K ⊆ complexStrip \ (Z : Set ℂ) → ∃ C, ∀ n, ∀ z ∈ K,
      ‖fderivWithin ℝ (e ∘ (u n).complexMap) complexStrip z‖ ≤ C) :
    let S := complexStrip \ (Z : Set ℂ)
    let Ω := {z : ℂ | z.im ∈ Ioo (0 : ℝ) 1} \ (Z : Set ℂ)
    ContMDiffOn Iℂ I ∞ v S ∧
    (∀ z ∈ S, mfderivWithin Iℂ I v S z Complex.I =
      D.complexStructure.freezeSmooth z.im (v z)
        (mfderivWithin Iℂ I v S z (1 : ℂ))) ∧
    (∀ (p : M) (k : ℕ), TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDeriv ℝ k (extChartAt I p ∘ (u n).complexMap))
      (iteratedFDeriv ℝ k (extChartAt I p ∘ v)) atTop (Ω ∩ v ⁻¹' (extChartAt I p).source)) := by
  dsimp only
  let S := complexStrip \ (Z : Set ℂ)
  let U : Set ℂ := {z | z.im ∈ Ioo (0 : ℝ) 1}
  let Ω := U \ (Z : Set ℂ)
  have hU : IsOpen U := isOpen_Ioo.preimage continuous_im
  have hΩ : IsOpen Ω := hU.sdiff Z.finite_toSet.isClosed
  have hUS : U ⊆ complexStrip := fun _ hz ↦ Ioo_subset_Icc_self hz
  have hΩS : Ω ⊆ S := fun _ hz ↦ ⟨hUS hz.1, hz.2⟩
  have hvalΩ := hval.mono hΩS
  have hb (K : Set ℂ) (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
      ∃ C, ∀ n, ∀ z ∈ K, ‖fderiv ℝ (e ∘ (u n).complexMap) z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hgrad K hK (hKΩ.trans hΩS)
    refine ⟨C, fun n z hz ↦ ?_⟩
    simpa only [fderivWithin_of_mem_nhds
      (mem_of_superset (hU.mem_nhds (hKΩ hz).1) hUS)] using hC n z hz
  obtain ⟨hint, hjets⟩ := higher_convergence_native_interior_timeDependent he.isEmbedding he' u hH
    hΩ (fun _ hz ↦ hz.1) (hv.mono hΩS) hvalΩ hb
  have hsm : ContMDiffOn Iℂ I ∞ v S := by
    intro z hz
    have hzS : z.im ∈ Icc (0 : ℝ) 1 := hz.1
    by_cases hz₀ : z.im = 0
    · let x := boundaryAffine false 0 1 z
      have hx₀ : x.im = 0 := (closedLimit_edge_im false z).trans hz₀
      have hxz := closedLimit_edge_involutive false z
      have hxS : boundaryAffine false 0 1 x ∈ S := hxz.symm ▸ hz
      obtain ⟨r, hr, hs, _⟩ := higher_convergence_homogeneous_closed_edge he he' hj₀ u hH
        Z v hv hval hgrad false hL₀ x hx₀ hxS _ (mem_extChartAt_source _)
      exact closedLimit_edge_smooth sdiff_subset false hr hz hs
    by_cases hz₁ : z.im = 1
    · let x := boundaryAffine true 0 1 z
      have hx₀ : x.im = 0 := by simp [x, closedLimit_edge_im, hz₁]
      have hxz := closedLimit_edge_involutive true z
      have hxS : boundaryAffine true 0 1 x ∈ S := hxz.symm ▸ hz
      obtain ⟨r, hr, hs, _⟩ := higher_convergence_homogeneous_closed_edge he he' hj₁ u hH
        Z v hv hval hgrad true hL₁ x hx₀ hxS _ (mem_extChartAt_source _)
      exact closedLimit_edge_smooth sdiff_subset true hr hz hs
    have hzΩ : z ∈ Ω := ⟨⟨lt_of_le_of_ne hzS.1 (Ne.symm hz₀), lt_of_le_of_ne hzS.2 hz₁⟩, hz.2⟩
    exact (hint.contMDiffAt (hΩ.mem_nhds hzΩ)).contMDiffWithinAt
  exact ⟨hsm, homogeneousStrip_equationWithin_of_interior Z hsm
    (fun z hz ↦ homogeneousStrip_limit_equation u hH hΩ (fun _ hw ↦ hw.1)
      hint hvalΩ (fun p ↦ hjets p 1) hz), hjets⟩

end JainFirst.Floer
