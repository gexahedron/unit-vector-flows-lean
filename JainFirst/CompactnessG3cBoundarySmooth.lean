module

public import JainFirst.LagrangianBoundaryEnergy
public import TauCeti.Analysis.Complex.CauchyRiemann.Weak
public import TauCeti.Analysis.Sobolev.Local.Morrey.HalfDisc
import TauCeti.Analysis.Sobolev.WeakDeriv.Removable
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# From boundary Sobolev control to a classical filling

The pinned half-disc Morrey theorem gives a classical representative from
four weak derivatives in `Lᵖ`, with `p > 2`. For a continuous weak solution,
that representative equals the original map all the way to the real axis.
The weak Cauchy–Riemann equation then holds pointwise there.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Manifold Topology

namespace JainFirst

/-- A continuous weak solution on a half-disc whose local Sobolev regularity reaches order
four at an exponent above two is `C³` up to the real edge. Its within-derivative
Cauchy–Riemann equation holds at every point of the half-disc. -/
theorem contDiffOn_boundary_of_memWkpLoc_four
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {Ω : Opens ℂ} {p : ENNReal} {u : ℂ → V} {J : V → V →L[ℝ] V} {W : Set V}
    (hp : 2 < p)
    (hw : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) (fun _ ↦ J) 0 u)
    (h4 : MemWkpLoc p ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) 4 u)
    (hJ : ContinuousOn J W) (huW : MapsTo u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) W)
    (hJsq : ∀ x ∈ W, ∀ v, J x (J x v) = -v) :
    ContDiffOn ℝ 3 u ((Ω : Set ℂ) ∩ {z | 0 ≤ z.im}) ∧
      ∀ z ∈ (Ω : Set ℂ) ∩ {z | 0 ≤ z.im},
        fderivWithin ℝ u {w | 0 ≤ w.im} z I = J (u z) (fderivWithin ℝ u {w | 0 ≤ w.im} z 1) := by
  let H : Set ℂ := {z | 0 ≤ z.im}
  let U := (Ω : Set ℂ) ∩ H
  have hclos : U ⊆ closure (interior U) :=
    subset_closure_interior_inter_setOf_im_nonneg Ω.isOpen
  obtain ⟨V', hUV, -, g, hg, hae⟩ :=
    MemWkpLoc.exists_contDiffOn_ae_eq_inter_setOf_im_nonneg (k := 3) hp h4
  have heq : EqOn u g U :=
    Measure.eqOn_of_ae_eq hae hw.continuousOn (hg.continuousOn.mono hUV) hclos
  have hreg : ContDiffOn ℝ 3 u U := (hg.mono hUV).congr heq
  refine ⟨hreg, ?_⟩
  let D := fderivWithin ℝ u H
  have huniq : UniqueDiffOn ℝ U := by
    rw [show U = H ∩ (Ω : Set ℂ) from inter_comm _ _]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hDc : ContinuousOn D U := by
    refine (hreg.continuousOn_fderivWithin huniq (by norm_num)).congr ?_
    intro z hz
    rw [show U = H ∩ (Ω : Set ℂ) from inter_comm _ _,
      fderivWithin_inter (Ω.isOpen.mem_nhds hz.1)]
  have hWeakD : HasWeakFDerivOn volume (Opens.interior U) u D := by
    refine hasWeakFDerivOn_of_hasFDerivAt_off_countable (s := ∅) countable_empty
      (hreg.continuousOn.mono interior_subset)
      ((hDc.mono interior_subset).locallyIntegrableOn isOpen_interior.measurableSet) ?_
    intro z hz
    have hn : U ∈ 𝓝 z := mem_interior_iff_mem_nhds.mp hz.1
    have hH : H ∈ 𝓝 z := mem_of_superset hn inter_subset_right
    change HasFDerivAt u (fderivWithin ℝ u H z) z
    rw [fderivWithin_of_mem_nhds hH]
    exact ((hreg.contDiffAt hn).differentiableAt (by norm_num)).hasFDerivAt
  let defect (z : ℂ) := D z 1 + J (u z) (D z I)
  have hdef : ContinuousOn defect U :=
    (hDc.clm_apply continuousOn_const).add
      ((hJ.comp hreg.continuousOn huW).clm_apply (hDc.clm_apply continuousOn_const))
  have hae_def : defect =ᵐ[volume.restrict (interior U)] 0 := by
    filter_upwards [hw.ae_eq_of_hasWeakFDerivOn hWeakD] with z hz
    simpa only [defect, Pi.zero_apply] using hz
  have hdef0 : EqOn defect 0 (interior U) := Measure.eqOn_open_of_ae_eq hae_def
    isOpen_interior (hdef.mono interior_subset) continuousOn_const
  intro z hz
  have hnb : NeBot (𝓝[interior U] z) := mem_closure_iff_nhdsWithin_neBot.mp (hclos hz)
  have hlim : Tendsto defect (𝓝[interior U] z) (𝓝 (defect z)) :=
    (hdef z hz).mono interior_subset
  have hz0 : defect z = 0 := by
    exact isClosed_singleton.mem_of_tendsto hlim
      (eventually_mem_nhdsWithin.mono fun w hw ↦ hdef0 hw)
  have h := congrArg (J (u z)) hz0
  change J (u z) (D z 1 + J (u z) (D z I)) = J (u z) 0 at h
  rw [map_add, hJsq _ (huW hz), map_zero, ← sub_eq_add_neg] at h
  exact (sub_eq_zero.mp h).symm

/-- In a smooth target chart, a continuous weak half-disc solution with four
local weak derivatives in `Lᵖ`, `p > 2`, is `C³` as a manifold-valued map and
satisfies the within-derivative equation on the closed half-plane. -/
theorem contMDiffOn_boundary_of_chart_memWkpLoc_four
    {E H M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {J : SmoothAlmostComplexStructure I M} {Ω : Opens ℂ}
    (ψ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞) {u : ℂ → M} {p : ENNReal}
    (hp : 2 < p) (huψ : MapsTo u ((Ω : Set ℂ) ∩ boundaryHalfPlane) ψ.source)
    (hw : IsWeakCauchyRiemannOn p ((Ω : Set ℂ) ∩ boundaryHalfPlane)
      (fun _ ↦ J.chartPushforward ψ.toOpenPartialHomeomorph) 0 (ψ ∘ u))
    (h4 : MemWkpLoc p ((Ω : Set ℂ) ∩ boundaryHalfPlane) 4 (ψ ∘ u)) :
    ContMDiffOn 𝓘(ℝ, ℂ) I 3 u ((Ω : Set ℂ) ∩ boundaryHalfPlane) ∧
      ∀ z ∈ (Ω : Set ℂ) ∩ boundaryHalfPlane,
        mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z Complex.I =
          J (u z) (mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z (1 : ℂ)) := by
  let U := (Ω : Set ℂ) ∩ boundaryHalfPlane
  let A := J.chartPushforward ψ.toOpenPartialHomeomorph
  have hmap : MapsTo (ψ ∘ u) U ψ.target := fun _ hz ↦ ψ.map_source (huψ hz)
  have hA : ContinuousOn A ψ.target :=
    (J.contDiffOn_chartPushforward ψ.contMDiffOn ψ.symm.contMDiffOn).continuousOn
  have hA₂ (y : V) (hy : y ∈ ψ.target) (v : V) : A y (A y v) = -v := by
    simpa only [SmoothAlmostComplexStructure.toContMDiff_chartPushforward] using
      (J.toContMDiff ⊤).chartPushforward_apply_chartPushforward_apply ψ.toOpenPartialHomeomorph
        hy (ψ.mdifferentiableAt (by simp) (ψ.map_target hy))
        (ψ.symm.mdifferentiableAt (by simp) hy) v
  obtain ⟨hreg, heq⟩ := contDiffOn_boundary_of_memWkpLoc_four (Ω := Ω) hp
    (by simpa only [boundaryHalfPlane] using hw) (by simpa only [boundaryHalfPlane] using h4)
    hA (by simpa only [U, boundaryHalfPlane] using hmap) hA₂
  have hu : ContMDiffOn 𝓘(ℝ, ℂ) I 3 u U := by
    have hc : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, V) 3 (ψ ∘ u) U :=
      contMDiffOn_iff_contDiffOn.mpr (by simpa only [U, boundaryHalfPlane] using hreg)
    exact ((ψ.symm.contMDiffOn.of_le (by simp)).comp hc hmap).congr
      (fun _ hz ↦ (ψ.left_inv (huψ hz)).symm)
  refine ⟨hu, fun z hz ↦ ?_⟩
  have hs : UniqueDiffOn ℝ U := by
    rw [show U = boundaryHalfPlane ∩ (Ω : Set ℂ) from inter_comm _ _]
    exact (uniqueDiffOn_setOfPred_le_im 0).inter Ω.isOpen
  have hn := Ω.isOpen.mem_nhds hz.1
  have hx := huψ hz
  have hψ := ψ.mdifferentiableAt (by simp) hx
  have hψs := ψ.symm.mdifferentiableAt (by simp) (ψ.map_source hx)
  have hd := mfderivWithin_comp (u := univ) z hψ.mdifferentiableWithinAt
    (hu.mdifferentiableOn (by norm_num) z hz) (mapsTo_univ _ _) (hs.uniqueMDiffOn z hz)
  rw [mfderivWithin_univ, mfderivWithin_eq_fderivWithin,
    show U = boundaryHalfPlane ∩ (Ω : Set ℂ) from inter_comm _ _,
    fderivWithin_inter hn, mfderivWithin_inter hn] at hd
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u boundaryHalfPlane z
  let L := mfderiv I 𝓘(ℝ, V) ψ (u z)
  have hd' (v : ℂ) : fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z v = L (D v) :=
    DFunLike.congr_fun hd (show TangentSpace 𝓘(ℝ, ℂ) z from v)
  have hJ := (J.toContMDiff ⊤).mfderiv_comp_toEndomorphism ψ.toOpenPartialHomeomorph hx hψ hψs
  simp only [SmoothAlmostComplexStructure.toContMDiff_toEndomorphism_apply,
    SmoothAlmostComplexStructure.toContMDiff_chartPushforward,
    PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hJ
  have hcomm : L (J (u z) (D (1 : ℂ))) = A (ψ (u z)) (L (D (1 : ℂ))) :=
    congrArg (fun B : TangentSpace I (u z) →L[ℝ] TangentSpace 𝓘(ℝ, V) (ψ (u z)) ↦
      (B (D (1 : ℂ)) : V)) hJ
  have hpoint := heq z (by simpa only [boundaryHalfPlane] using hz)
  have hpoint' : fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z Complex.I =
      A (ψ (u z)) (fderivWithin ℝ (ψ ∘ u) boundaryHalfPlane z 1) := by
    simpa only [boundaryHalfPlane, Function.comp_apply] using hpoint
  rw [hd', hd', ← hcomm] at hpoint'
  have hleft : LeftInverse
      (fun v : V ↦ (mfderiv 𝓘(ℝ, V) I ψ.symm (ψ (u z)) v : TangentSpace I (u z))) L :=
    fun v ↦ ψ.mfderiv_symm_apply_mfderiv_apply (by simp) hx v
  exact hleft.injective hpoint'

end JainFirst
