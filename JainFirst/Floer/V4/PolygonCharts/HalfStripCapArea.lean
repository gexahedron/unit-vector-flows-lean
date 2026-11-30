module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripCap
public import JainFirst.StripEnergyClass
import all JainFirst.StripEnergyClass
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import all TauCeti.Geometry.Manifold.DifferentialForm.Smooth
import all TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Area of the actual longitudinal cap

The cap contributes zero area on its constant longitudinal part. Its
transition has compact support, and the original positive tail is
unchanged. Thus finite area on the original half-strip supplies the
whole-strip area hypothesis of the autonomous tail theorem.
-/

public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- The actual within-strip area density is continuous up to both edges. -/
theorem continuousOn_stripAreaDensity (form : SmoothTwoForm I M)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P I 1 u S) :
    ContinuousOn (stripSymplecticAreaDensity form u) S := by
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have hv (e : ℝ × ℝ) : ContMDiffOn P I.tangent 0
      (fun w ↦ TotalSpace.mk' E (u w) (mfderivWithin P I u S w e)) S := by
    have hconst : ContMDiff P (𝓘(ℝ, ℝ × ℝ)).tangent 0
        (fun w : ℝ × ℝ ↦ (TotalSpace.mk' (ℝ × ℝ) w e : TangentBundle P (ℝ × ℝ))) :=
      (contMDiff_vectorSpace_iff_contDiff (V := fun _ : ℝ × ℝ ↦ e)).2 contDiff_const
    exact (hu.contMDiffOn_tangentMapWithin (by norm_num) hS.uniqueMDiffOn).comp
      hconst.contMDiffOn (fun _ hz ↦ hz)
  have h := ContMDiffOn.continuousAlternatingMap_bundle_apply
    (v := fun i ↦ ![fun w ↦ mfderivWithin P I u S w (1, 0),
      fun w ↦ mfderivWithin P I u S w (0, 1)] i)
    ((form.isSmoothForm.of_le (by simp)).contMDiff.comp_contMDiffOn
      (hu.of_le zero_le_one)) (fun i ↦ by fin_cases i <;> exact hv _)
  refine ((continuous_snd.comp (Trivial.homeomorphProd M ℝ).continuous).comp_continuousOn
    (contMDiffOn_zero_iff.1 h)).congr fun z _ ↦ ?_
  exact congrArg (form.val (u z)) (funext fun i ↦ by fin_cases i <;> rfl)

/-- The constant longitudinal part of the cap has exactly zero symplectic area. -/
theorem stripAreaDensity_positiveStripTailCap_eq_zero (form : SmoothTwoForm I M)
    {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn P I ∞ u (Ici a ×ˢ T))
    {z : ℝ × ℝ} (hz : z ∈ S) (hza : z.1 < a) :
    stripSymplecticAreaDensity form (u ∘ positiveStripTailCapMap a) z = 0 := by
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have heq := positiveStripTailCapMap_eventuallyEq_const hza
  have hd : HasFDerivAt (fun w : ℝ × ℝ ↦ (a, w.2))
      ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) z :=
    (hasFDerivAt_const a z).prodMk hasFDerivAt_snd
  have hcap : mfderivWithin P P (positiveStripTailCapMap a) S z (1, 0) = 0 := by
    rw [mfderivWithin_eq_fderivWithin,
      (heq.filter_mono nhdsWithin_le_nhds).fderivWithin_eq heq.self_of_nhds,
      hd.hasFDerivWithinAt.fderivWithin (hS z hz)]
    rfl
  have hcomp := mfderivWithin_comp z
    (hu.mdifferentiableOn (by simp) _ (positiveStripTailCapMap_mapsTo a hz))
    (((contDiff_positiveStripTailCapMap a).contMDiff.mdifferentiable (by simp)) z).mdifferentiableWithinAt
    (positiveStripTailCapMap_mapsTo a) (hS.uniqueMDiffOn z hz)
  have hzero : mfderivWithin P I (u ∘ positiveStripTailCapMap a) S z (1, 0) = 0 := by
    erw [hcomp, ContinuousLinearMap.comp_apply, hcap, map_zero]
  rw [stripSymplecticAreaDensity, hzero]
  exact form.eval₂_zero_left _ _

/-- Deep in the original tail, the map and its actual area density are unchanged. -/
theorem stripAreaDensity_positiveStripTailCap_eq (form : SmoothTwoForm I M)
    (u : ℝ × ℝ → M) {a : ℝ} {z : ℝ × ℝ} (hz : a + 1 < z.1) :
    stripSymplecticAreaDensity form (u ∘ positiveStripTailCapMap a) z =
      stripSymplecticAreaDensity form u z := by
  have heq : (u ∘ positiveStripTailCapMap a) =ᶠ[𝓝 z] u :=
    (positiveStripTailCapMap_eventuallyEq_id hz).fun_comp u
  have hd := (heq.filter_mono nhdsWithin_le_nhds).mfderivWithin_eq
    heq.self_of_nhds (I := P) (I' := I) (s := S)
  have hd' : (mfderivWithin P I (u ∘ positiveStripTailCapMap a) S z :
      (ℝ × ℝ) →L[ℝ] E) = mfderivWithin P I u S z := hd
  have hp : (((u ∘ positiveStripTailCapMap a) z,
      mfderivWithin P I (u ∘ positiveStripTailCapMap a) S z) : M × ((ℝ × ℝ) →L[ℝ] E)) =
      (u z, mfderivWithin P I u S z) := Prod.ext heq.self_of_nhds hd'
  exact congrArg (fun p : M × ((ℝ × ℝ) →L[ℝ] E) ↦
    form.val p.1 ![p.2 (1, 0), p.2 (0, 1)]) hp

/-- Finite actual area on a smooth positive half-strip suffices for the
whole-strip area assumption after the explicit longitudinal cap. -/
theorem integrableOn_stripAreaDensity_positiveStripTailCap (form : SmoothTwoForm I M)
    {u : ℝ × ℝ → M} {a : ℝ}
    (hu : ContMDiffOn P I ∞ u (Ici a ×ˢ T))
    (he : IntegrableOn (stripSymplecticAreaDensity form u) (Ici a ×ˢ T)) :
    IntegrableOn (stripSymplecticAreaDensity form (u ∘ positiveStripTailCapMap a)) S := by
  let e := stripSymplecticAreaDensity form (u ∘ positiveStripTailCapMap a)
  have hcont : ContinuousOn e S := continuousOn_stripAreaDensity form
    ((contMDiffOn_comp_positiveStripTailCapMap hu).of_le (by simp))
  have hleft : IntegrableOn e (Iio a ×ˢ T) := by
    exact (integrableOn_zero : IntegrableOn (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (Iio a ×ˢ T) volume).congr_fun
      (fun z hz ↦ (stripAreaDensity_positiveStripTailCap_eq_zero form hu ⟨mem_univ _, hz.2⟩ hz.1).symm)
      (measurableSet_Iio.prod measurableSet_Icc)
  have hmid : IntegrableOn e (Icc a (a + 2) ×ˢ T) :=
    (hcont.mono (prod_mono (subset_univ _) le_rfl)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have hright : IntegrableOn e (Ioi (a + 1) ×ˢ T) := by
    have hsub : Ioi (a + 1) ×ˢ T ⊆ Ici a ×ˢ T := by
      intro z hz
      refine ⟨?_, hz.2⟩
      change a ≤ z.1
      have hs : a + 1 < z.1 := hz.1
      linarith
    exact (he.mono_set hsub).congr_fun
      (fun z hz ↦ (stripAreaDensity_positiveStripTailCap_eq form u hz.1).symm)
      (measurableSet_Ioi.prod measurableSet_Icc)
  apply (hleft.union (hmid.union hright)).mono_set
  intro z hz
  by_cases hleft : z.1 < a
  · exact Or.inl ⟨hleft, hz.2⟩
  · by_cases hmid : z.1 ≤ a + 2
    · exact Or.inr (Or.inl ⟨⟨le_of_not_gt hleft, hmid⟩, hz.2⟩)
    · exact Or.inr (Or.inr ⟨by change a + 1 < z.1; linarith, hz.2⟩)

end JainFirst.Floer
