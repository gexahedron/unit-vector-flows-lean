module

public import JainFirst.Floer.V4.PolygonCharts.HalfStripCap
public import JainFirst.Floer.V4.PairExistence.ChordFlowTailCR
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import TauCeti.Topology.FiberBundle.Separation

/-! Extending an actual half-strip equation to both original boundary sides. -/

public noncomputable section

open Bundle Filter Function Manifold Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Set.prod (univ : Set ℝ) T
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- Smoothness up to the two sides extends the actual interior tail equation
to the closed width, with the original within-strip derivative. -/
theorem eventually_halfStrip_cr_closed {a : ℝ} {u : ℝ × ℝ → M}
    (hu : ContMDiffOn P I ∞ u (Ici a ×ˢ T)) (J : SmoothAlmostComplexStructure I M)
    (hcr : ∀ᶠ s : ℝ in atTop, ∀ t ∈ Ioo (0 : ℝ) 1,
      mfderiv P I u (s, t) (0, 1) = J (u (s, t)) (mfderiv P I u (s, t) (1, 0))) :
    ∀ᶠ s : ℝ in atTop, ∀ t ∈ T,
      mfderivWithin P I u S (s, t) (0, 1) =
        J (u (s, t)) (mfderivWithin P I u S (s, t) (1, 0)) := by
  let v := u ∘ positiveStripTailCapMap a
  let d := mfderivWithin P I v S
  have hs : ContMDiffOn P I ∞ v S := contMDiffOn_comp_positiveStripTailCapMap hu
  have hS : UniqueDiffOn ℝ S := uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one
  have htan (w : ℝ × ℝ) : ContinuousOn (fun z ↦ TotalSpace.mk' E (v z) (d z w)) S := by
    let lift (z : ℝ × ℝ) := (tangentBundleModelSpaceHomeomorph P).symm (z, w)
    have hc : Continuous lift := (tangentBundleModelSpaceHomeomorph P).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    exact ((hs.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin
      le_rfl hS.uniqueMDiffOn).comp hc.continuousOn (fun _ hz ↦ hz)
  let f (z : ℝ × ℝ) := TotalSpace.mk' E (v z) (d z (0, 1))
  let g (z : ℝ × ℝ) := TotalSpace.mk' E (v z) (J (v z) (d z (1, 0)))
  have hg : ContinuousOn g S := by
    have h := (J.toEndomorphism.contMDiff.of_le (by simp : (0 : ℕ∞ω) ≤ ∞)).comp_contMDiffOn
      (hs.of_le (by simp))
    exact (h.clm_bundle_apply (contMDiffOn_zero_iff.2 (htan (1, 0)))).continuousOn
  filter_upwards [hcr, eventually_gt_atTop (a + 1)] with s hcrs hsa
  have heq (t : ℝ) : v =ᶠ[𝓝 (s, t)] u :=
    (positiveStripTailCapMap_eventuallyEq_id (z := (s, t)) hsa).fun_comp u
  let slice (t : ℝ) : ℝ × ℝ := (s, t)
  have hc : Continuous slice := continuous_const.prodMk continuous_id
  have hm : MapsTo slice T S := fun _ ht ↦ ⟨mem_univ _, ht⟩
  have hEq : EqOn (f ∘ slice) (g ∘ slice) (Ioo (0 : ℝ) 1) := by
    intro t ht
    have hns : S ∈ 𝓝 (s, t) := prod_mem_nhds univ_mem (Icc_mem_nhds ht.1 ht.2)
    have hd : (d (s, t) : (ℝ × ℝ) →L[ℝ] E) = mfderiv P I u (s, t) := by
      dsimp only [d]
      rw [mfderivWithin_of_mem_nhds hns]
      exact (heq t).mfderiv_eq (I := P) (I' := I)
    have hp : ((v (s, t), d (s, t)) : M × ((ℝ × ℝ) →L[ℝ] E)) =
        (u (s, t), mfderiv P I u (s, t)) := Prod.ext (heq t).self_of_nhds hd
    have hJ := congrArg (fun p : M × ((ℝ × ℝ) →L[ℝ] E) ↦
      (J.toEndomorphism p.1 (p.2 (1, 0)) : E)) hp
    exact congrArg (TotalSpace.mk' E (v (s, t)))
      ((DFunLike.congr_fun hd (0, 1)).trans ((hcrs t ht).trans hJ.symm))
  have hclose : T ⊆ closure (Ioo (0 : ℝ) 1) := by rw [closure_Ioo zero_ne_one]
  intro t ht
  have h := hEq.of_subset_closure ((htan (0, 1)).comp hc.continuousOn hm)
    (hg.comp hc.continuousOn hm) Ioo_subset_Icc_self hclose ht
  have hv : (d (s, t) (0, 1) : E) = J (v (s, t)) (d (s, t) (1, 0)) :=
    congrArg (fun p : TangentBundle I M ↦ (p.2 : E)) h
  have hd : (d (s, t) : (ℝ × ℝ) →L[ℝ] E) = mfderivWithin P I u S (s, t) :=
    ((heq t).filter_mono nhdsWithin_le_nhds).mfderivWithin_eq (heq t).self_of_nhds
      (I := P) (I' := I) (s := S)
  have hp : ((v (s, t), d (s, t)) : M × ((ℝ × ℝ) →L[ℝ] E)) =
      (u (s, t), mfderivWithin P I u S (s, t)) := Prod.ext (heq t).self_of_nhds hd
  have hJ := congrArg (fun p : M × ((ℝ × ℝ) →L[ℝ] E) ↦
    (J.toEndomorphism p.1 (p.2 (1, 0)) : E)) hp
  exact (DFunLike.congr_fun hd (0, 1)).symm.trans (hv.trans hJ)

end JainFirst.Floer.V4
