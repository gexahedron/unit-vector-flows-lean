module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonReclipCompact
public import JainFirst.NativeInterface.PolygonFeatureFirstJet
import all JainFirst.Floer.Cards.ClassInvariantEnds

/-! On each deep actual end the reclip field depends only on a smooth
compact transverse curve and the moving reference sphere point. Hence
bounded reference first jets give bounded native feature first jets. -/

public noncomputable section

open Filter Function Matrix Metric Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open JainFirst.NativeInterface
  JainFirst.NativeInterface.V2.MarkedAffineSplice Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ

variable {E : Type} [Fintype E] {n : ℕ} {d : PolygonDomain n} {hn : 1 ≤ n}

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Raw" => (D → R³)
local notation "Rot" => (D → M₃)
local notation "Features" => ((Fin (n + 1) → ℝ) × Rot)
local notation "Inputs" => (Features × (Raw × Raw))
local notation "Point" => (ℝ × ℝ)

variable (R : AffineEndRadii d hn) {u : ℂ → Dart E → UnitSphere}
  (A₀ A : GraphPolygonReferenceField d u)
  {cutoff : ℝ} (hc : 0 ≤ cutoff)
  (hClose : ∀ w ∈ d.surface, dist (u (R.clippedSource cutoff w)) (u w) < 1)
  (hReclip : ∀ w ∈ d.surface, A.features w = graphPolygonReclipFeatures
    (A₀.features (R.clippedSource cutoff w),
      polygonRawSpherePoint (u (R.clippedSource cutoff w)), polygonRawSpherePoint (u w)))

include hc hClose hReclip in
theorem exists_reclip_endFeatureJet_bound
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) Iₛ ∞ u d.surface)
    {r : ℝ} (hr : cutoff + 1 ≤ r) (i : Fin (n + 1))
    (hMoving : ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Point,
      q ∈ interior (endHalfStrip (decide (i = 0))) →
      (if i = 0 then q.1 < -r else r < q.1) →
      ‖fderiv ℝ (polygonRawSpherePoint ∘ u ∘ (R.chart i).toFun) q‖ ≤ C) :
    ∃ C : ℝ, ∀ q : Point,
      q ∈ interior (endHalfStrip (decide (i = 0))) →
      (if i = 0 then q.1 < -r else r < q.1) →
      ‖((A.features ∘ (R.chart i).toFun) q,
        fderiv ℝ (A.features ∘ (R.chart i).toFun) q (1, 0),
        fderiv ℝ (A.features ∘ (R.chart i).toFun) q (0, 1))‖ ≤ C := by
  let a := R.chart i
  let cap := if i = 0 then -(cutoff + 1) else cutoff + 1
  let frozen (t : ℝ) : Features × Raw :=
    (A₀.features (a.toFun (cap, t)), polygonRawSpherePoint (u (a.toFun (cap, t))))
  let moving : Point → Raw := polygonRawSpherePoint ∘ u ∘ a.toFun
  let input (q : Point) : Inputs := ((frozen q.2).1, (frozen q.2).2, moving q)
  have hcap : ∀ t ∈ Icc (0 : ℝ) 1, (cap, t) ∈ endHalfStrip (decide (i = 0)) := by
    intro t ht
    refine ⟨?_, ht⟩
    by_cases hi : i = 0 <;> simp [cap, hi] <;> linarith
  have hsliced : ContDiffOn ℝ ∞ (fun t : ℝ ↦ a.toFun (cap, t)) (Icc (0 : ℝ) 1) :=
    a.smooth.comp (contDiffOn_const.prodMk contDiffOn_id) hcap
  have hraw := (contMDiff_polygonRawSpherePoint.comp_contMDiffOn hu).contDiffOn
  have hfrozen : ContDiffOn ℝ ∞ frozen (Icc (0 : ℝ) 1) := by
    have hm : MapsTo (fun t : ℝ ↦ a.toFun (cap, t)) (Icc 0 1) d.surface :=
      fun t ht ↦ a.mapsTo_surface (hcap t ht)
    exact (A₀.contDiffOn_features.comp hsliced hm).prodMk (hraw.comp hsliced hm)
  have hfrD := hfrozen.continuousOn_fderivWithin (uniqueDiffOn_Icc zero_lt_one) (by simp)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hfrD
  obtain ⟨C, hC, hCmov⟩ := hMoving
  obtain ⟨K, hK, hKval⟩ := exists_graphPolygonRotationParameters_norm_bound (n := n) (E := E)
  obtain ⟨L, hL, hLder⟩ := exists_graphPolygonReclipFeatures_fderiv_bound (n := n) (E := E)
  let J := max (max 0 B) C
  refine ⟨max K (L * J), fun q hq hlen ↦ ?_⟩
  let U := interior (endHalfStrip (decide (i = 0))) ∩
    {q : Point | if i = 0 then q.1 < -r else r < q.1}
  have hU : IsOpen U := isOpen_interior.inter (by
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact isOpen_lt (continuous_fst : Continuous (Prod.fst : Point → ℝ)) continuous_const
    · simp only [hi, ite_false]
      exact isOpen_lt continuous_const (continuous_fst : Continuous (Prod.fst : Point → ℝ)))
  have hEq (z : Point) (hz : z ∈ U) :
      (A.features ∘ a.toFun) z = graphPolygonReclipFeatures (input z) := by
    have hzEnd := interior_subset hz.1
    have hlen' : if i = 0 then z.1 ≤ -(cutoff + 1) else cutoff + 1 ≤ z.1 := by
      have h := hz.2
      by_cases hi : i = 0 <;> simp [hi] at h ⊢ <;> linarith
    have he := clippedSource_end_cap R hc i z hzEnd hlen'
    change R.clippedSource cutoff (a.toFun z) = a.toFun (cap, z.2) at he
    simpa only [Function.comp_apply, he, input, frozen, moving] using hReclip (a.toFun z)
      (a.mapsTo_surface hzEnd)
  have hqV : q ∈ U := ⟨hq, hlen⟩
  have hqTime : q.2 ∈ Ioo (0 : ℝ) 1 := by
    exact ((mem_interior_endHalfStrip_iff _ _).1 hq).2
  have htI : Icc (0 : ℝ) 1 ∈ 𝓝 q.2 :=
    mem_of_superset (isOpen_Ioo.mem_nhds hqTime) Ioo_subset_Icc_self
  have hfD := (hfrozen.differentiableOn (by simp)).differentiableAt htI
  have hb (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) : ‖fderiv ℝ frozen t‖ ≤ J := by
    have htN := mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self
    have h := hB t (Ioo_subset_Icc_self ht)
    rw [fderivWithin_of_mem_nhds htN] at h
    exact h.trans ((le_max_right 0 B).trans (le_max_left _ _))
  have hmove : DifferentiableAt ℝ moving q :=
    ((hraw.comp a.smooth a.mapsTo_surface).differentiableOn (by simp)).differentiableAt
      (mem_interior_iff_mem_nhds.1 hq)
  let U₂ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let assoc := (ContinuousLinearEquiv.prodAssoc ℝ Features Raw Raw).toContinuousLinearMap
  let D₀ := ((fderiv ℝ frozen q.2).comp U₂).prod (fderiv ℝ moving q)
  have hInd : HasFDerivAt input (assoc.comp D₀) q := by
    have h := hfD.hasFDerivAt.comp q U₂.hasFDerivAt
    exact assoc.hasFDerivAt.comp q (h.prodMk hmove.hasFDerivAt)
  have hIndBound (v : Point) (hv : ‖v‖ ≤ 1) : ‖((assoc.comp D₀) v)‖ ≤ J := by
    change ‖((fderiv ℝ frozen q.2 v.2).1,
        (fderiv ℝ frozen q.2 v.2).2, fderiv ℝ moving q v)‖ ≤ J
    rw [Prod.norm_def, Prod.norm_def]
    apply max_le
    · exact (norm_fst_le (fderiv ℝ frozen q.2 v.2)).trans
        (((fderiv ℝ frozen q.2).le_opNorm v.2).trans
          (mul_le_of_le_one_right (norm_nonneg _) ((norm_snd_le v).trans hv)) |>.trans (hb q.2 hqTime))
    · apply max_le
      · exact (norm_snd_le (fderiv ℝ frozen q.2 v.2)).trans
          (((fderiv ℝ frozen q.2).le_opNorm v.2).trans
            (mul_le_of_le_one_right (norm_nonneg _) ((norm_snd_le v).trans hv)) |>.trans (hb q.2 hqTime))
      · exact ((fderiv ℝ moving q).le_opNorm v).trans
          ((mul_le_of_le_one_right (norm_nonneg _) hv).trans ((hCmov q hq hlen).trans (le_max_right _ _)))
  have hlen' : if i = 0 then q.1 ≤ -(cutoff + 1) else cutoff + 1 ≤ q.1 := by
    by_cases hi : i = 0 <;> simp [hi] at hlen ⊢ <;> linarith
  have he := clippedSource_end_cap R hc i q (interior_subset hq) hlen'
  change R.clippedSource cutoff (a.toFun q) = a.toFun (cap, q.2) at he
  have hdist : dist (u (a.toFun (cap, q.2))) (u (a.toFun q)) < 1 := by
    simpa only [he] using hClose (a.toFun q) (a.mapsTo_surface (interior_subset hq))
  have hDomain : input q ∈ graphPolygonReclipFeatureDomain := by
    intro j
    exact rotationPairDenominator_ne_zero_of_dist_lt ((dist_le_pi_dist _ _ j).trans_lt hdist)
  have hOuter := ((contDiffOn_graphPolygonReclipFeatures (n := n) (E := E)
    (input q) hDomain).contDiffAt (isOpen_graphPolygonReclipFeatureDomain.mem_nhds hDomain))
    |>.differentiableAt (by simp)
  have hEqN : (A.features ∘ a.toFun) =ᶠ[𝓝 q] graphPolygonReclipFeatures ∘ input := by
    filter_upwards [hU.mem_nhds hqV] with z hz using hEq z hz
  have hFK : ‖fderiv ℝ graphPolygonReclipFeatures (input q)‖ ≤ L :=
    hLder (A₀.parameters (a.toFun (cap, q.2))) (u (a.toFun (cap, q.2))) (u (a.toFun q)) hdist.le
  have hJv (v : Point) (hv : ‖v‖ ≤ 1) : ‖fderiv ℝ (A.features ∘ a.toFun) q v‖ ≤ L * J := by
    rw [hEqN.fderiv_eq, (hOuter.hasFDerivAt.comp q hInd).fderiv, ContinuousLinearMap.comp_apply]
    exact ((fderiv ℝ graphPolygonReclipFeatures (input q)).le_opNorm _).trans
      (mul_le_mul hFK (hIndBound v hv) (norm_nonneg _) hL)
  rw [Prod.norm_def, Prod.norm_def]
  exact max_le ((hKval (A.parameters (a.toFun q))).trans (le_max_left _ _))
    ((max_le (hJv (1, 0) (by simp [Prod.norm_def])) (hJv (0, 1) (by simp [Prod.norm_def]))).trans
      (le_max_right _ _))

end JainFirst.Floer.V4
