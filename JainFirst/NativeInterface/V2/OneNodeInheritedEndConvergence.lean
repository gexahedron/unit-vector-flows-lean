module

public import JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodeInheritedEnds
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence

/-!
Compare the inherited charts with any component rescalings realizing their
clusters. Three matched limit punctures control the relative Möbius gauge.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

private theorem uniqueDiffOn_halfStrip (out : Bool) : UniqueDiffOn ℝ (endHalfStrip out) := by
  cases out
  · exact (uniqueDiffOn_Ici (0 : ℝ)).prod uniqueDiffOn_Icc_zero_one
  · exact (uniqueDiffOn_Iic (0 : ℝ)).prod uniqueDiffOn_Icc_zero_one

/-- The relative Möbius estimates also apply to every derivative of a fixed
strip chart composed on the source side, including at its two edges. -/
theorem discAutomorphism_tendsto_end_jets_of_three_matches
    (f : ℕ → DiscAutomorphism) (x y : ℕ → Fin 3 → ℂ) (marks : Fin 3 → ℂ)
    (hmarks : Injective marks) (hx : ∀ i, Tendsto (fun k ↦ x k i) atTop (𝓝 (marks i)))
    (hy : ∀ i, Tendsto (fun k ↦ y k i) atTop (𝓝 (marks i)))
    (hxdisc : ∀ k i, x k i ∈ closedDisc) (hmatch : ∀ k i, (f k).toFun (x k i) = y k i)
    {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)} (A : StripLikeEnd d i)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0)))
    (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r ((f k).toFun ∘ A.toFun) (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r A.toFun (endHalfStrip (decide (i = 0)))) atTop K := by
  choose c a ha hform using fun k ↦ exists_fractionalLinear (f k)
  have hcoeff := tendsto_fractionalLinear_coefficients f x y marks hmarks hx hy hxdisc hmatch c a ha hform
  let p₀ : ℂ × ℂ := (1, 0)
  let P := closedBall p₀ (1 / 2)
  let S := endHalfStrip (decide (i = 0))
  let qmap (q : (ℂ × ℂ) × (ℝ × ℝ)) : (ℂ × ℂ) × ℂ := (q.1, A.toFun q.2)
  let g (q : (ℂ × ℂ) × (ℝ × ℝ)) := fractionalLinear (qmap q)
  let jet (q : (ℂ × ℂ) × (ℝ × ℝ)) :=
    iteratedFDerivWithin ℝ r (fun z ↦ g (q.1, z)) S q.2
  have hmap : MapsTo qmap (P ×ˢ S) (P ×ˢ closedDisc) := fun _ hq ↦
    ⟨hq.1, (A.mapsTo_surface hq.2).1⟩
  have hmapsnd : MapsTo Prod.snd (P ×ˢ S) S := fun _ hq ↦ hq.2
  have hqmap : ContDiffOn ℝ ∞ qmap (P ×ˢ S) :=
    contDiffOn_fst.prodMk (A.smooth.comp contDiffOn_snd hmapsnd)
  have hg : ContDiffOn ℝ ∞ g (P ×ˢ S) :=
    (contDiffOn_fractionalLinear (S := closedDisc) Subset.rfl).comp hqmap hmap
  have hP : UniqueDiffOn ℝ P := uniqueDiffOn_closedBall_of_pos p₀ (by norm_num)
  have hjets : ContinuousOn jet (P ×ˢ S) :=
    hg.continuousOn_iteratedFDerivWithin_prod_right (hP.prod (uniqueDiffOn_halfStrip _)) r (by simp)
  have hcpt : IsCompact (P ×ˢ K) := (isCompact_closedBall _ _).prod hK
  have hUC := hcpt.uniformContinuousOn_of_continuous (hjets.mono (prod_mono Subset.rfl hKS))
  have hin : ∀ᶠ k in atTop, ∀ z ∈ K, ((c k, a k), z) ∈ P ×ˢ K := by
    filter_upwards [hcoeff.eventually (ball_mem_nhds p₀ (by norm_num : (0 : ℝ) < 1 / 2))]
      with k hk z hz
    exact ⟨ball_subset_closedBall hk, hz⟩
  have h₀ : ∀ z ∈ K, (p₀, z) ∈ P ×ˢ K := fun z hz ↦
    ⟨mem_closedBall_self (by norm_num), hz⟩
  have hinput : TendstoUniformlyOn (fun k z ↦ ((c k, a k), z)) (fun z ↦ (p₀, z)) atTop K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hcoeff ε hε] with k hk z _
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_comm]
    exact hk
  have h := UniformContinuousOn.comp_tendstoUniformlyOn_eventually hin h₀ hUC hinput
  have hleft (k : ℕ) : EqOn (fun z ↦ jet ((c k, a k), z))
      (iteratedFDerivWithin ℝ r ((f k).toFun ∘ A.toFun) S) K := by
    intro z hz
    apply iteratedFDerivWithin_congr _ (hKS hz) r
    intro w hw
    exact (hform k (A.mapsTo_surface hw).1).symm
  have hzero : (fun z ↦ g (p₀, z)) = A.toFun := by
    funext z
    simp only [g, qmap, p₀, fractionalLinear, map_zero, zero_mul, sub_zero, div_one, one_mul]
  exact (h.congr (Eventually.of_forall hleft)).congr_right (fun z _ ↦ by simp only [jet, hzero, S])

end JainFirst.Floer.V4

namespace JainFirst.NativeInterface.V2

open Floer Floer.StableStrip

set_option backward.isDefEq.respectTransparency false

private theorem scaleAt_tendsto_zero (seq : ℕ → SewingParameters 1 0)
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    Tendsto (fun k ↦ scaleAt (seq k)) atTop (𝓝 0) := by
  have h := (contDiff_scaleAt.continuous.continuousAt (x := oneNodeParameter 0)).tendsto.comp hzero
  simpa only [Function.comp_def, scaleAt_zero oneNodeParameter_nodal] using h

theorem eventually_oneNodeEndScale (seq : ℕ → SewingParameters 1 0)
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) :
    ∀ᶠ k in atTop, oneNodeScale ((seq k).1 0) < oneNodeEndScale :=
  (scaleAt_tendsto_zero seq hzero).eventually (Iio_mem_nhds oneNodeEndScale_pos)

/-- Recovery of the sewing parameters also recovers the four inherited collars
on the original normalized parent domains. -/
theorem oneNodeSewing_recoversInheritedEnds {O : Type} (X Y : Fin 3 → O)
    (ds : ℕ → Domain 3) (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (hlim : ∃ φ, TreeConformalLimit (oneNodeParentLabels X Y) ds (oneNodeTree X Y) φ) :
    ∃ seq : ℕ → SewingParameters 1 0, Tendsto seq atTop (𝓝 (oneNodeParameter 0)) ∧
      ∀ᶠ k in atTop, SewingPositive (seq k) ∧ oneNodeScale ((seq k).1 0) < oneNodeEndScale ∧
        oneNodeParentDomain (seq k) = ds k ∧
        ∃ ends : ∀ i : Fin 4, StripLikeEnd (ds k) i,
          (∀ i q, (ends i).toFun q = (oneNodeSewingGauge (oneNodeEndVertex i) (seq k)).toFun
            ((stableEndChart normalizedTriangle (oneNodeEndMark i)).toFun q)) ∧
          Pairwise fun i j : Fin 4 ↦
            Disjoint ((ends i).toFun '' endHalfStrip (decide (i = 0)))
              ((ends j).toFun '' endHalfStrip (decide (j = 0))) := by
  obtain ⟨seq, hrecover, hzero⟩ := oneNodeSewing_recoversTree X Y ds hds hlim
  refine ⟨seq, hzero, ?_⟩
  filter_upwards [hrecover, eventually_oneNodeEndScale seq hzero] with k hk hsmall
  obtain ⟨hp, heq⟩ := hk
  refine ⟨hp, hsmall, heq, ?_⟩
  rw [← heq]
  exact ⟨oneNodeInheritedEndChart (seq k) hp hsmall,
    oneNodeInheritedEndChart_apply (seq k) hp hsmall,
    oneNodeInheritedEndChart_separated (seq k) hp hsmall⟩

private theorem oneNodeSewingGauge_componentLimit {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (v : Fin 2) :
    Floer.V4.ComponentLimit (oneNodeParentLabels X Y) (![X, Y] v)
      (fun k ↦ oneNodeParentDomain (seq k)) normalizedTriangle
      (fun k ↦ oneNodeSewingGauge v (seq k)) (oneNodeCluster v) := by
  have hs := scaleAt_tendsto_zero seq hzero
  fin_cases v
  · simpa [oneNodeParentDomain_pos _ (hseq _), oneNodeSewingGauge, hseq, oneNodeGauge, oneNodeCluster]
      using root_componentLimit X Y (fun k ↦ scaleAt (seq k))
        (fun k ↦ scaleAt_pos (hseq k)) (fun k ↦ scaleAt_lt_one (seq k)) hs
  · have hcase {α : Type} (x y : α) : Fin.cases x (fun _ : Fin 1 ↦ y) (1 : Fin 2) = y := by
      change Fin.cases x (fun _ : Fin 1 ↦ y) (Fin.succ (0 : Fin 1)) = y
      rw [Fin.cases_succ]
    simpa [oneNodeParentDomain_pos _ (hseq _), oneNodeSewingGauge, hseq, oneNodeGauge,
      oneNodeCluster, hcase] using child_componentLimit X Y hleft hright (fun k ↦ scaleAt (seq k))
        (fun k ↦ scaleAt_pos (hseq k)) (fun k ↦ scaleAt_lt_one (seq k)) hs

/-- The actual inherited half-strip charts converge in every derivative in any
rescalings with the specified component limit. The length shift is zero. -/
theorem oneNodeInheritedEndChart_tendsto {O : Type} (X Y : Fin 3 → O)
    (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    (hsmall : ∀ k, oneNodeScale ((seq k).1 0) < oneNodeEndScale)
    (hzero : Tendsto seq atTop (𝓝 (oneNodeParameter 0))) (v : Fin 2)
    (φ : ℕ → DiscAutomorphism)
    (hφ : Floer.V4.ComponentLimit (oneNodeParentLabels X Y) (![X, Y] v)
      (fun k ↦ oneNodeParentDomain (seq k)) normalizedTriangle φ (oneNodeCluster v))
    (i : Fin 4) (hi : ∀ j, oneNodeCluster v j = oneNodeCluster v i → j = i)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hKS : K ⊆ endHalfStrip (decide (i = 0)))
    (r : ℕ) :
    TendstoUniformlyOn
      (fun k ↦ iteratedFDerivWithin ℝ r
        ((φ k).invFun ∘ (oneNodeInheritedEndChart (seq k) (hseq k) (hsmall k) i).toFun)
        (endHalfStrip (decide (i = 0))))
      (iteratedFDerivWithin ℝ r (stableEndChart normalizedTriangle (oneNodeCluster v i)).toFun
        (endHalfStrip (decide (i = 0)))) atTop K := by
  have hv := (oneNodeCluster_singleton_iff v i).1 hi
  subst v
  rw [oneNodeCluster_endMark]
  let v := oneNodeEndVertex i
  let ψ (k : ℕ) := oneNodeSewingGauge v (seq k)
  let f (k : ℕ) := (ψ k).trans (φ k).symm
  let ds (k : ℕ) := oneNodeParentDomain (seq k)
  let A := stableEndChart normalizedTriangle (oneNodeEndMark i)
  have hb : decide (oneNodeEndMark i = 0) = decide (i = 0) := decide_eq_decide.mpr (endMark_output i)
  have hψ := oneNodeSewingGauge_componentLimit X Y hleft hright seq hseq hzero v
  choose j hj using hφ.1
  let x (k : ℕ) (l : Fin 3) := (ψ k).invFun ((ds k).puncture (j l))
  let y (k : ℕ) (l : Fin 3) := (φ k).invFun ((ds k).puncture (j l))
  have hclosed (k : ℕ) (l : Fin 3) : (ds k).puncture (j l) ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary (j l))
  have hmatch (k : ℕ) (l : Fin 3) : (f k).toFun (x k l) = y k l := by
    change (φ k).invFun ((ψ k).toFun ((ψ k).invFun ((ds k).puncture (j l)))) = _
    rw [(ψ k).inverse.2 (hclosed k l)]
  have hx (l : Fin 3) : Tendsto (fun k ↦ x k l) atTop (𝓝 (normalizedTriangle.puncture l)) := by
    simpa only [x, ψ, ds, v, hj l] using hψ.2.2.1 (j l)
  have hy (l : Fin 3) : Tendsto (fun k ↦ y k l) atTop (𝓝 (normalizedTriangle.puncture l)) := by
    simpa only [y, ds, hj l] using hφ.2.2.1 (j l)
  have H := Floer.V4.discAutomorphism_tendsto_end_jets_of_three_matches f x y
    normalizedTriangle.puncture (Floer.V4.polygonDomain_puncture_injective normalizedTriangle)
    hx hy (fun k l ↦ (ψ k).mapsTo_closed_inv (hclosed k l)) hmatch A K hK (hb.symm ▸ hKS) r
  simpa only [oneNodeInheritedEndChart_apply, hb, A, f, ψ, v, DiscAutomorphism.trans,
    DiscAutomorphism.symm, Function.comp_def] using H

end JainFirst.NativeInterface.V2
