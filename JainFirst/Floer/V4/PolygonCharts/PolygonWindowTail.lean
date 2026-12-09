module

public import JainFirst.Floer.Polygon
public import JainFirst.Floer.V4.PolygonCharts.PolygonEndFirstJet

/-! An actual window supported away from every puncture vanishes on
uniformly deep original collars, including the transverse edges. -/

public noncomputable section

open Filter Function Metric Set
open scoped Topology

namespace JainFirst.Floer.V4

variable {n : ℕ} {d : PolygonDomain n}

theorem eventually_polygonWindow_zero_on_end (χ : ℂ → ℝ)
    (hχ : tsupport χ ⊆ (range d.puncture)ᶜ) {i : Fin (n+1)} (c : StripLikeEnd d i) :
    ∀ᶠ s in endFilter (decide (i = 0)), ∀ t ∈ Icc (0 : ℝ) 1, χ (c.toFun (s,t)) = 0 := by
  have hp : d.puncture i ∈ (tsupport χ)ᶜ := fun h ↦ (hχ h) (mem_range_self i)
  obtain ⟨ε,hε,hBall⟩ := Metric.isOpen_iff.1 (isClosed_tsupport χ).isOpen_compl _ hp
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 c.tendsTo_puncture ε hε] with s hs t ht
  have h : c.toFun (s,t) ∈ ball (d.puncture i) ε := by
    rw [mem_ball,dist_comm]
    exact hs t ht
  by_contra hn
  exact (hBall h) (subset_closure (mem_support.2 hn))

theorem exists_polygonWindow_zero_on_tails (χ : ℂ → ℝ)
    (hχ : tsupport χ ⊆ (range d.puncture)ᶜ) (charts : ∀ i : Fin (n+1), StripLikeEnd d i) :
    ∃ R ≥ (0 : ℝ), ∀ (i : Fin (n+1)) (s : ℝ), (if i = 0 then s ≤ -R else R ≤ s) →
      ∀ t ∈ Icc (0 : ℝ) 1, χ ((charts i).toFun (s,t)) = 0 := by
  obtain ⟨R,hR,hCut⟩ := exists_common_polygonEnd_cutoff
    (fun i s _ ↦ ∀ t ∈ Icc (0 : ℝ) 1, χ ((charts i).toFun (s,t)) = 0)
    (fun i ↦ (eventually_polygonWindow_zero_on_end χ hχ (charts i)).mono fun _ hs _ _ ↦ hs)
  refine ⟨R+1,by linarith,fun i s hs ↦ hCut i s ?_ (1/2) (by norm_num)⟩
  by_cases hi : i = 0
  · rw [ite_eq_left hi] at hs ⊢
    linarith
  · rw [ite_eq_right hi] at hs ⊢
    linarith

end JainFirst.Floer.V4
