module

public import JainFirst.NativeInterface.V2.TwoEdgeCornerChart
import all JainFirst.NativeInterface.V2.TwoEdgeCornerChart
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodeRecovery
import all JainFirst.NativeInterface.V2.OneNodeSecondInput
import all JainFirst.NativeInterface.V2.QuadrilateralReflection
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V4.RelativeRescaling

/-!
Reverse recovery for the two-edge star. The two node-collapse conditions
recover the ordered root clusters from arbitrary rescaling witnesses.
The three fixed marks identify the limiting root gauge, and the two
quadrilateral inverses recover the positive chart coordinates.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped ComplexConjugate Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.TwoEdgeCorner

open Floer

set_option backward.isDefEq.respectTransparency false

private theorem origin_mem_surface {n : ℕ} (d : Domain n) : (0 : ℂ) ∈ d.surface := by
  refine ⟨by simp, ?_⟩
  rintro ⟨i, hi⟩
  have hn := mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary i)
  rw [hi, norm_zero] at hn
  norm_num at hn

private theorem parent_cluster_of_child_nonoutput {O : Type} {m : ℕ}
    {P : Fin 5 → O} {R : Fin (m + 2) → O} {C : Fin 3 → O}
    {ds : ℕ → Domain 4} {d : Domain (m + 1)} {φ ψ : ℕ → DiscAutomorphism}
    {π : Fin 5 → Fin (m + 2)} {ρ : Fin 5 → Fin 3} {node : Fin (m + 2)}
    (hφ : Floer.V4.ComponentLimit P R ds d φ π)
    (hψ : Floer.V4.ComponentLimit P C ds normalizedTriangle ψ ρ)
    (hf : Tendsto (fun k ↦ (φ k).invFun ((ψ k).toFun 0)) atTop (𝓝 (d.puncture node)))
    (hg : Tendsto (fun k ↦ (ψ k).invFun ((φ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 0)))
    {i : Fin 5} (hi : ρ i ≠ 0) : π i = node := by
  let f (k : ℕ) : DiscAutomorphism := (ψ k).trans (φ k).symm
  let z (k : ℕ) := (ψ k).invFun ((ds k).puncture i)
  have hmark (k : ℕ) : (ds k).puncture i ∈ closedDisc :=
    sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i)
  have hz (k : ℕ) : z k ∈ closedDisc := (ψ k).mapsTo_closed_inv (hmark k)
  have hg' : Tendsto (fun k ↦ (f k).invFun 0) atTop (𝓝 (1 : ℂ)) := by
    simpa only [f, DiscAutomorphism.trans, DiscAutomorphism.symm, Function.comp_def, triangle_puncture_0] using hg
  have hne : normalizedTriangle.puncture (ρ i) ≠ 1 := by
    rw [← triangle_puncture_0]
    exact (Floer.V4.polygonDomain_puncture_injective normalizedTriangle).ne hi
  have h := discAutomorphism_tendsto_away_from_one f hg' hf z hz hne (hψ.2.2.1 i)
  have ht : Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop (𝓝 (d.puncture node)) := by
    refine h.congr fun k ↦ ?_
    change (φ k).invFun ((ψ k).toFun ((ψ k).invFun ((ds k).puncture i))) = _
    rw [(ψ k).inverse.2 (hmark k)]
  exact Floer.V4.polygonDomain_puncture_injective d (tendsto_nhds_unique (hφ.2.2.1 i) ht)

private theorem two_ordered_parent_marks_of_child
    {π : Fin 5 → Fin (m + 2)} {ρ : Fin 5 → Fin 3} {node : Fin (m + 2)}
    (hρ : Surjective ρ) (hρ0 : ρ 0 = 0) (hcluster : ∀ i, ρ i ≠ 0 → π i = node) :
    ∃ i j : Fin 5, i ≠ 0 ∧ i < j ∧ π i = node ∧ π j = node ∧ ρ i ≠ 0 ∧ ρ j ≠ 0 := by
  obtain ⟨i, hi⟩ := hρ 1
  obtain ⟨j, hj⟩ := hρ 2
  have hi' : ρ i ≠ 0 := hi ▸ by decide
  have hj' : ρ j ≠ 0 := hj ▸ by decide
  have hi0 : i ≠ 0 := fun e ↦ hi' (e ▸ hρ0)
  have hj0 : j ≠ 0 := fun e ↦ hj' (e ▸ hρ0)
  have hij : i ≠ j := fun e ↦ (by decide : (1 : Fin 3) ≠ 2) (hi.symm.trans (e ▸ hj))
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨i, j, hi0, h, hcluster i hi', hcluster j hj', hi', hj'⟩
  · exact ⟨j, i, hj0, h, hcluster j hj', hcluster i hi', hj', hi'⟩

private theorem parent_index_lt_of_cluster_lt {O : Type} {m : ℕ}
    {P : Fin 5 → O} {R : Fin (m + 2) → O}
    {ds : ℕ → Domain 4} {d : Domain (m + 1)} {φ : ℕ → DiscAutomorphism}
    {π : Fin 5 → Fin (m + 2)} (hφ : Floer.V4.ComponentLimit P R ds d φ π)
    {i j : Fin 5} (hi : π i ≠ 0) (hij : π i < π j) : i < j := by
  by_contra! h
  have hne : j ≠ i := fun he ↦ hij.ne (he ▸ rfl)
  have hji := lt_of_le_of_ne h hne
  have hj0 : j ≠ 0 := by
    rintro rfl
    rw [hφ.2.1] at hij
    exact (not_lt_of_ge (Fin.zero_le _)) hij
  have h0j : (0 : Fin 5) < j := Fin.pos_iff_ne_zero.mpr hj0
  have hπ0j : π 0 ≠ π j := by
    rw [hφ.2.1]
    exact ((Fin.zero_le (π i)).trans_lt hij).ne
  have hπ0i : π 0 ≠ π i := by rwa [hφ.2.1, ne_comm]
  rcases componentLimit_cluster_cyclic P R ds d φ π hφ h0j hji hπ0j hij.ne.symm hπ0i with h | h | h
  · exact hij.not_gt h.2
  · exact (not_lt_of_ge (Fin.zero_le _)) (hφ.2.1 ▸ h.2)
  · exact (not_lt_of_ge (Fin.zero_le _)) (hφ.2.1 ▸ h.1)

private theorem four_ordered_positive_indices {i j l r : Fin 5}
    (hi : i ≠ 0) (hij : i < j) (hjl : j < l) (hlr : l < r) :
    i = 1 ∧ j = 2 ∧ l = 3 ∧ r = 4 := by
  have hi' : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  simp only [Fin.lt_def] at hij hjl hlr
  have hi₁ : i.val = 1 := by omega
  have hj₂ : j.val = 2 := by omega
  have hl₃ : l.val = 3 := by omega
  have hr₄ : r.val = 4 := by omega
  exact ⟨Fin.ext hi₁, Fin.ext hj₂, Fin.ext hl₃, Fin.ext hr₄⟩

private theorem origin_clusters_of_components {O : Type} (X Y Z : Fin 3 → O)
    (ds : ℕ → Domain 4) (φ ψ χ : ℕ → DiscAutomorphism) (π ρ σ : Fin 5 → Fin 3)
    (hφ : Floer.V4.ComponentLimit (parentLabels X Y Z) X ds normalizedTriangle φ π)
    (hψ : Floer.V4.ComponentLimit (parentLabels X Y Z) Y ds normalizedTriangle ψ ρ)
    (hχ : Floer.V4.ComponentLimit (parentLabels X Y Z) Z ds normalizedTriangle χ σ)
    (hL : Tendsto (fun k ↦ (φ k).invFun ((ψ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 1)))
    (hL' : Tendsto (fun k ↦ (ψ k).invFun ((φ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 0)))
    (hR : Tendsto (fun k ↦ (φ k).invFun ((χ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 2)))
    (hR' : Tendsto (fun k ↦ (χ k).invFun ((φ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 0))) :
    π = rootCluster := by
  obtain ⟨i, j, hi0, hij, hi, hj, _, _⟩ := two_ordered_parent_marks_of_child hψ.1 hψ.2.1
    (fun _ ↦ parent_cluster_of_child_nonoutput hφ hψ hL hL')
  obtain ⟨l, r, _, hlr, hl, hr, _, _⟩ := two_ordered_parent_marks_of_child hχ.1 hχ.2.1
    (fun _ ↦ parent_cluster_of_child_nonoutput hφ hχ hR hR')
  have hjl : j < l := parent_index_lt_of_cluster_lt hφ (hj ▸ by decide) (hj ▸ hl ▸ by decide)
  obtain ⟨rfl, rfl, rfl, rfl⟩ := four_ordered_positive_indices hi0 hij hjl hlr
  funext i
  fin_cases i
  · exact hφ.2.1
  · exact hi
  · exact hj
  · exact hl
  · exact hr

private def parentAnchors : Fin 3 → Fin 5 := ![0, 1, 4]

private theorem normalized_parent_anchor (d : Domain 4) (hd : d ∈ NormalizedDomain 4) (i : Fin 3) :
    d.puncture (parentAnchors i) = normalizedTriangle.puncture i := by
  have h : d.angle (parentAnchors i) = normalizedTriangle.angle i := by
    fin_cases i
    · exact hd.1
    · exact hd.2.2 1 rfl
    · exact hd.2.1
  unfold PolygonDomain.puncture
  rw [h]

private theorem tendsto_mark_of_fixed_inverse_anchors (φ : ℕ → DiscAutomorphism)
    (hanchors : ∀ i : Fin 3,
      Tendsto (fun k ↦ (φ k).invFun (normalizedTriangle.puncture i)) atTop
        (𝓝 (normalizedTriangle.puncture i)))
    {z : ℕ → ℂ} (hz : ∀ k, z k ∈ closedDisc) {w : ℂ}
    (hinv : Tendsto (fun k ↦ (φ k).invFun (z k)) atTop (𝓝 w)) :
    Tendsto z atTop (𝓝 w) := by
  let x (k : ℕ) (i : Fin 3) := (φ k).invFun (normalizedTriangle.puncture i)
  let y (_ : ℕ) (i : Fin 3) := normalizedTriangle.puncture i
  have hp (i : Fin 3) : normalizedTriangle.puncture i ∈ closedDisc :=
    sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i)
  have hxc (k : ℕ) (i : Fin 3) : x k i ∈ closedDisc := (φ k).mapsTo_closed_inv (hp i)
  have hxy (k : ℕ) (i : Fin 3) : (φ k).toFun (x k i) = y k i := (φ k).inverse.2 (hp i)
  choose c a ha hform using fun k ↦ Floer.V4.exists_fractionalLinear (φ k)
  have hP := Floer.V4.tendsto_fractionalLinear_coefficients φ x y normalizedTriangle.puncture
    (Floer.V4.polygonDomain_puncture_injective normalizedTriangle) hanchors (fun _ ↦ tendsto_const_nhds)
    hxc hxy c a ha hform
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [Function.comp_def] using
      (continuous_fst.tendsto ((1 : ℂ), (0 : ℂ))).comp hP
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (continuous_snd.tendsto ((1 : ℂ), (0 : ℂ))).comp hP
  have haStar : Tendsto (fun k ↦ (starRingEnd ℂ) (a k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.conjCLE.continuous.tendsto (0 : ℂ)).comp ha
  have hden : Tendsto (fun k ↦ 1 - (starRingEnd ℂ) (a k) * (φ k).invFun (z k)) atTop (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (haStar.mul hinv)
  have h := hc.mul ((hinv.sub ha).div hden one_ne_zero)
  simp only [sub_zero, div_one, one_mul] at h
  exact h.congr fun k ↦ (hform k ((φ k).mapsTo_closed_inv (hz k))).symm.trans ((φ k).inverse.2 (hz k))

private theorem parent_marks_of_component {O : Type} {m : ℕ}
    {P : Fin 5 → O} {R : Fin (m + 2) → O}
    {ds : ℕ → Domain 4} {d : Domain (m + 1)} {φ : ℕ → DiscAutomorphism}
    {π : Fin 5 → Fin (m + 2)}
    (hds : ∀ k, ds k ∈ NormalizedDomain 4)
    (hφ : Floer.V4.ComponentLimit P R ds d φ π)
    (hanchor : ∀ i : Fin 3, d.puncture (π (parentAnchors i)) = normalizedTriangle.puncture i)
    (i : Fin 5) : Tendsto (fun k ↦ (ds k).puncture i) atTop (𝓝 (d.puncture (π i))) := by
  apply tendsto_mark_of_fixed_inverse_anchors φ _ _ (hφ.2.2.1 i)
  · intro j
    simpa only [normalized_parent_anchor _ (hds _), hanchor] using hφ.2.2.1 (parentAnchors j)
  · exact fun k ↦ sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i)

private theorem origin_moving_marks {O : Type} (X Y Z : Fin 3 → O)
    (ds : ℕ → Domain 4) (hds : ∀ k, ds k ∈ NormalizedDomain 4)
    (φ : Fin 3 → ℕ → DiscAutomorphism)
    (h : TreeConformalLimit (parentLabels X Y Z) ds (tree X Y Z) φ) :
    Tendsto (fun k ↦ (ds k).puncture 2) atTop (𝓝 (normalizedTriangle.puncture 1)) ∧
    Tendsto (fun k ↦ (ds k).puncture 3) atTop (𝓝 (normalizedTriangle.puncture 2)) := by
  have hcomp (v : Fin 3) :
      ∃ π, Floer.V4.ComponentLimit (parentLabels X Y Z) (![X, Y, Z] v)
        ds normalizedTriangle (φ v) π := by
    obtain ⟨n, m, hn, hm, π, hπ⟩ := h.2.2.1 v
    change 2 = m + 1 at hm
    have hn' : n = 3 := by omega
    have hm' : m = 1 := by omega
    subst n
    subst m
    exact ⟨π, hπ⟩
  obtain ⟨π, hπ⟩ := hcomp 0
  obtain ⟨ρ, hρ⟩ := hcomp 1
  obtain ⟨σ, hσ⟩ := hcomp 2
  have h₀ := h.2.2.2 (0 : Fin 2)
  have h₁ := h.2.2.2 (1 : Fin 2)
  have hsing : ({0} : Set ℂ) ⊆ normalizedTriangle.surface :=
    singleton_subset_iff.mpr (origin_mem_surface normalizedTriangle)
  have hπ' := origin_clusters_of_components X Y Z ds (φ 0) (φ 1) (φ 2) π ρ σ hπ hρ hσ
    ((h₀.1 {0} isCompact_singleton hsing).tendsto_at (mem_singleton (0 : ℂ)))
    ((h₀.2 {0} isCompact_singleton hsing).tendsto_at (mem_singleton (0 : ℂ)))
    ((h₁.1 {0} isCompact_singleton hsing).tendsto_at (mem_singleton (0 : ℂ)))
    ((h₁.2 {0} isCompact_singleton hsing).tendsto_at (mem_singleton (0 : ℂ)))
  subst π
  have hanchor (i : Fin 3) : normalizedTriangle.puncture (rootCluster (parentAnchors i)) =
      normalizedTriangle.puncture i := by
    fin_cases i <;> rfl
  exact ⟨parent_marks_of_component hds hπ hanchor 2, parent_marks_of_component hds hπ hanchor 3⟩

private theorem recoverScale_tendsto_at_mark (ds : ℕ → NormalizedDomain 3) (r : ℝ)
    (hmove : Tendsto (fun k ↦ (ds k).val.puncture 2) atTop (𝓝 (realCayley (movingMark (oneNodeScale r))))) :
    Tendsto (fun k ↦ recoverScale (ds k)) atTop (𝓝 (oneNodeScale r)) := by
  let x := movingMark (oneNodeScale r)
  have hne : realCayley x ≠ 1 := by
    unfold realCayley cayley
    intro h
    have hden := add_I_ne_zero_of_im_nonneg (z := (x : ℂ)) (by simp)
    rw [div_eq_one_iff_eq hden] at h
    have hm := congrArg Complex.im h
    norm_num at hm
  have hx : inverseCayley (realCayley x) = (x : ℂ) :=
    inverseCayley_cayley (show 0 ≤ (x : ℂ).im by simp)
  have hcoord (k : ℕ) : inverseCayley ((ds k).val.puncture 2) =
      (boundaryCayleyCoordinate ((ds k).val.angle 2) : ℂ) := by
    change inverseCayley (phase ((ds k).val.angle 2)) = _
    rw [phase_eq_cayley (normalized_angle_two_mem (ds k)), inverseCayley_cayley (by simp)]
  have h := (inverseCayley_continuousAt hne).tendsto.comp hmove
  change Tendsto _ atTop (𝓝 (inverseCayley (realCayley x))) at h
  simp only [Function.comp_def, hx, hcoord] at h
  have hR : Tendsto (fun k ↦ boundaryCayleyCoordinate ((ds k).val.angle 2)) atTop (𝓝 x) := by
    simpa only [Function.comp_def, ofReal_re] using (Complex.continuous_re.tendsto (x : ℂ)).comp h
  have hx' : (x - a) / separation = oneNodeScale r := by
    rw [show x = a + oneNodeScale r * separation from rfl, add_sub_cancel_left, mul_div_cancel_right₀ _ separation_pos.ne']
  rw [← hx']
  exact (hR.sub (tendsto_const_nhds (x := a))).div_const separation

private theorem recoverParameter_tendsto_at_scale (ds : ℕ → NormalizedDomain 3) (r : ℝ)
    (hs : Tendsto (fun k ↦ recoverScale (ds k)) atTop (𝓝 (oneNodeScale r))) :
    Tendsto (fun k ↦ recoverParameter (ds k)) atTop (𝓝 r) := by
  have hval : 1 - 4 * oneNodeScale r = Real.exp (-r) := by unfold oneNodeScale; ring
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (hs.const_mul 4)
  rw [hval] at h
  have hlog := (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp h
  simpa only [recoverParameter, Function.comp_def, Real.log_exp, neg_neg] using hlog.neg

private theorem chart_inverse_of_moving_marks (ds : ℕ → Domain 4)
    (hds : ∀ k, ds k ∈ NormalizedDomain 4) (r u : ℝ)
    (hleft : Tendsto (fun k ↦ (ds k).puncture 2) atTop (𝓝 (realCayley (movingMark (oneNodeScale r)))))
    (hright : Tendsto (fun k ↦ (ds k).puncture 3) atTop (𝓝 (realCayley (movingRight (oneNodeScale u))))) :
    (∀ᶠ k in atTop, (⟨ds k, hds k⟩ : NormalizedDomain 4) ∈ sewingChart.target) ∧
    Tendsto (fun k ↦ sewingChart.symm ⟨ds k, hds k⟩) atTop (𝓝 (parameter r u)) := by
  let d (k : ℕ) : NormalizedDomain 4 := ⟨ds k, hds k⟩
  let L (k : ℕ) := leftQuadrilateral (d k)
  let R (k : ℕ) := reflectQuadrilateral (rightQuadrilateral (d k))
  have hR (k : ℕ) : (R k).val.puncture 2 = conj ((ds k).puncture 3) :=
    reflectQuadrilateral_puncture (rightQuadrilateral (d k)) 2
  have hc := (Complex.conjCLE.continuous.tendsto _).comp hright
  have hright' : Tendsto (fun k ↦ (R k).val.puncture 2) atTop
      (𝓝 (realCayley (movingMark (oneNodeScale u)))) := by
    simpa only [hR, Function.comp_def, Complex.conjCLE_apply, conjugate_realCayley,
      movingRight_eq_neg_movingMark, neg_neg] using hc
  have hs := recoverScale_tendsto_at_mark L r hleft
  have ht := recoverScale_tendsto_at_mark R u hright'
  constructor
  · filter_upwards [hs.eventually (Iio_mem_nhds (oneNodeScale_lt r)),
      ht.eventually (Iio_mem_nhds (oneNodeScale_lt u))] with k hkL hkR
    change L k ∈ oneNodeSewingChart.target ∧ R k ∈ oneNodeSewingChart.target
    exact ⟨mem_chartTarget_of_recoverScale_lt hkL, mem_chartTarget_of_recoverScale_lt hkR⟩
  · change Tendsto (fun k ↦ parameter (recoverParameter (L k)) (recoverParameter (R k)))
      atTop (𝓝 (parameter r u))
    exact continuous_parameter_pair.continuousAt.tendsto.comp
      ((recoverParameter_tendsto_at_scale L r hs).prodMk_nhds (recoverParameter_tendsto_at_scale R u ht))

private theorem chart_inverse_positive_tail (ds : ℕ → Domain 4)
    (hds : ∀ k, ds k ∈ NormalizedDomain 4)
    (ht : ∀ᶠ k in atTop, (⟨ds k, hds k⟩ : NormalizedDomain 4) ∈ sewingChart.target) :
    ∀ᶠ k in atTop, SewingPositive (sewingChart.symm ⟨ds k, hds k⟩) ∧
      parentDomain (sewingChart.symm ⟨ds k, hds k⟩) = ds k := by
  filter_upwards [ht] with k hk
  refine ⟨?_, ?_⟩
  · have hp := sewingChart.map_target hk
    rwa [sewingChart_source] at hp
  · rw [← sewingChart_value, sewingChart.right_inv hk]

/-- A normalized sequence with any conformal-limit witnesses for the actual
three-triangle star is recovered by the same positive chart on a tail.
Both chart coordinates converge to zero. -/
theorem sewingChart_recovers_origin {O : Type} (X Y Z : Fin 3 → O)
    (ds : ℕ → Domain 4) (hds : ∀ k, ds k ∈ NormalizedDomain 4)
    (h : ∃ φ, TreeConformalLimit (parentLabels X Y Z) ds (tree X Y Z) φ) :
    (∀ᶠ k in atTop, SewingPositive (sewingChart.symm ⟨ds k, hds k⟩) ∧
      parentDomain (sewingChart.symm ⟨ds k, hds k⟩) = ds k) ∧
    Tendsto (fun k ↦ sewingChart.symm ⟨ds k, hds k⟩) atTop (𝓝 (parameter 0 0)) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨hleft, hright⟩ := origin_moving_marks X Y Z ds hds φ hφ
  obtain ⟨ht, hlim⟩ := chart_inverse_of_moving_marks ds hds 0 0
    (by simpa [oneNodeScale_zero, movingMark, triangle_puncture_1] using hleft)
    (by simpa [oneNodeScale_zero, movingRight, triangle_puncture_2] using hright)
  exact ⟨chart_inverse_positive_tail ds hds ht, hlim⟩

private def partialRootCluster (sewn : Fin 2) : Fin 5 → Fin 4 :=
  Fin.cases ![0, 1, 2, 3, 3] (fun _ ↦ ![0, 1, 1, 2, 3]) sewn

private theorem partial_clusters_of_components {O : Type} (X Y Z : Fin 3 → O) (sewn : Fin 2) (u : ℝ)
    (ds : ℕ → Domain 4) (φ ψ : ℕ → DiscAutomorphism) (π : Fin 5 → Fin 4) (ρ : Fin 5 → Fin 3)
    (hφ : Floer.V4.ComponentLimit (parentLabels X Y Z) (mergedRootLabels X Y Z sewn)
      ds (changedRootDomain sewn u) φ π)
    (hψ : Floer.V4.ComponentLimit (parentLabels X Y Z) (remainingChildLabels Y Z sewn)
      ds normalizedTriangle ψ ρ)
    (hf : Tendsto (fun k ↦ (φ k).invFun ((ψ k).toFun 0)) atTop
      (𝓝 ((changedRootDomain sewn u).puncture (mergedNodeIndex sewn))))
    (hg : Tendsto (fun k ↦ (ψ k).invFun ((φ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 0))) :
    π = partialRootCluster sewn := by
  obtain ⟨i, j, hi0, hij, hi, hj, _, _⟩ := two_ordered_parent_marks_of_child hψ.1 hψ.2.1
    (fun _ ↦ parent_cluster_of_child_nonoutput hφ hψ hf hg)
  fin_cases sewn
  · change π i = 3 at hi
    obtain ⟨a, ha⟩ := hφ.1 1
    obtain ⟨b, hb⟩ := hφ.1 2
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [hφ.2.1] at ha
      cases ha
    have hab : a < b := parent_index_lt_of_cluster_lt hφ (ha ▸ by decide) (ha ▸ hb ▸ by decide)
    have hbi : b < i := parent_index_lt_of_cluster_lt hφ (hb ▸ by decide) (hb ▸ hi ▸ by decide)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := four_ordered_positive_indices ha0 hab hbi hij
    funext k
    fin_cases k
    · exact hφ.2.1
    · exact ha
    · exact hb
    · exact hi
    · exact hj
  · change π j = 1 at hj
    obtain ⟨a, ha⟩ := hφ.1 2
    obtain ⟨b, hb⟩ := hφ.1 3
    have hja : j < a := parent_index_lt_of_cluster_lt hφ (hj ▸ by decide) (hj ▸ ha ▸ by decide)
    have hab : a < b := parent_index_lt_of_cluster_lt hφ (ha ▸ by decide) (ha ▸ hb ▸ by decide)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := four_ordered_positive_indices hi0 hij hja hab
    funext k
    fin_cases k
    · exact hφ.2.1
    · exact hi
    · exact hj
    · exact ha
    · exact hb

private theorem tree_limit_component {O : Type} {P : Fin 5 → O} {ds : ℕ → Domain 4}
    {T : DomainTree O} {φ : Fin (T.edges + 1) → ℕ → DiscAutomorphism}
    (h : TreeConformalLimit P ds T φ) (v : Fin (T.edges + 1)) {m : ℕ} (hm : T.arity v = m + 1) :
    ∃ π, Floer.V4.ComponentLimit P
      (fun i ↦ T.labels v (Fin.cast (congrArg (· + 1) hm.symm) i)) ds (hm ▸ T.domain v) (φ v) π := by
  obtain ⟨r, s, hr, hs, π, hπ⟩ := h.2.2.1 v
  have hr' : r = 3 := by omega
  have hs' : s = m := by omega
  subst r
  subst s
  exact ⟨π, hπ⟩

private theorem partial_moving_marks {O : Type} {X Y Z : Fin 3 → O}
    (hT : (tree X Y Z).Valid) (ds : ℕ → Domain 4) (hds : ∀ k, ds k ∈ NormalizedDomain 4)
    (sewn : Fin 2) (u : ℝ) (hu : 0 < u) (φ : Fin 2 → ℕ → DiscAutomorphism)
    (h : TreeConformalLimit (parentLabels X Y Z) ds (partialTree hT sewn u) φ) :
    let p := partialParameter sewn u
    Tendsto (fun k ↦ (ds k).puncture 2) atTop (𝓝 (realCayley (movingMark (oneNodeScale (p.1 0))))) ∧
    Tendsto (fun k ↦ (ds k).puncture 3) atTop (𝓝 (realCayley (movingRight (oneNodeScale (p.1 1))))) := by
  let U := partialTree hT sewn u
  let E := changedRootDomain sewn u
  have hA0 : U.arity (0 : Fin 2) = 3 := partialTree_arity_root hT sewn u
  have hA1 : U.arity (1 : Fin 2) = 2 := partialTree_arity_child hT sewn u
  have hD0 : HEq (U.domain (0 : Fin 2)) E := partialTree_root_domain hT sewn u
  have hD1 : HEq (U.domain (1 : Fin 2)) normalizedTriangle := partialTree_child_domain hT sewn u
  let rootDomain : Domain 3 := hA0 ▸ U.domain (0 : Fin 2)
  let childDomain : Domain 2 := hA1 ▸ U.domain (1 : Fin 2)
  have hRDom : rootDomain = E := eq_of_heq ((eqRec_heq hA0 _).trans hD0)
  have hCDom : childDomain = normalizedTriangle := eq_of_heq ((eqRec_heq hA1 _).trans hD1)
  have hRLabel : (fun i : Fin 4 ↦ U.labels (0 : Fin 2) (Fin.cast (congrArg (· + 1) hA0.symm) i)) =
      mergedRootLabels X Y Z sewn := funext (partialTree_root_labels hT sewn u)
  have hCLabel : (fun i : Fin 3 ↦ U.labels (1 : Fin 2) (Fin.cast (congrArg (· + 1) hA1.symm) i)) =
      remainingChildLabels Y Z sewn := funext (partialTree_child_labels hT sewn u)
  obtain ⟨π, hπ⟩ := tree_limit_component h (0 : Fin 2) (m := 2) hA0
  obtain ⟨ρ, hρ⟩ := tree_limit_component h (1 : Fin 2) (m := 1) hA1
  change Floer.V4.ComponentLimit (parentLabels X Y Z)
    (fun i : Fin 4 ↦ U.labels (0 : Fin 2) (Fin.cast (congrArg (· + 1) hA0.symm) i))
    ds rootDomain (φ 0) π at hπ
  change Floer.V4.ComponentLimit (parentLabels X Y Z)
    (fun i : Fin 3 ↦ U.labels (1 : Fin 2) (Fin.cast (congrArg (· + 1) hA1.symm) i))
    ds childDomain (φ 1) ρ at hρ
  rw [hRLabel, hRDom] at hπ
  rw [hCLabel, hCDom] at hρ
  have hpar : U.parent (0 : Fin 1) = (0 : Fin 2) := partialTree_parent hT sewn u
  have hAr : U.arity (U.parent (0 : Fin 1)) = 3 := by rw [hpar]; exact hA0
  have hDr : HEq (U.domain (U.parent (0 : Fin 1))) E := by rw [hpar]; exact hD0
  have hMarkR : (U.domain (U.parent (0 : Fin 1))).puncture (U.slot (0 : Fin 1)).succ =
      E.puncture (mergedNodeIndex sewn) := by
    apply puncture_eq_of_heq_domains hAr hDr
    rw [Fin.val_succ, partialTree_retained_slot hT sewn u]
    fin_cases sewn <;> rfl
  have hMarkC : (U.domain (1 : Fin 2)).puncture 0 = normalizedTriangle.puncture 0 :=
    puncture_eq_of_heq_domains hA1 hD1 rfl
  have he := h.2.2.2 (0 : Fin 1)
  have hf := (he.1 {0} isCompact_singleton
    (singleton_subset_iff.mpr (origin_mem_surface _))).tendsto_at (mem_singleton (0 : ℂ))
  have hg := (he.2 {0} isCompact_singleton
    (singleton_subset_iff.mpr (origin_mem_surface _))).tendsto_at (mem_singleton (0 : ℂ))
  change Tendsto (fun k ↦ (φ (U.parent (0 : Fin 1)) k).invFun ((φ 1 k).toFun 0)) atTop
    (𝓝 ((U.domain (U.parent (0 : Fin 1))).puncture (U.slot (0 : Fin 1)).succ)) at hf
  change Tendsto (fun k ↦ (φ 1 k).invFun ((φ (U.parent (0 : Fin 1)) k).toFun 0)) atTop
    (𝓝 ((U.domain (1 : Fin 2)).puncture 0)) at hg
  rw [hMarkR, hpar] at hf
  rw [hMarkC, hpar] at hg
  have hπ' := partial_clusters_of_components X Y Z sewn u ds (φ 0) (φ 1) π ρ hπ hρ hf hg
  subst π
  have ha (i : Fin 3) : partialRootCluster sewn (parentAnchors i) = anchorIndex i := by
    fin_cases sewn <;> fin_cases i <;> rfl
  have hanchor (i : Fin 3) : E.puncture (partialRootCluster sewn (parentAnchors i)) =
      normalizedTriangle.puncture i := by
    rw [ha]
    exact normalized_anchor_puncture E (changedRootDomain_normalized sewn u) i
  have hl := parent_marks_of_component hds hπ hanchor 2
  have hr := parent_marks_of_component hds hπ hanchor 3
  fin_cases sewn
  · have h2 : (leftMergedDomain u).puncture 2 = realCayley (movingMark (oneNodeScale u)) := by
      change phase ((leftMergedDomain u).angle 2) = _
      rw [leftMergedDomain_movingAngle _ hu, phase_boundaryCayleyAngle]
    have h3 : (leftMergedDomain u).puncture 3 = realCayley (movingRight (oneNodeScale 0)) := by
      rw [oneNodeScale_zero, movingRight, zero_mul, sub_zero, ← triangle_puncture_2]
      exact normalized_anchor_puncture _ (changedRootDomain_normalized 0 u) 2
    change Tendsto _ atTop (𝓝 ((leftMergedDomain u).puncture 2)) at hl
    change Tendsto _ atTop (𝓝 ((leftMergedDomain u).puncture 3)) at hr
    rw [h2] at hl
    rw [h3] at hr
    exact ⟨hl, hr⟩
  · have h1 : (rightMergedDomain u).puncture 1 = realCayley (movingMark (oneNodeScale 0)) := by
      rw [oneNodeScale_zero, movingMark, zero_mul, add_zero, ← triangle_puncture_1]
      exact normalized_anchor_puncture _ (changedRootDomain_normalized 1 u) 1
    have h2 : (rightMergedDomain u).puncture 2 = realCayley (movingRight (oneNodeScale u)) := by
      change phase ((rightMergedDomain u).angle 2) = _
      rw [rightMergedDomain_movingAngle _ hu, phase_boundaryCayleyAngle]
    change Tendsto _ atTop (𝓝 ((rightMergedDomain u).puncture 1)) at hl
    change Tendsto _ atTop (𝓝 ((rightMergedDomain u).puncture 2)) at hr
    rw [h1] at hl
    rw [h2] at hr
    exact ⟨hl, hr⟩

/-- A normalized sequence converging to either actual one-edge contraction
is recovered in the same chart, with the retained edge's coordinate tending
to zero and the sewn edge's coordinate tending to its prescribed value. -/
theorem sewingChart_recovers_partial {O : Type} {X Y Z : Fin 3 → O}
    (hT : (tree X Y Z).Valid) (ds : ℕ → Domain 4) (hds : ∀ k, ds k ∈ NormalizedDomain 4)
    (sewn : Fin 2) (u : ℝ) (hu : 0 < u)
    (h : ∃ φ, TreeConformalLimit (parentLabels X Y Z) ds (partialTree hT sewn u) φ) :
    (∀ᶠ k in atTop, SewingPositive (sewingChart.symm ⟨ds k, hds k⟩) ∧
      parentDomain (sewingChart.symm ⟨ds k, hds k⟩) = ds k) ∧
    Tendsto (fun k ↦ sewingChart.symm ⟨ds k, hds k⟩) atTop (𝓝 (partialParameter sewn u)) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨hl, hr⟩ := partial_moving_marks hT ds hds sewn u hu φ hφ
  obtain ⟨ht, hlim⟩ := chart_inverse_of_moving_marks ds hds
    ((partialParameter sewn u).1 0) ((partialParameter sewn u).1 1) hl hr
  rw [parameter_coordinates] at hlim
  exact ⟨chart_inverse_positive_tail ds hds ht, hlim⟩

/-- On the smooth stratum any rescaling witnesses give the same positive
chart limit as the prescribed actual pentagon representative. -/
theorem sewingChart_recovers_positive {O : Type} (X Y Z : Fin 3 → O)
    (ds : ℕ → Domain 4) (hds : ∀ k, ds k ∈ NormalizedDomain 4)
    {p : SewingParameters 2 0} (hp : SewingPositive p)
    (h : ∃ φ, TreeConformalLimit (parentLabels X Y Z) ds (smoothedTree X Y Z p) φ) :
    (∀ᶠ k in atTop, SewingPositive (sewingChart.symm ⟨ds k, hds k⟩) ∧
      parentDomain (sewingChart.symm ⟨ds k, hds k⟩) = ds k) ∧
    Tendsto (fun k ↦ sewingChart.symm ⟨ds k, hds k⟩) atTop (𝓝 p) := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨π, hπ⟩ := tree_limit_component hφ (0 : Fin 1) (m := 3) rfl
  change Floer.V4.ComponentLimit (parentLabels X Y Z) (parentLabels X Y Z)
    ds (parentDomain p) (φ 0) π at hπ
  have hπ' := componentLimit_same_arity_cluster_eq_id (parentLabels X Y Z) (parentLabels X Y Z)
    ds (parentDomain p) (φ 0) π hπ
  subst π
  have hanchor (i : Fin 3) : (parentDomain p).puncture (id (parentAnchors i)) =
      normalizedTriangle.puncture i := normalized_parent_anchor _ (parentDomain_normalized p) i
  have hl := parent_marks_of_component hds hπ hanchor 2
  have hr := parent_marks_of_component hds hπ hanchor 3
  rw [id, parentDomain_positive hp, pentagon_puncture_2] at hl
  rw [id, parentDomain_positive hp, pentagon_puncture_3] at hr
  obtain ⟨ht, hlim⟩ := chart_inverse_of_moving_marks ds hds (p.1 0) (p.1 1) hl hr
  rw [parameter_coordinates] at hlim
  exact ⟨chart_inverse_positive_tail ds hds ht, hlim⟩

end JainFirst.NativeInterface.V2.TwoEdgeCorner
