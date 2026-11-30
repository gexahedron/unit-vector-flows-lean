module

public import JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.SetTheory.Cardinal.NatCard

public import JainFirst.NativeInterface.V2.ComponentClusterOrder
public import JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.RelativeRescaling
import all JainFirst.Floer.V4.Coherence
import all JainFirst.NativeInterface.V2.TrianglePlumbing
import all JainFirst.NativeInterface.V2.Analysis
import all JainFirst.Floer.Polygon
import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-!
Reverse detection of the first-input node of two normalized triangles.
The comparison automorphisms determine their exceptional point and collapse
value from their inverse and forward values at the center of the disc.
-/

open Complex Filter Function Metric Set TauCeti Topology
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer

set_option backward.isDefEq.respectTransparency false

/-- If the inverse image of the center tends to `1`, convergence of the image of
that center determines the forward limit at every moving point with limit away from `1`. -/
theorem discAutomorphism_tendsto_away_from_one (f : ℕ → DiscAutomorphism) {c₀ : ℂ}
    (aLim : Tendsto (fun k ↦ (f k).invFun 0) atTop (𝓝 1))
    (zeroLim : Tendsto (fun k ↦ (f k).toFun 0) atTop (𝓝 c₀))
    (z : ℕ → ℂ) (hz : ∀ k, z k ∈ closedDisc) {z₀ : ℂ} (hz₀ : z₀ ≠ 1)
    (zLim : Tendsto z atTop (𝓝 z₀)) : Tendsto (fun k ↦ (f k).toFun (z k)) atTop (𝓝 c₀) := by
  choose c a ha hform using fun k ↦ Floer.V4.exists_fractionalLinear (f k)
  have hcenter (k : ℕ) : (f k).invFun 0 = a k := by
    have haC : a k ∈ closedDisc := mem_closedBall_zero_iff.2 (ha k).le
    have hzero : (f k).toFun (a k) = 0 := by
      rw [hform k haC]
      simp [Floer.V4.fractionalLinear]
    have h := (f k).inverse.1 haC
    rwa [hzero] at h
  have haLim : Tendsto a atTop (𝓝 1) := aLim.congr hcenter
  have hconj : Tendsto (fun k ↦ (starRingEnd ℂ) (a k)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.conjCLE.continuous.tendsto (1 : ℂ)).comp haLim
  have hprod : Tendsto (fun k ↦ c k * (-(a k))) atTop (𝓝 c₀) := by
    refine zeroLim.congr fun k ↦ ?_
    rw [hform k (show (0 : ℂ) ∈ closedDisc by simp)]
    simp [Floer.V4.fractionalLinear]
  have hcLim : Tendsto c atTop (𝓝 (-c₀)) := by
    have h := hprod.div haLim.neg (by norm_num : -(1 : ℂ) ≠ 0)
    have hneg : -(1 : ℂ) ≠ 0 := by norm_num
    simp only [div_neg, div_one] at h
    exact h.congr' ((haLim.neg.eventually_ne hneg).mono fun k hk ↦ mul_div_cancel_right₀ _ hk)
  have hden : Tendsto (fun k ↦ 1 - (starRingEnd ℂ) (a k) * z k) atTop (𝓝 (1 - z₀)) := by
    simpa only [one_mul] using tendsto_const_nhds.sub (hconj.mul zLim)
  have hdne : 1 - z₀ ≠ 0 := sub_ne_zero.mpr hz₀.symm
  have hquo := hcLim.mul ((zLim.sub haLim).div hden hdne)
  have hval : (-c₀) * ((z₀ - 1) / (1 - z₀)) = c₀ := by
    field_simp [hdne]
    ring
  rw [hval] at hquo
  exact hquo.congr fun k ↦ (hform k (hz k)).symm

private theorem firstInput_ordered_clusters {O : Type} {X : Fin 4 → O} {Y : Fin 3 → O}
    (ds : ℕ → Domain 3) (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3)
    (hφ : Floer.V4.ComponentLimit X Y ds normalizedTriangle φ π)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hπi : π i = 1) (hπj : π j = 1) : π 1 = 1 ∧ π 2 = 1 ∧ π 3 = 2 := by
  obtain ⟨l, hπl⟩ := hφ.1 2
  have hl : l ≠ 0 := by
    rintro rfl
    rw [hφ.2.1] at hπl
    exact (by decide : (0 : Fin 3) ≠ 2) hπl
  have hlo {v : Fin 4} (hπv : π v = 1) : v < l := by
    by_contra! h
    have hvne : l ≠ v := fun heq ↦ (by decide : (2 : Fin 3) ≠ 1) (hπl.symm.trans (heq ▸ hπv))
    have hlt : l < v := lt_of_le_of_ne h hvne
    have h0l : (0 : Fin 4) < l := Fin.pos_iff_ne_zero.mpr hl
    have h := componentLimit_cluster_cyclic X Y ds normalizedTriangle φ π hφ h0l hlt
      (by rw [hφ.2.1, hπl]; decide) (by rw [hπl, hπv]; decide) (by rw [hφ.2.1, hπv]; decide)
    rw [hφ.2.1, hπl, hπv] at h
    exact (by decide : ¬ (((0 : Fin 3) < 2 ∧ (2 : Fin 3) < 1) ∨
      ((2 : Fin 3) < 1 ∧ (1 : Fin 3) < 0) ∨ ((1 : Fin 3) < 0 ∧ (0 : Fin 3) < 2))) h
  have il := hlo hπi
  have jl := hlo hπj
  have hi' : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
  have hj' : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
  have hij' : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
  have hl3 : l = 3 := by
    apply Fin.ext
    change l.val = 3
    simp only [Fin.lt_def] at il jl
    omega
  have h12 : (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) := by
    have hc : (i.val = 1 ∧ j.val = 2) ∨ (i.val = 2 ∧ j.val = 1) := by
      rw [hl3] at il jl
      change i.val < 3 at il
      change j.val < 3 at jl
      omega
    rcases hc with h | h
    · exact Or.inl ⟨Fin.ext h.1, Fin.ext h.2⟩
    · exact Or.inr ⟨Fin.ext h.1, Fin.ext h.2⟩
  rcases h12 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hπi, hπj, hl3 ▸ hπl⟩
  · exact ⟨hπj, hπi, hl3 ▸ hπl⟩

private theorem triangle_output : normalizedTriangle.puncture 0 = 1 := by
  change Complex.exp ((0 : ℂ) * I) = 1
  simp

/-- The root has exactly the prescribed repeated cluster when the relative
component maps collapse to the first root input and the child output. -/
theorem oneNode_firstInput_rootClusters {O : Type} {X : Fin 4 → O} {Y Z : Fin 3 → O}
    (ds : ℕ → Domain 3) (φ ψ : ℕ → DiscAutomorphism) (π ρ : Fin 4 → Fin 3)
    (hφ : Floer.V4.ComponentLimit X Y ds normalizedTriangle φ π)
    (hψ : Floer.V4.ComponentLimit X Z ds normalizedTriangle ψ ρ)
    (hf : Tendsto (fun k ↦ (φ k).invFun ((ψ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 1)))
    (hg : Tendsto (fun k ↦ (ψ k).invFun ((φ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 0))) :
    π 1 = 1 ∧ π 2 = 1 ∧ π 3 = 2 := by
  let f (k : ℕ) : DiscAutomorphism := (ψ k).trans (φ k).symm
  have hf' : Tendsto (fun k ↦ (f k).toFun 0) atTop (𝓝 (normalizedTriangle.puncture 1)) := hf
  have hg' : Tendsto (fun k ↦ (f k).invFun 0) atTop (𝓝 (1 : ℂ)) := by
    change Tendsto (fun k ↦ (ψ k).invFun ((φ k).toFun 0)) atTop (𝓝 (1 : ℂ))
    simpa only [triangle_output] using hg
  have hp_inj := Floer.V4.polygonDomain_puncture_injective normalizedTriangle
  have hcluster {i : Fin 4} (hi : ρ i ≠ 0) : π i = 1 := by
    let z (k : ℕ) := (ψ k).invFun ((ds k).puncture i)
    have hmark (k : ℕ) : (ds k).puncture i ∈ closedDisc :=
      sphere_subset_closedBall ((ds k).puncture_mem_discBoundary i)
    have hz (k : ℕ) : z k ∈ closedDisc := (ψ k).mapsTo_closed_inv (hmark k)
    have hzlim : Tendsto z atTop (𝓝 (normalizedTriangle.puncture (ρ i))) := hψ.2.2.1 i
    have hneq : normalizedTriangle.puncture (ρ i) ≠ 1 := by
      rw [← triangle_output]
      exact hp_inj.ne hi
    have h := discAutomorphism_tendsto_away_from_one f hg' hf' z hz hneq hzlim
    have ht : Tendsto (fun k ↦ (φ k).invFun ((ds k).puncture i)) atTop (𝓝 (normalizedTriangle.puncture 1)) := by
      refine h.congr fun k ↦ ?_
      change (φ k).invFun ((ψ k).toFun ((ψ k).invFun ((ds k).puncture i))) = _
      rw [(ψ k).inverse.2 (hmark k)]
    exact hp_inj (tendsto_nhds_unique (hφ.2.2.1 i) ht)
  obtain ⟨i, hi⟩ := hψ.1 1
  obtain ⟨j, hj⟩ := hψ.1 2
  have hi0 : i ≠ 0 := fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hψ.2.1.symm.trans (h ▸ hi))
  have hj0 : j ≠ 0 := fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hψ.2.1.symm.trans (h ▸ hj))
  have hij : i ≠ j := fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (hi.symm.trans (h ▸ hj))
  exact firstInput_ordered_clusters ds φ π hφ hi0 hj0 hij (hcluster (hi ▸ by decide)) (hcluster (hj ▸ by decide))

private def anchorIndex : Fin 3 → Fin 4 := ![0, 1, 3]

private theorem normalized_anchor_puncture (d : Domain 3) (hd : d ∈ NormalizedDomain 3) (i : Fin 3) :
    d.puncture (anchorIndex i) = normalizedTriangle.puncture i := by
  have h : d.angle (anchorIndex i) = normalizedTriangle.angle i := by
    fin_cases i
    · exact hd.1
    · exact hd.2.2 1 rfl
    · exact hd.2.1
  unfold PolygonDomain.puncture
  rw [h]

/-- For a normalized quadrilateral sequence converging to the first-input node,
the moving parent puncture itself tends to the first fixed input. -/
theorem oneNode_firstInput_movingPuncture {O : Type} {X : Fin 4 → O} {Y Z : Fin 3 → O}
    (ds : ℕ → Domain 3) (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (φ ψ : ℕ → DiscAutomorphism) (π ρ : Fin 4 → Fin 3)
    (hφ : Floer.V4.ComponentLimit X Y ds normalizedTriangle φ π)
    (hψ : Floer.V4.ComponentLimit X Z ds normalizedTriangle ψ ρ)
    (hf : Tendsto (fun k ↦ (φ k).invFun ((ψ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 1)))
    (hg : Tendsto (fun k ↦ (ψ k).invFun ((φ k).toFun 0)) atTop (𝓝 (normalizedTriangle.puncture 0))) :
    Tendsto (fun k ↦ (ds k).puncture 2) atTop (𝓝 (normalizedTriangle.puncture 1)) := by
  obtain ⟨hπ1, hπ2, hπ3⟩ := oneNode_firstInput_rootClusters ds φ ψ π ρ hφ hψ hf hg
  let x (k : ℕ) (i : Fin 3) := (φ k).invFun (normalizedTriangle.puncture i)
  let y (_ : ℕ) (i : Fin 3) := normalizedTriangle.puncture i
  have hx (i : Fin 3) : Tendsto (fun k ↦ x k i) atTop (𝓝 (normalizedTriangle.puncture i)) := by
    have hix : π (anchorIndex i) = i := by
      fin_cases i
      · exact hφ.2.1
      · exact hπ1
      · exact hπ3
    have H := hφ.2.2.1 (anchorIndex i)
    simp only [hix, normalized_anchor_puncture _ (hds _), x] at H ⊢
    exact H
  have hp (i : Fin 3) : normalizedTriangle.puncture i ∈ closedDisc :=
    sphere_subset_closedBall (normalizedTriangle.puncture_mem_discBoundary i)
  have hxc (k : ℕ) (i : Fin 3) : x k i ∈ closedDisc := (φ k).mapsTo_closed_inv (hp i)
  have hxy (k : ℕ) (i : Fin 3) : (φ k).toFun (x k i) = y k i := (φ k).inverse.2 (hp i)
  choose c a ha hform using fun k ↦ Floer.V4.exists_fractionalLinear (φ k)
  have hP := Floer.V4.tendsto_fractionalLinear_coefficients φ x y normalizedTriangle.puncture
    (Floer.V4.polygonDomain_puncture_injective normalizedTriangle) hx (fun _ ↦ tendsto_const_nhds)
    hxc hxy c a ha hform
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [Function.comp_def] using
      (continuous_fst.tendsto ((1 : ℂ), (0 : ℂ))).comp hP
  have ha : Tendsto a atTop (𝓝 0) := by
    simpa only [Function.comp_def] using
      (continuous_snd.tendsto ((1 : ℂ), (0 : ℂ))).comp hP
  have haStar : Tendsto (fun k ↦ (starRingEnd ℂ) (a k)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.conjCLE.continuous.tendsto (0 : ℂ)).comp ha
  let z (k : ℕ) := (φ k).invFun ((ds k).puncture 2)
  have hz : Tendsto z atTop (𝓝 (normalizedTriangle.puncture 1)) := by
    simpa only [z, hπ2] using hφ.2.2.1 2
  have hden : Tendsto (fun k ↦ 1 - (starRingEnd ℂ) (a k) * z k) atTop (𝓝 1) := by
    simpa only [zero_mul, sub_zero] using tendsto_const_nhds.sub (haStar.mul hz)
  have h := hc.mul ((hz.sub ha).div hden one_ne_zero)
  simp only [sub_zero, div_one, one_mul] at h
  refine h.congr fun k ↦ ?_
  have hmk : (ds k).puncture 2 ∈ closedDisc := sphere_subset_closedBall ((ds k).puncture_mem_discBoundary 2)
  exact (hform k ((φ k).mapsTo_closed_inv hmk)).symm.trans ((φ k).inverse.2 hmk)

private theorem origin_mem_normalizedTriangle : (0 : ℂ) ∈ normalizedTriangle.surface := by
  refine ⟨by simp, ?_⟩
  rintro ⟨i, hi⟩
  have hn := mem_sphere_zero_iff_norm.1 (normalizedTriangle.puncture_mem_discBoundary i)
  rw [hi, norm_zero] at hn
  norm_num at hn

private theorem recovery_movingPuncture {O : Type} (X Y : Fin 3 → O) (ds : ℕ → Domain 3)
    (hds : ∀ k, ds k ∈ NormalizedDomain 3) (r : Fin 2 → ℕ → DiscAutomorphism)
    (h : TreeConformalLimit (oneNodeParentLabels X Y) ds (oneNodeTree X Y) r) :
    Tendsto (fun k ↦ (ds k).puncture 2) atTop (𝓝 (normalizedTriangle.puncture 1)) := by
  obtain ⟨n₁, m₁, hn₁, hm₁, π, hπ⟩ := h.2.2.1 0
  obtain ⟨n₂, m₂, hn₂, hm₂, ρ, hρ⟩ := h.2.2.1 1
  change 2 = m₁ + 1 at hm₁
  change 2 = m₂ + 1 at hm₂
  have hn₁' : n₁ = 2 := by omega
  have hn₂' : n₂ = 2 := by omega
  have hm₁' : m₁ = 1 := by omega
  have hm₂' : m₂ = 1 := by omega
  subst n₁
  subst n₂
  subst m₁
  subst m₂
  have he := h.2.2.2 (0 : Fin 1)
  have hsing : ({0} : Set ℂ) ⊆ normalizedTriangle.surface := singleton_subset_iff.mpr origin_mem_normalizedTriangle
  have hf := (he.1 {0} isCompact_singleton hsing).tendsto_at (mem_singleton (0 : ℂ))
  have hg := (he.2 {0} isCompact_singleton hsing).tendsto_at (mem_singleton (0 : ℂ))
  exact oneNode_firstInput_movingPuncture ds hds (r 0) (r 1) π ρ hπ hρ hf hg

private theorem recoverScale_tendsto_zero (ds : ℕ → NormalizedDomain 3)
    (hmove : Tendsto (fun k ↦ (ds k).val.puncture 2) atTop (𝓝 (normalizedTriangle.puncture 1))) :
    Tendsto (fun k ↦ recoverScale (ds k)) atTop (𝓝 0) := by
  have hne : normalizedTriangle.puncture 1 ≠ 1 := by
    rw [← triangle_puncture_0]
    exact (Floer.V4.polygonDomain_puncture_injective normalizedTriangle).ne (by decide)
  have ha : inverseCayley (normalizedTriangle.puncture 1) = (a : ℂ) := by
    rw [triangle_puncture_1, realCayley, inverseCayley_cayley (show 0 ≤ ((a : ℝ) : ℂ).im by simp)]
  have hcoord (k : ℕ) : inverseCayley ((ds k).val.puncture 2) =
      (boundaryCayleyCoordinate ((ds k).val.angle 2) : ℂ) := by
    change inverseCayley (phase ((ds k).val.angle 2)) = _
    rw [phase_eq_cayley (normalized_angle_two_mem (ds k)), inverseCayley_cayley (by simp)]
  have h := (inverseCayley_continuousAt hne).tendsto.comp hmove
  simp only [Function.comp_def, ha, hcoord] at h
  have hR : Tendsto (fun k ↦ boundaryCayleyCoordinate ((ds k).val.angle 2)) atTop (𝓝 a) := by
    simpa only [Function.comp_def, ofReal_re] using (Complex.continuous_re.tendsto (a : ℂ)).comp h
  simpa only [recoverScale, sub_self, zero_div] using (hR.sub (tendsto_const_nhds (x := a))).div_const separation

private theorem mem_chartTarget_of_recoverScale_lt {d : NormalizedDomain 3} (hd : recoverScale d < 1 / 4) :
    d ∈ chartTarget := by
  have hd' := (div_lt_iff₀ separation_pos).mp hd
  have hcoord : boundaryCayleyCoordinate (d.val.angle 2) < movingMark (1 / 4) := by
    unfold movingMark
    linarith
  change d.val.angle 2 < boundaryCayleyAngle (movingMark (1 / 4))
  simpa only [boundaryCayleyAngle_coordinate (normalized_angle_two_mem d)] using
    strictMono_boundaryCayleyAngle hcoord

private theorem recoverParameter_tendsto_zero (ds : ℕ → NormalizedDomain 3)
    (hs : Tendsto (fun k ↦ recoverScale (ds k)) atTop (𝓝 0)) :
    Tendsto (fun k ↦ recoverParameter (ds k)) atTop (𝓝 0) := by
  have h : Tendsto (fun k ↦ 1 - 4 * recoverScale (ds k)) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hs.const_mul 4)
  have hlog := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp h
  simpa only [recoverParameter, Function.comp_def, Real.log_one, neg_zero] using hlog.neg

/-- Every normalized parent sequence with the prescribed actual tree limit is
recovered by the same one-node coordinates on a tail. No restriction is made
on the supplied rescaling automorphisms. -/
theorem oneNodeSewing_recoversTree {O : Type} (X Y : Fin 3 → O) (ds : ℕ → Domain 3)
    (hds : ∀ k, ds k ∈ NormalizedDomain 3)
    (h : ∃ r, TreeConformalLimit (oneNodeParentLabels X Y) ds (oneNodeTree X Y) r) :
    ∃ seq : ℕ → SewingParameters 1 0,
      (∀ᶠ k in atTop, SewingPositive (seq k) ∧ oneNodeParentDomain (seq k) = ds k) ∧
      Tendsto seq atTop (𝓝 (oneNodeParameter 0)) := by
  obtain ⟨r, hr⟩ := h
  let d (k : ℕ) : NormalizedDomain 3 := ⟨ds k, hds k⟩
  have hmove := recovery_movingPuncture X Y ds hds r hr
  have hs := recoverScale_tendsto_zero d hmove
  refine ⟨fun k ↦ oneNodeParameter (recoverParameter (d k)), ?_, ?_⟩
  · filter_upwards [hs.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with k hk
    have hT := mem_chartTarget_of_recoverScale_lt hk
    refine ⟨(sewingPositive_iff_parameter _).mpr (recoverParameter_pos hT), ?_⟩
    exact congrArg Subtype.val (recoverParameter_right_inv hT)
  · exact continuous_oneNodeParameter.continuousAt.tendsto.comp (recoverParameter_tendsto_zero d hs)

private theorem componentLimit_of_tendsto_domain {O : Type} {n : ℕ} (X : Fin (n + 2) → O)
    (ds : ℕ → Domain (n + 1)) (d : Domain (n + 1)) (hd : Tendsto ds atTop (𝓝 d)) :
    Floer.V4.ComponentLimit X X ds d (fun _ ↦ DiscAutomorphism.refl) id := by
  have hangle (i : Fin (n + 2)) : Tendsto (fun k ↦ (ds k).angle i) atTop (𝓝 (d.angle i)) := by
    have h : Continuous (fun q : Domain (n + 1) ↦ q.angle i) :=
      (continuous_apply i).comp (show Continuous (fun q : Domain (n + 1) ↦ q.angle) from continuous_induced_dom)
    exact h.continuousAt.tendsto.comp hd
  refine ⟨surjective_id, rfl, ?_, ?_⟩
  · intro i
    unfold PolygonDomain.puncture
    have hϕ : Continuous (fun x : ℝ ↦ Complex.exp ((x : ℂ) * I)) := by fun_prop
    exact hϕ.continuousAt.tendsto.comp (hangle i)
  · intro i z hz
    rcases hz with ⟨θ, hθ, rfl⟩
    let lower (q : Domain (n + 1)) : ℝ :=
      if i.val = 0 then q.angle (Fin.last (n + 1)) - 2 * Real.pi
      else q.angle ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩
    have hlo : Tendsto (fun k ↦ lower (ds k)) atTop (𝓝 (lower d)) := by
      by_cases hi : i.val = 0 <;> simp only [lower, hi, ↓reduceIte]
      · exact (hangle _).sub_const _
      · exact hangle _
    have hlo' : lower d < θ := hθ.1
    have hhi' : θ < d.angle i := hθ.2
    filter_upwards [hlo.eventually_lt_const hlo', (hangle i).eventually_const_lt hhi'] with k hklo hkhi
    exact ⟨i, ⟨θ, ⟨hklo, hkhi⟩, rfl⟩, rfl⟩

/-- Contracting the single sewn edge leaves the smoothed quadrilateral as the
only vertex. Its labels are the actual inherited parent labels. -/
@[expose] def oneNodeSmoothedTree {O : Type} (X Y : Fin 3 → O) (p : SewingParameters 1 0) : DomainTree O where
  edges := 0
  arity := fun _ ↦ 3
  domain := fun _ ↦ oneNodeParentDomain p
  labels := fun _ ↦ oneNodeParentLabels X Y
  parent := Fin.elim0
  slot := Fin.elim0

private theorem oneNodeSmoothedTree_valid {O : Type} (X Y : Fin 3 → O) (p : SewingParameters 1 0) :
    (oneNodeSmoothedTree X Y p).Valid := by
  exact ⟨fun _ ↦ (by decide : 2 ≤ (3 : ℕ)), fun e ↦ Fin.elim0 e,
    fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e⟩

private theorem oneNodeParentDomain_tendsto (seq : ℕ → SewingParameters 1 0)
    (hseq : ∀ k, SewingPositive (seq k)) {p : SewingParameters 1 0} (hp : SewingPositive p)
    (hconv : Tendsto seq atTop (𝓝 p)) : Tendsto (fun k ↦ oneNodeParentDomain (seq k)) atTop
      (𝓝 (oneNodeParentDomain p)) := by
  have hwithin : Tendsto seq atTop (𝓝[oneNodeSewingChart.source] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hconv, Eventually.of_forall hseq⟩
  have hcharts := (oneNodeSewingChart.continuousOn p hp).tendsto.comp hwithin
  exact (continuous_subtype_val.tendsto (oneNodeSewingChart p)).comp hcharts

/-- At a positive parameter all glued flags have contracted, and the actual
smooth limit is the quadrilateral constituting the sole remaining vertex. -/
theorem oneNodeSewing_positiveLimit {O : Type} (X Y : Fin 3 → O)
    (seq : ℕ → SewingParameters 1 0) (hseq : ∀ k, SewingPositive (seq k))
    {p : SewingParameters 1 0} (hp : SewingPositive p) (hconv : Tendsto seq atTop (𝓝 p)) :
    TreeConformalLimit (oneNodeParentLabels X Y) (fun k ↦ oneNodeParentDomain (seq k))
      (oneNodeSmoothedTree X Y p) (fun _ _ ↦ DiscAutomorphism.refl) := by
  refine ⟨oneNodeSmoothedTree_valid X Y p, by simp [oneNodeSmoothedTree], ?_, fun e ↦ Fin.elim0 e⟩
  intro v
  exact ⟨2, 2, rfl, rfl, id, componentLimit_of_tendsto_domain (oneNodeParentLabels X Y)
    (fun k ↦ oneNodeParentDomain (seq k)) (oneNodeParentDomain p)
    (oneNodeParentDomain_tendsto seq hseq hp hconv)⟩

/-- This one-edge family identifies its two possible corner trees explicitly.
The positive corner contracts the edge and the zero corner retains it. -/
theorem oneNodeSewing_corner {O : Type} (X Y : Fin 3 → O) (hleft : X 0 = Y 0) (hright : X 1 = Y 2)
    (p : SewingParameters 1 0) (hnonneg : ∀ e, 0 ≤ p.1 e) :
    ∃ T' : DomainTree O, T'.Valid ∧ T'.edges = Nat.card {e : Fin 1 | p.1 e = 0} ∧
      ∀ seq, (∀ k, SewingPositive (seq k)) → Tendsto seq atTop (𝓝 p) →
        ∃ r, TreeConformalLimit (oneNodeParentLabels X Y) (fun k ↦ oneNodeParentDomain (seq k)) T' r := by
  by_cases hp : SewingPositive p
  · have he : IsEmpty {e : Fin 1 | p.1 e = 0} := ⟨fun e ↦ (hp e.val).ne' e.property⟩
    refine ⟨oneNodeSmoothedTree X Y p, oneNodeSmoothedTree_valid X Y p, (Finite.card_eq_zero_iff.mpr he).symm, ?_⟩
    exact fun seq hseq hconv ↦ ⟨_, oneNodeSewing_positiveLimit X Y seq hseq hp hconv⟩
  · have hp0 : parameter p = 0 := le_antisymm (le_of_not_gt (fun h ↦ hp ((sewingPositive_iff_parameter p).mpr h)))
      (hnonneg 0)
    have heq : p = oneNodeParameter 0 := (oneNodeParameter_parameter p).symm.trans (congrArg oneNodeParameter hp0)
    have he : Nat.card {e : Fin 1 | p.1 e = 0} = 1 := Nat.card_eq_one_iff_unique.mpr
      ⟨inferInstance, ⟨⟨0, hp0⟩⟩⟩
    refine ⟨oneNodeTree X Y, oneNodeTree_valid X Y hleft hright, he.symm, ?_⟩
    intro seq hseq hconv
    rw [heq] at hconv
    exact ⟨_, oneNodeSewing_treeConformalLimit X Y hleft hright seq hseq hconv⟩

/-- Every point in the common positive chart image belongs to the declared thin
collar in both component coordinates. -/
theorem oneNodeSewingPatch_overlap_thin {O : Type} (X Y : Fin 3 → O)
    {p : SewingParameters 1 0} (hp : SewingPositive p) :
    oneNodeNeckOverlap p ⊆
      (oneNodeSewingPatch X Y 0).embed p '' {z | (p, z) ∈ (oneNodeSewingPatch X Y 0).thin} ∩
      (oneNodeSewingPatch X Y 1).embed p '' {z | (p, z) ∈ (oneNodeSewingPatch X Y 1).thin} := by
  intro z hz
  have hzR := (rootImage_iff X Y hp).mpr ⟨hz.1, hz.2.1⟩
  have hzC := (childImage_iff X Y hp).mpr ⟨hz.1, hz.2.2⟩
  constructor
  · obtain ⟨w, hw, hEq⟩ := hzR
    have hwz : w = z := hEq
    have hThin : ‖realOffset w‖ ≤ separation / 2 := hwz.symm ▸ hz.2.2.le
    exact ⟨w, ⟨hw, Or.inl hThin⟩, hEq⟩
  · obtain ⟨w, hw, hEq⟩ := hzC
    have hregion : (p, w) ∈ childRegion := hw
    have hemb := oneNodeSewingPatch_eq_gauge X Y 1 hp hw
    rw [oneNodeSewingGauge, dite_eq_left hp] at hemb
    have hwz : (oneNodeChildGauge (scaleAt p) (scaleAt_pos hp)).toFun w = z := hemb.symm.trans hEq
    have hnorm := congrArg norm (childGauge_realOffset (scaleAt p) (scaleAt_pos hp)
      hregion.1.1 (contour_ne_one hregion.1))
    rw [hwz, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (scaleAt_pos hp)] at hnorm
    have hRad : 2 * separation ≤ ‖realOffset w‖ := by
      apply le_of_lt ((mul_lt_mul_iff_right₀ (scaleAt_pos hp)).mp ?_)
      nlinarith [hz.2.1]
    exact ⟨w, ⟨hw, Or.inl hRad⟩, hEq⟩

end JainFirst.NativeInterface.V2
