module

public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonEndFrameModel
public import JainFirst.NativeInterface.V2.HarmonicEndFeatureDerivative
public import JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonEndFrameModel
import all JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeUniform
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.Cards.ClassInvariantEnds
import all JainFirst.Native.StripAnalysis.GeometricHalfStripTailModel
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-! The model frame and its inverse have bounded first jets on the same
deep harmonic end. Compactness is used only in finite feature and local
chart variables, with the genuine bounded polygon feature jet. -/

public noncomputable section

open Filter Function Manifold Matrix Metric Set TauCeti WithLp
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis JainFirst.NativeInterface JainFirst.NativeInterface.V2
open JainFirst.NativeInterface.V2.MarkedAffineSplice
open JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 100000

variable {V E : Type} [Fintype E] {n : ℕ}
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (labels : Fin (n+1) → Option V2.Label)
  (hn : 2 ≤ n) (d₀ : NormalizedDomain n) (δ : ℝ)
  {u : ℂ → Dart E → UnitSphere} (F : GraphPolygonReferenceField d₀.val u)
  (P : StripData (I := sphereProductModel (Dart E)) (sphereProductForm (Dart E)))
  (i : Fin (n+1))
  (ψ : PartialDiffeomorph (sphereProductModel (Dart E))
    𝓘(ℝ, Dart E → EuclideanSpace ℝ (Fin 2)) (Dart E → UnitSphere)
    (Dart E → EuclideanSpace ℝ (Fin 2)) ∞)

local notation "D" => Dart E
local notation "Mₛ" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Z" => ((Fin (n+1) → ℝ) × (D → Matrix (Fin 3) (Fin 3) ℝ))
local notation "Q" => ((Fin (n+1) → Icc (0 : ℝ) 1) ×
  (D → Matrix.specialOrthogonalGroup (Fin 3) ℝ))
local notation "Data" => (ℝ × Z)
local notation "Point" => (ℝ × ℝ)
local notation "T" => Icc (0 : ℝ) 1
local notation "S" => Floer.closedStrip
local notation "R" => harmonicAffineEndRadii d₀.val hn
local notation "Sₐ" => harmonicPolygonSobolevData d₀.val hn δ
local notation "e" => StripLikeEnd.toFun (AffineEndRadii.chart (R) i)
local notation "out" => decide (i=0)
local notation "H" => endHalfStrip out
local notation "depth" => signedStripTailLength out
local notation "ϕ" => polygonEndChartTube P ψ (e) (F.tube G φ labels)

/-- The actual chart differential and its operator inverse are uniformly
bounded together with their Cartesian first derivatives on the deep end,
on the same weighted trace completion. -/
theorem exists_bounded_graphPolygonEndChartFrame
    (bg : d₀.val.surface →ᵇ (Z × (Z × Z)))
    (hbg : ∀ w : d₀.val.surface, bg w = polygonFeatureFirstJet d₀.val (Sₐ) F.features w.val)
    {a : Mₛ} (ha : a ∈ ψ.source) (hzero : ψ a = 0)
    (hLim : Tendsto (chordFlowRawEnd P (u ∘ (e))) (endFilter out ×ˢ 𝓟 (T)) (𝓝 a)) :
    ∃ start ≥ (1 : ℝ), ∃ B > 0,
      let Deep : Set Point := {q | start < (depth) q} ∩ S
      let C := fun q : Point ↦ chartFibreFDeriv (ϕ) q 0
      let Cinv := fun q : Point ↦ (C q).inverse
      ContDiffOn ℝ ∞ C Deep ∧ ContDiffOn ℝ ∞ Cinv Deep ∧
      (∀ q ∈ Deep, (C q).IsInvertible) ∧
      (∀ q ∈ Deep, chordFlowRawEnd P (u ∘ (e)) q ∈ ψ.source) ∧
      ∀ q ∈ openStrip, start < (depth) q →
        ‖C q‖ + ‖fderiv ℝ C q‖ + ‖Cinv q‖ + ‖fderiv ℝ Cinv q‖ ≤ B := by
  have h₀ : (0 : Fibre) ∈ ψ.target := hzero ▸ ψ.map_source ha
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.1 ψ.open_target 0 h₀
  let ρ := ε/2
  have hρ : 0 < ρ := half_pos hε
  have hClosed : closedBall (0 : Fibre) ρ ⊆ ψ.target :=
    (closedBall_subset_ball (half_lt_self hε)).trans hball
  let Kc := ψ.symm '' closedBall (0 : Fibre) ρ
  have hKc : IsCompact Kc := (isCompact_closedBall _ _).image_of_continuousOn
    (ψ.symm.contMDiffOn.continuousOn.mono hClosed)
  have hKcS : Kc ⊆ ψ.source := by
    rintro _ ⟨z,hz,rfl⟩
    exact ψ.map_target (hClosed hz)
  have hNear : Kc ∈ 𝓝 a := by
    have hψ := (ψ.contMDiffOn.contMDiffAt (ψ.open_source.mem_nhds ha)).continuousAt
    have hBall' : closedBall (ψ a) ρ ∈ 𝓝 (ψ a) := closedBall_mem_nhds _ hρ
    refine mem_of_superset
      (inter_mem (ψ.open_source.mem_nhds ha) (hψ.preimage_mem_nhds hBall')) ?_
    intro x hx
    refine ⟨ψ x, ?_, ψ.left_inv hx.1⟩
    have hmem := hx.2
    change ψ x ∈ closedBall (ψ a) ρ at hmem
    rwa [hzero] at hmem
  have hTail := eventually_prod_principal_iff.mp (hLim.eventually hNear)
  obtain ⟨s₀,_,hcut⟩ := signedTailThreshold out hTail
  let start := max 1 s₀
  have hStart : 1 ≤ start := le_max_left _ _
  let Deep : Set Point := {q | start < (depth) q} ∩ S
  have hDeepH : Deep ⊆ H := by
    intro q hq
    have hPositive : 0 < (depth) q := zero_lt_one.trans (hStart.trans_lt hq.1)
    by_cases hi : i = 0
    · have hp : 0 < -q.1 := by simpa [signedStripTailLength,hi] using hPositive
      exact ⟨by simpa [hi] using (neg_nonneg.mp hp.le),hq.2⟩
    · have hp : 0 < q.1 := by simpa [signedStripTailLength,hi] using hPositive
      exact ⟨by simpa [hi] using hp.le,hq.2⟩
  have hActual (q : Point) (hq : q ∈ Deep) : chordFlowRawEnd P (u ∘ (e)) q ∈ Kc :=
    hcut q ((le_max_right 1 s₀).trans_lt hq.1) q.2 hq.2
  let Kf : Set Z := range (graphPolygonRotationParameters : C(Q,Z))
  let B₀ : Set Data := T ×ˢ Kf
  let : CompactSpace (Matrix.specialOrthogonalGroup (Fin 3) ℝ) := compactSpace_roundRotations
  have hB₀ : IsCompact B₀ := isCompact_Icc.prod (isCompact_range
    (graphPolygonRotationParameters : C(Q,Z)).continuous)
  let M (t : Data) := graphPolygonEndModelPoint G φ labels (u 0) P (t,0)
  have hRaw (t : Data) (ht : t ∈ B₀) : (t,(0 : Fibre)) ∈ graphPolygonEndModelRawGuard G φ labels (u 0) := by
    rcases t with ⟨s,z⟩
    obtain ⟨p,rfl⟩ := ht.2
    exact graphPolygonEndModel_mem_rawGuard G φ labels (u 0) s p 0
  have hBM : ContinuousOn M B₀ :=
    (contMDiffOn_graphPolygonEndModelPoint G φ labels (u 0) P).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hRaw
  let K := B₀ ∩ M ⁻¹' Kc
  have hK : IsCompact K :=
    hB₀.of_isClosed_subset (hBM.preimage_isClosed_of_isClosed hB₀.isClosed hKc.isClosed) inter_subset_left
  let β := graphPolygonEndModelFrame G φ labels (u 0) P ψ
  let βi : Data → Fibre →L[ℝ] Fibre := fun t ↦ (β t).inverse
  have hGuard (t : Data) (ht : t ∈ K) : t ∈ graphPolygonEndModelGuard G φ labels (u 0) P ψ :=
    ⟨hRaw t ht.1,hKcS ht.2⟩
  have hβ (t : Data) (ht : t ∈ K) : ContDiffAt ℝ ∞ β t :=
    (contDiffOn_graphPolygonEndModelFrame G φ labels (u 0) P ψ).contDiffAt
      ((isOpen_graphPolygonEndModelGuard G φ labels (u 0) P ψ).mem_nhds (hGuard t ht))
  have hInv (t : Data) (ht : t ∈ K) : (β t).IsInvertible := by
    rcases t with ⟨s,z⟩
    obtain ⟨p,rfl⟩ := ht.1.2
    exact graphPolygonEndModelFrame_isInvertible G φ labels (u 0) P ψ s p (hKcS ht.2)
  have hβi (t : Data) (ht : t ∈ K) : ContDiffAt ℝ ∞ βi t := (hβ t ht).clm_inverse (hInv t ht)
  have hβD : ContDiffOn ℝ ∞ β K := fun t ht ↦ (hβ t ht).contDiffWithinAt
  have hβiD : ContDiffOn ℝ ∞ βi K := fun t ht ↦ (hβi t ht).contDiffWithinAt
  let cd := fun t : Data ↦ ‖β t‖ + ‖fderiv ℝ β t‖ + ‖βi t‖ + ‖fderiv ℝ βi t‖
  have hcd : ContinuousOn cd K := by
    intro t ht
    have h₁ := (hβ t ht).continuousAt
    have h₂ := ((hβ t ht).fderiv_right (m := ∞) (by simp)).continuousAt
    have h₃ := (hβi t ht).continuousAt
    have h₄ := ((hβi t ht).fderiv_right (m := ∞) (by simp)).continuousAt
    exact (((h₁.norm.add h₂.norm).add h₃.norm).add h₄.norm).continuousWithinAt
  obtain ⟨c,hc⟩ := hK.exists_bound_of_continuousOn hcd
  let C₁ := max 1 c
  have hC₁ : 0 < C₁ := zero_lt_one.trans_le (le_max_left _ _)
  let z (q : Point) : Data := (q.2,F.features ((e) q))
  have hZ (q : Point) (hq : q ∈ Deep) : z q ∈ K := by
    have hqH := hDeepH hq
    refine ⟨⟨hq.2,F.features_range_subset (mem_range_self _)⟩,?_⟩
    change M (z q) ∈ Kc
    have hMap : sphereProductNormalize D
        (graphPolygonTransportAmbient G φ labels (u 0) (F.features ((e) q),0)) = u ((e) q) := by
      rw [congrFun (F.transportAmbient_eq_tube G φ labels ((e) q)) 0,
        Function.comp_apply,sphereProductNormalize_inclusion,
        F.tube_zero G φ labels (((R).chart i).mapsTo_surface hqH)]
    have hEq : M (z q) = chordFlowRawEnd P (u ∘ (e)) q := by
      unfold M graphPolygonEndModelPoint
      dsimp only [z]
      rw [hMap]
      rfl
    rw [hEq]
    exact hActual q hq
  have hz : ContDiffOn ℝ ∞ z H :=
    contDiffOn_snd.prodMk (F.contDiffOn_features.comp ((R).chart i).smooth ((R).chart i).mapsTo_surface)
  let C := fun q : Point ↦ chartFibreFDeriv (ϕ) q 0
  let Ci := fun q : Point ↦ (C q).inverse
  have hC : β ∘ z = C := funext (graphPolygonEndModelFrame_eq_chartFibre G φ labels P ψ F (e))
  have hCi : βi ∘ z = Ci := funext fun q ↦ congrArg ContinuousLinearMap.inverse (congrFun hC q)
  refine ⟨start,hStart,4*C₁*(1+2*‖bg‖),by positivity,?_⟩
  refine ⟨?_,?_,?_,fun q hq ↦ hKcS (hActual q hq),?_⟩
  · change ContDiffOn ℝ ∞ C Deep
    rw [← hC]
    exact hβD.comp (hz.mono hDeepH) hZ
  · change ContDiffOn ℝ ∞ Ci Deep
    rw [← hCi]
    exact hβiD.comp (hz.mono hDeepH) hZ
  · intro q hq
    have he : C q = β (z q) := (congrFun hC q).symm
    change (C q).IsInvertible
    rw [he]
    exact hInv (z q) (hZ q hq)
  · intro q hq hLen
    have hD : q ∈ Deep := ⟨hLen,Ioo_subset_Icc_self hq⟩
    have hqH : q ∈ interior (H) := by
      apply (mem_interior_endHalfStrip_iff _ _).2
      have hpos : 0 < (depth) q := zero_lt_one.trans (hStart.trans_lt hLen)
      refine ⟨?_,hq⟩
      by_cases h : i = 0
      · have ha : 0 < -q.1 := by simpa [signedStripTailLength,h] using hpos
        simpa [h] using (neg_pos.mp ha)
      · simpa [signedStripTailLength,h] using hpos
    have hNeighborhood := mem_interior_iff_mem_nhds.mp hqH
    have hDfeature := norm_fderivWithin_harmonicEnd_feature_le hn d₀ δ
      (F.contDiffOn_features.of_le (by simp)) bg hbg i (interior_subset hqH)
    rw [fderivWithin_of_mem_nhds hNeighborhood] at hDfeature
    have hFeat := (F.contDiffOn_features.comp ((R).chart i).smooth ((R).chart i).mapsTo_surface).contDiffAt hNeighborhood
    have hdz : fderiv ℝ z q = (ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        (fderiv ℝ (F.features ∘ (e)) q) :=
      (hasFDerivAt_snd.prodMk (hFeat.differentiableAt (by simp)).hasFDerivAt).fderiv
    have hNormSnd : ‖(ContinuousLinearMap.snd ℝ ℝ ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun v ↦ by
        change ‖v.2‖ ≤ 1 * ‖v‖
        simpa only [one_mul] using norm_snd_le v)
    have hNormDz : ‖fderiv ℝ z q‖ ≤ 1+2*‖bg‖ := by
      rw [hdz,ContinuousLinearMap.opNorm_prod,Prod.norm_def]
      exact max_le (hNormSnd.trans (le_add_of_nonneg_right (by positivity)))
        (hDfeature.trans (le_add_of_nonneg_left zero_le_one))
    have hzAt := (hz.contDiffAt hNeighborhood).differentiableAt (by simp)
    have hKq := hZ q hD
    have hBound : cd (z q) ≤ C₁ := (le_abs_self _).trans
      ((hc (z q) hKq).trans (le_max_right _ _))
    change ‖β (z q)‖ + ‖fderiv ℝ β (z q)‖ + ‖βi (z q)‖ + ‖fderiv ℝ βi (z q)‖ ≤ C₁ at hBound
    have hβp := norm_nonneg (β (z q))
    have hβd := norm_nonneg (fderiv ℝ β (z q))
    have hβip := norm_nonneg (βi (z q))
    have hβid := norm_nonneg (fderiv ℝ βi (z q))
    have h₁ : ‖β (z q)‖ ≤ C₁ := by linarith only [hBound,hβd,hβip,hβid]
    have h₂ : ‖fderiv ℝ β (z q)‖ ≤ C₁ := by linarith only [hBound,hβp,hβip,hβid]
    have h₃ : ‖βi (z q)‖ ≤ C₁ := by linarith only [hBound,hβp,hβd,hβid]
    have h₄ : ‖fderiv ℝ βi (z q)‖ ≤ C₁ := by linarith only [hBound,hβp,hβd,hβip]
    change ‖C q‖ + ‖fderiv ℝ C q‖ + ‖Ci q‖ + ‖fderiv ℝ Ci q‖ ≤ _
    rw [← hC,← hCi,fderiv_comp q ((hβ _ hKq).differentiableAt (by simp)) hzAt,
      fderiv_comp q ((hβi _ hKq).differentiableAt (by simp)) hzAt]
    have hB₁ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ β (z q)) (fderiv ℝ z q)).trans
      (mul_le_mul h₂ hNormDz (norm_nonneg _) hC₁.le)
    have hB₂ := (ContinuousLinearMap.opNorm_comp_le (fderiv ℝ βi (z q)) (fderiv ℝ z q)).trans
      (mul_le_mul h₄ hNormDz (norm_nonneg _) hC₁.le)
    change ‖β (z q)‖ + ‖(fderiv ℝ β (z q)).comp (fderiv ℝ z q)‖ +
      ‖βi (z q)‖ + ‖(fderiv ℝ βi (z q)).comp (fderiv ℝ z q)‖ ≤ _
    nlinarith [mul_nonneg hC₁.le (norm_nonneg bg)]

end JainFirst.Floer.V4
