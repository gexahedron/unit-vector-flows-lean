module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Loop.ChordEnd
import JainFirst.Unconditional.Polygon.Recover.ValueEndDecay

/-!
# The end frame on brane frames along a side of the neck (CD-5, step P, Lemma P)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11h: along a side of end `k`, the literal end frame `C_k`
carries the brane orientation of the side to the orientation of the transported positive brane basis of the end
(`loopSideFrame M k b`).

* `endSide_tendsto`: the polygon converges along the side line of end `k` to the end chord (`u.asymptotic`,
  `Recover.selected_endChart_eq_harmonic`, CD-1 `selectedEndChord_endPaths`);
* `exists_deep_flow_mem`: deep enough on the side line the flowed polygon point lies in any neighbourhood of the chord's
  start point (`chord_eq_flow`, `chordFlow_trans`, `chordFlow_self`);
* `endC_deep_pos`: at a deep side point whose flowed point lies in a chart ball, `C_k ∘ f` is positively related to
  `loopSideFrame M k b` (`endC_loopBraneFrame`, `chordEnd_lower_point_pos`, `chordEnd_upper_point_pos`);
* **`endC_side_pos`**: the same at every side point deeper than `start_k`: a continuous family of brane frames along the
  side segment to a deep point (`exists_continuous_loopBraneFrame`), the trace clause of the end model, constant
  orientation (`exists_pos_of_continuous_frames`), and Lemma S (`LoopBraneFrame.exists_pos`).
-/

public noncomputable section

open Filter Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.Unconditional.Polygon.Capping JainFirst.Unconditional.Polygon.Caps
  JainFirst.Unconditional.Polygon.Caps.Excision JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Centre

variable {Vg Eg : Type} [Fintype Vg] [Fintype Eg] {G : Graph Vg Eg} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "Λ" => V5.Native.HamiltonianSeedParameters
local notation "Label" => Option V2.Label
local notation "Dt" => Dart Eg
local notation "Fibre" => (Dt → EuclideanSpace ℝ (Fin 2))
local notation "rk" => Fintype.card Dt
local notation "Iₛ" => sphereProductModel Dt
local notation "Pt" => (Dt → UnitSphere)
local notation "J₀" => potentialProductStructure Dt
local notation "P⋆" => selectedPair G φ
local notation "hJ" => Native.Slice.Block.productStructure_compatible Dt
local notation "Base" => blockFloerGeometry (P⋆) (J₀) (hJ) (selectedDegree G φ)

variable {a : Λ} {n : ℕ} {hn : 2 ≤ n} {X : Fin (n + 1) → Label} {d₀ : NormalizedDomain n}
  {x : ∀ i : Fin n, (selectedGeometry G φ a).Generators (X i.castSucc) (X i.succ)}
  {z : (selectedGeometry G φ a).Generators (X 0) (X (Fin.last n))}
  {u : Floer.Polygon ((selectedGeometry G φ a).polygonData n X d₀.val)
    ((V2.decoratedLabels G) ∘ FloerGeometry.sideLabels X) ((selectedGeometry G φ a).endPaths X x z)}

local notation "Rh" => harmonicAffineEndRadii d₀.val hn
local notation "XL" k:max => Fin.cases (X 0) (fun j ↦ X (Fin.castSucc j)) k
local notation "XU" k:max => Fin.cases (X (Fin.last n)) (fun j ↦ X (Fin.succ j)) k

variable (M : SelectedLocalModel G φ a hn X d₀ x z u)

/-- **The polygon converges along the side lines of end `k` to the end chord.** -/
theorem endSide_tendsto (k : Fin (n + 1)) (t : ChordInterval) :
    Tendsto (fun s : ℝ ↦ u.toFun (((Rh).chart k).toFun (s, (t : ℝ)))) (endFilter (decide (k = 0)))
      (𝓝 ((selectedEndChord M k).val t)) := by
  have h := (u.asymptotic k).tendsto_at (mem_univ t)
  rw [selectedEndChord_endPaths M k] at h
  refine h.congr fun s ↦ ?_
  have hs : ((s, (t : ℝ)) : ℝ × ℝ) ∈ closedStrip := t.2
  change u.toFun ((((selectedGeometry G φ a).polygonData n X d₀.val).endChart k).toFun (s, (t : ℝ))) = _
  rw [Recover.selected_endChart_eq_harmonic (hn := hn) a d₀.val k hs]

/-- The end filter is not trivial. -/
theorem endFilter_neBot (out : Bool) : (endFilter out).NeBot := by
  cases out
  · change (atTop : Filter ℝ).NeBot
    infer_instance
  · change (atBot : Filter ℝ).NeBot
    infer_instance

/-- Along the end filter the signed depth of a side line eventually exceeds any bound. -/
theorem eventually_le_signedStripTailLength (out : Bool) (t D : ℝ) :
    ∀ᶠ s in endFilter out, D ≤ signedStripTailLength out (s, t) := by
  cases out
  · change ∀ᶠ s in (atTop : Filter ℝ), D ≤ signedStripTailLength false (s, t)
    filter_upwards [eventually_ge_atTop D] with s hs
    simpa [signedStripTailLength] using hs
  · change ∀ᶠ s in (atBot : Filter ℝ), D ≤ signedStripTailLength true (s, t)
    filter_upwards [eventually_le_atBot (-D)] with s hs
    simp only [signedStripTailLength, ↓reduceIte]
    linarith

/-- **Deep on a side line the flowed polygon point lies in any neighbourhood of the chord's start point.** -/
theorem exists_deep_flow_mem (k : Fin (n + 1)) (t : ChordInterval) {N : Set Pt}
    (hN : N ∈ 𝓝 ((selectedEndChord M k).val chordStart)) (D : ℝ) :
    ∃ s : ℝ, D ≤ signedStripTailLength (decide (k = 0)) (s, (t : ℝ)) ∧
      chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) (t : ℝ) 0
        (u.toFun (((Rh).chart k).toFun (s, (t : ℝ)))) ∈ N := by
  set B := FloerGeometry.stripDataAtEnd (Base) X k
  have hform := (sphereProductForm_isSymplectic Dt).isNondegenerate
  have hFlow : ContMDiff Iₛ Iₛ ∞ (chordFlow B (t : ℝ) 0) :=
    (chordFlow_contMDiff B hform).comp ((contMDiff_const (c := ((t : ℝ), (0 : ℝ)))).prodMk contMDiff_id)
  have hg : chordFlow B (t : ℝ) 0 ((selectedEndChord M k).val t) = (selectedEndChord M k).val chordStart := by
    rw [← chord_eq_flow B hform (selectedEndChord M k) t, chordFlow_trans B hform, chordFlow_self]
  have hT : Tendsto (fun s : ℝ ↦ chordFlow B (t : ℝ) 0 (u.toFun (((Rh).chart k).toFun (s, (t : ℝ)))))
      (endFilter (decide (k = 0))) (𝓝 ((selectedEndChord M k).val chordStart)) := by
    rw [← hg]
    exact (hFlow.continuous.tendsto _).comp (endSide_tendsto M k t)
  have := endFilter_neBot (decide (k = 0))
  exact ((eventually_le_signedStripTailLength _ _ D).and (hT hN)).exists

/-- **At a deep side point whose flowed point lies in a chart ball**, the end frame on a brane frame is positively
related to the brane frame of the side. -/
theorem endC_deep_pos [Nonempty Dt] (k : Fin (n + 1)) (b : Bool) {i : Fin (n + 1)}
    (hi : i = (selectedEndModel M k).side b) {w : ℂ} (hw : w ∈ d₀.val.side i) {q : ℝ × ℝ}
    (hq : StripLikeEnd.toFun ((Rh).chart k) q = w) (hq2 : q.2 = if b then 1 else 0) {r : ℝ}
    (hr : Metric.ball (0 : Fibre) r ⊆ (selectedEndChart M k).target)
    (hsrc : chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) q.2 0 (u.toFun w) ∈ (selectedEndChart M k).source)
    (hball : selectedEndChart M k (chordFlow (FloerGeometry.stripDataAtEnd (Base) X k) q.2 0 (u.toFun w)) ∈
      Metric.ball (0 : Fibre) r)
    {f : (Fin rk → ℝ) →L[ℝ] Fibre} (hf : LoopBraneFrame M i w f) :
    ∃ Q : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      ((selectedEndModel M k).C q : Fibre →ₗ[ℝ] Fibre) ∘ₗ (f : (Fin rk → ℝ) →ₗ[ℝ] Fibre) =
        loopSideFrame M k b ∘ₗ Q ∧ 0 < LinearMap.det Q := by
  set B := FloerGeometry.stripDataAtEnd (Base) X k
  obtain ⟨p, β, hp, hβ, hC⟩ := endC_loopBraneFrame M k hw hq hsrc hf
  have hℓ := sideLabels_selectedEndModel_side M k b
  rw [← hi] at hℓ
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hℓ hq2
    have hfun : (selectedEndChart M k ∘ (chordFlow B q.2 0 ∘
        (graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).embedding)) =
        selectedEndChart M k ∘ (graphBranes G φ (V2.decoration (FloerGeometry.sideLabels X i))).embedding := by
      funext y
      simp only [Function.comp_apply, hq2, chordFlow_self]
    rw [hq2, chordFlow_self, ← hp] at hsrc hball
    obtain ⟨Q, hQ, hdet⟩ := chordEnd_lower_point_pos M k hℓ hr hsrc hball β hβ
    refine ⟨Q, ?_, hdet⟩
    rw [← hQ]
    refine LinearMap.ext fun v ↦ ?_
    change (selectedEndModel M k).C q (f v) = _
    rw [hC v, hfun]
    rfl
  | true =>
    simp only [↓reduceIte] at hℓ hq2
    rw [hq2, ← hp] at hsrc hball
    obtain ⟨Q, hQ, hdet⟩ := chordEnd_upper_point_pos M k hℓ hr hsrc hball β hβ
    refine ⟨Q, ?_, hdet⟩
    rw [← hQ]
    refine LinearMap.ext fun v ↦ ?_
    change (selectedEndModel M k).C q (f v) = _
    rw [hC v, hq2]
    rfl

/-- A point of nonnegative signed depth in the closed strip lies in the end half strip. -/
theorem loop_mem_endHalfStrip {out : Bool} {q : ℝ × ℝ} (h : 0 ≤ signedStripTailLength out q)
    (h2 : q ∈ closedStrip) : q ∈ endHalfStrip out := by
  refine ⟨?_, h2⟩
  cases out
  · simpa [signedStripTailLength] using h
  · simp only [signedStripTailLength, ↓reduceIte] at h
    simp only [↓reduceIte]
    linarith

theorem loopSideFrame_injective [Nonempty Dt] (k : Fin (n + 1)) (b : Bool) : Injective (loopSideFrame M k b) := by
  cases b
  · exact basisFrame_injective _
  · exact basisFrame_injective _

/-- **Lemma P: at every side point of end `k` deeper than `start_k`**, the end frame on a brane frame of the polygon
planes is positively related to the brane frame of the side. -/
theorem endC_side_pos [Nonempty Dt] (k : Fin (n + 1)) (b : Bool) {i : Fin (n + 1)} {w : ℂ}
    (hw : w ∈ d₀.val.side i)
    (hq : (Rh).chartCoordinate k w = (((Rh).chartCoordinate k w).1, if b then 1 else 0))
    (hdep : (selectedEndModel M k).start < (Rh).endDepth k w) (hi : i = (selectedEndModel M k).side b)
    {f : (Fin rk → ℝ) →L[ℝ] Fibre} (hf : LoopBraneFrame M i w f) :
    ∃ P : (Fin rk → ℝ) →ₗ[ℝ] (Fin rk → ℝ),
      ((selectedEndModel M k).C ((Rh).chartCoordinate k w) : Fibre →ₗ[ℝ] Fibre) ∘ₗ
          (f : (Fin rk → ℝ) →ₗ[ℝ] Fibre) = loopSideFrame M k b ∘ₗ P ∧ 0 < LinearMap.det P := by
  set m := selectedEndModel M k with hm
  set ψ := selectedEndChart M k with hψ
  set out := decide (k = 0) with hout
  set q₀ := (Rh).chartCoordinate k w with hq₀
  have hwS : w ∈ d₀.val.surface := side_subset_surface' d₀.val i hw
  have hσ₀ : m.start < signedStripTailLength out q₀ := by
    rw [endDepth_eq_signed] at hdep
    exact hdep
  -- a chart ball around the chord's start point
  have hg := (selectedEndChord_spec M k).1
  have hg0 := (selectedEndChord_spec M k).2.1
  have h0T : (0 : Fibre) ∈ ψ.target := by
    have h := ψ.toOpenPartialHomeomorph.map_source hg
    simp only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at h
    rw [← hg0]
    exact h
  obtain ⟨r, hr, hrT⟩ := Metric.isOpen_iff.1 ψ.open_target 0 h0T
  have hNmem : ψ.source ∩ ψ ⁻¹' Metric.ball (0 : Fibre) r ∈ 𝓝 ((selectedEndChord M k).val chordStart) := by
    refine inter_mem (ψ.open_source.mem_nhds hg) ?_
    have hc := ψ.toOpenPartialHomeomorph.continuousAt hg
    simp only [PartialDiffeomorph.toFun'_toOpenPartialHomeomorph] at hc
    exact hc.preimage_mem_nhds (by rw [hg0]; exact Metric.ball_mem_nhds 0 hr)
  -- a deep point on the side line
  let t₀ : ChordInterval := ⟨if b then 1 else 0, by cases b <;> simp⟩
  obtain ⟨s₁, hs₁, hsrc₁, hball₁⟩ := exists_deep_flow_mem M k t₀ hNmem (signedStripTailLength out q₀)
  -- the side segment from `w` to the deep point
  let qp : ChordInterval → ℝ × ℝ := fun τ ↦ ((1 - (τ : ℝ)) * q₀.1 + (τ : ℝ) * s₁, if b then 1 else 0)
  have hqp_cont : Continuous qp :=
    (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
      (continuous_subtype_val.mul continuous_const)).prodMk continuous_const
  have hσ : ∀ τ : ChordInterval, signedStripTailLength out q₀ ≤ signedStripTailLength out (qp τ) := by
    intro τ
    have h0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hlin : signedStripTailLength out (qp τ) = (1 - (τ : ℝ)) * signedStripTailLength out q₀ +
        (τ : ℝ) * signedStripTailLength out (s₁, (t₀ : ℝ)) := by
      change signedStripTailLength out ((1 - (τ : ℝ)) * q₀.1 + (τ : ℝ) * s₁, if b then (1 : ℝ) else 0) = _
      simp only [signedStripTailLength]
      split_ifs <;> ring
    rw [hlin]
    nlinarith
  have hstrip : ∀ τ, qp τ ∈ closedStrip := fun τ ↦ by
    change (if b then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1
    cases b <;> simp
  have hdeepτ : ∀ τ, qp τ ∈ endDeep out m.start := fun τ ↦ ⟨lt_of_lt_of_le hσ₀ (hσ τ), hstrip τ⟩
  have hHτ : ∀ τ, qp τ ∈ endHalfStrip out := fun τ ↦
    loop_mem_endHalfStrip (by linarith [hσ τ, m.start_nonneg]) (hstrip τ)
  let cS : C(ChordInterval, ℂ) :=
    ⟨fun τ ↦ ((Rh).chart k).toFun (qp τ), ((Rh).chart k).smooth.continuousOn.comp_continuous hqp_cont hHτ⟩
  have hcS : ∀ τ, cS τ ∈ d₀.val.side i := by
    intro τ
    have hH' : ((qp τ).1, if b then (1 : ℝ) else 0) ∈ endHalfStrip out := hHτ τ
    have h1 := m.side_mem b (qp τ).1 hH'
    rw [m.end_eq hH'] at h1
    rw [hi]
    exact h1
  -- brane frames along the segment and the end frame on them
  obtain ⟨F₀, hF₀c, hF₀⟩ := exists_continuous_loopBraneFrame M cS hcS
  let F : ChordInterval → (Fin rk → ℝ) →L[ℝ] Fibre := fun τ ↦ (m.C (qp τ)).comp (F₀ τ)
  have hFc : Continuous F := (m.C_smooth.continuousOn.comp_continuous hqp_cont hdeepτ).clm_comp hF₀c
  have hFinj : ∀ τ, Injective (F τ) := by
    intro τ
    have hCinj : Injective (m.C (qp τ)) := by
      intro v v' h
      have h' := congrArg (m.Ci (qp τ)) h
      rwa [(m.C_inv (qp τ) (hdeepτ τ) v).1, (m.C_inv (qp τ) (hdeepτ τ) v').1] at h'
    exact hCinj.comp (LoopBraneFrame.injective M (hF₀ τ))
  have hFrange : ∀ τ, LinearMap.range (F τ : (Fin rk → ℝ) →ₗ[ℝ] Fibre) ≤ LinearMap.range (loopSideFrame M k b) := by
    intro τ
    rintro _ ⟨v, rfl⟩
    rw [range_loopSideFrame]
    have hv : F₀ τ v ∈ polygonPlanes M i (cS τ) := by
      rw [← LoopBraneFrame.range_eq M (hcS τ) (hF₀ τ)]
      exact LinearMap.mem_range_self _ v
    have hH' : ((qp τ).1, if b then (1 : ℝ) else 0) ∈ endHalfStrip out := hHτ τ
    have hd' : m.start < signedStripTailLength out ((qp τ).1, if b then (1 : ℝ) else 0) := (hdeepτ τ).1
    have htr := (m.trace b (qp τ).1 hH' hd' (F₀ τ v)).2
    rw [m.end_eq hH'] at htr
    rw [hi] at hv
    exact htr hv
  -- the deep end of the segment
  have hq1 : qp chordFinish = (s₁, (t₀ : ℝ)) := by
    change ((1 - (1 : ℝ)) * q₀.1 + 1 * s₁, if b then (1 : ℝ) else 0) = (s₁, if b then (1 : ℝ) else 0)
    simp
  have hcS1 : cS chordFinish = ((Rh).chart k).toFun (s₁, (t₀ : ℝ)) := by
    change ((Rh).chart k).toFun (qp chordFinish) = _
    rw [hq1]
  obtain ⟨Q, hQ, hQdet⟩ := endC_deep_pos M k b hi (hcS chordFinish) (q := qp chordFinish) rfl rfl hrT
    (by rw [hcS1]; exact hsrc₁) (by rw [hcS1]; exact hball₁) (hF₀ chordFinish)
  -- constant orientation along the segment
  let : PreconnectedSpace ChordInterval := Subtype.preconnectedSpace (convex_Icc (0 : ℝ) 1).isPreconnected
  obtain ⟨P₀, hP₀, hP₀det⟩ := exists_pos_of_continuous_frames (loopSideFrame M k b)
    (loopSideFrame_injective M k b) F hFc hFinj hFrange chordFinish chordStart ⟨Q, hQ, hQdet⟩
  -- the start of the segment is `w`
  have hq0 : qp chordStart = q₀ := by
    change ((1 - (0 : ℝ)) * q₀.1 + 0 * s₁, if b then (1 : ℝ) else 0) = q₀
    rw [hq]
    simp
  have hcS0 : cS chordStart = w := by
    change ((Rh).chart k).toFun (qp chordStart) = w
    rw [hq0]
    exact (Rh).chart_chartCoordinate k hwS
  have hf₀ := hF₀ chordStart
  rw [hcS0] at hf₀
  obtain ⟨P', hP', hP'det⟩ := LoopBraneFrame.exists_pos M hf₀ hf
  refine ⟨P₀ ∘ₗ P', ?_, by rw [LinearMap.det_comp]; exact mul_pos hP₀det hP'det⟩
  rw [hP', ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, ← hP₀]
  change (((m.C q₀).comp (F₀ chordStart) : (Fin rk → ℝ) →L[ℝ] Fibre) : (Fin rk → ℝ) →ₗ[ℝ] Fibre) ∘ₗ P' =
    (((m.C (qp chordStart)).comp (F₀ chordStart) : (Fin rk → ℝ) →L[ℝ] Fibre) : (Fin rk → ℝ) →ₗ[ℝ] Fibre) ∘ₗ P'
  rw [hq0]

end JainFirst.Unconditional.Polygon.Caps.Degree
