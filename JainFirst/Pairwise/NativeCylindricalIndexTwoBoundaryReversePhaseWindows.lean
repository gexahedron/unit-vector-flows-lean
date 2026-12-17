module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhaseProbe
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhysicalSup
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Analysis.StripShiftIntegral

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices PhaseObservations

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 195000

local notation "Point" => (ℝ × ℝ)
local notation "ds" => ((1,0) : Point)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section SelectedPhase

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}
  {j₀ : SmoothEmbedding I₀ I ∞ N₀ M} {j₁ : SmoothEmbedding I₁ I ∞ N₁ M}
  {u v : C(ChordInterval × ChordInterval,M)}
  {F₀ : CobordismFixedBoundaryAmbientFrame i u} {F₁ : CobordismFixedBoundaryAmbientFrame i v}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u F₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v F₁.matrix}
  {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}

omit [FiniteDimensional ℝ W] in
/-- The selected two-phase map vanishes at a regional readback exactly as required by the forward slice. -/
theorem cylindricalPhysicalPhase_zero_of_reverseProbe_returns
    (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
    (S : SpatialStripTube I (M := M) δ PL) (R : SpatialStripTube I (M := M) δ PR)
    (hS : S.compactTube = T₀.tube) (hR : R.compactTube = T₁.tube)
    (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)
    (P₀ P₁ : InteriorPhaseTest E) (k₀ k₁ : Point × W → ℝ) {σ₀ σ₁ : ℝ}
    (hOff₀ : ∀ z y, z ∉ tsupport P₀.cutoff → k₀ (z,y) = 0)
    (hOff₁ : ∀ z y, z ∉ tsupport P₁.cutoff → k₁ (z,y) = 0)
    (hRead₀ : ∀ z x, x ∈ ball (0:E) σ₀ →
      k₀ (z,i (T₀.tube ((stripParameter z.1,chordParameter z.2),x))) = P₀.cutoff z * P₀.covector x)
    (hRead₁ : ∀ z x, x ∈ ball (0:E) σ₁ →
      k₁ (z,i (T₁.tube ((stripParameter z.1,chordParameter z.2),x))) = P₁.cutoff z * P₁.covector x)
    (hδ : 0 ≤ δ) (ℓ : ℝ)
    (U : SpatialStripTube I (M := M) δ (DirectSplice.tracePlanes ψ S R eL eR B ℓ))
    (hTube : U.tube = DirectSplice.tube ψ S R eL eR ℓ)
    (x : StripW1p δ (DirectSplice.tracePlanes ψ S R eL eR B ℓ) 4) (hx : x ∈ U.region)
    (hPlat₀ : ∀ z ∈ tsupport P₀.cutoff, z.1-ℓ ≤ -1)
    (hPlat₁ : ∀ z ∈ tsupport P₁.cutoff, (1:ℝ) ≤ z.1+ℓ)
    (hSmall₀ : ∀ z ∈ tsupport P₀.cutoff, eL (U.fullBoundedValue x (z-(ℓ,0))) ∈ ball (0:E) σ₀)
    (hSmall₁ : ∀ z ∈ tsupport P₁.cutoff, eR (U.fullBoundedValue x (z-(-ℓ,0))) ∈ ball (0:E) σ₁)
    (hZero₀ : reverseProbePhase (i := i) k₀ (-ℓ)
      ⟨stripMap (U.map x),SpatialStripTube.continuous_stripMap (U.map x)⟩ = 0)
    (hZero₁ : reverseProbePhase (i := i) k₁ ℓ
      ⟨stripMap (U.map x),SpatialStripTube.continuous_stripMap (U.map x)⟩ = 0) :
    cylindricalPhysicalPhase P₀ P₁ hδ ℓ eL eR x = 0 := by
  have hL : P₀.sourceFunctional hδ ℓ eL x = 0 := by
    rw [← reverseProbePhase_eq_sourceFunctional_on_plateau P₀ k₀ hOff₀ hRead₀ hδ
      U x hx ℓ eL (fun z hz y _ ↦ by
        rw [hTube,DirectSplice.tube_left ψ S R eL eR ℓ y (hPlat₀ z hz),sub_add_cancel,
          ← S.compactTube_pullback,hS]) hSmall₀]
    exact hZero₀
  have hR' : P₁.sourceFunctional hδ (-ℓ) eR x = 0 := by
    rw [← reverseProbePhase_eq_sourceFunctional_on_plateau P₁ k₁ hOff₁ hRead₁ hδ
      U x hx (-ℓ) eR (fun z hz y _ ↦ by
        have hs : (1:ℝ) ≤ (z-(-ℓ,0)).1 := by
          change (1:ℝ) ≤ z.1 - -ℓ
          simpa only [sub_neg_eq_add] using hPlat₁ z hz
        have he : z-(-ℓ,0)-(ℓ,0) = z := by ext <;> simp [sub_eq_add_neg]
        rw [hTube,DirectSplice.tube_right ψ S R eL eR ℓ y hs,he,← R.compactTube_pullback,hR]) hSmall₁,
      neg_neg]
    exact hZero₁
  apply Prod.ext
  · change Real.exp (δ*|ℓ|) • P₀.sourceFunctional hδ ℓ eL x = 0
    rw [hL,smul_zero]
  · change Real.exp (δ*|ℓ|) • P₁.sourceFunctional hδ (-ℓ) eR x = 0
    rw [hR',smul_zero]

end SelectedPhase

section ReverseWindows

variable {M : Type} [MetricSpace M]

@[expose] def reverseProbeWindow (a : ℝ) (m : C(ChordInterval × ChordInterval,M)) : C(Point,M) :=
  ⟨stripMap (compactStripShift a m), SpatialStripTube.continuous_stripMap (compactStripShift a m)⟩

variable {E W H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
  {i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W}

/-- Change from the nominal windows to the new midpoint and the exact new half-distance. -/
theorem reverseProbePhase_window_add
    (k : Point × W → ℝ) (w : C(ChordInterval × ChordInterval,M)) (a b : ℝ) :
    reverseProbePhase (i := i) k a (reverseProbeWindow b w) =
      reverseProbePhase (i := i) k (a+b) (reverseProbeWindow 0 w) := by
  simp only [reverseProbePhase,stripShiftIntegral,Function.comp_apply,reverseProbeWindow,
    ContinuousMap.coe_mk,stripMap_compactStripShift,add_zero]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have h : ((z+a • ds).1+b,(z+a • ds).2) = (z+(a+b) • ds) := by
    ext <;> simp [add_assoc]
  exact congrArg (fun z' : Point ↦ k (z,i (stripMap w z'))) h

variable [IsManifold I ∞ M] {form : SmoothTwoForm I M} {A : StripData form}
  {L₀ L₁ : Set M} {input output li lo ri ro : HamiltonianChord A L₀ L₁}

/-- Step 1's physical half-strip estimates imply convergence of the two *actual* windows on every compact test set. -/
theorem reverseProbeWindows_tendsto
    {w : ℕ → Strip A input output} {u : Strip A li lo} {v : Strip A ri ro}
    {cL cR : ℕ → ℝ} (hClose : reverseTwoProfilePhysicalSupClose w u v cL cR) :
    Tendsto (fun n ↦ reverseProbeWindow (cL n) (w n).map) atTop (𝓝 (reverseProbeWindow 0 u.map)) ∧
      Tendsto (fun n ↦ reverseProbeWindow (cR n) (w n).map) atTop (𝓝 (reverseProbeWindow 0 v.map)) := by
  let c (n : ℕ) := (cL n+cR n)/2
  let ℓ (n : ℕ) := (cR n-cL n)/2
  change Tendsto ℓ atTop atTop ∧ _ at hClose
  constructor
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    obtain ⟨R,hR⟩ := (hK.image continuous_fst).bddAbove
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hClose.1.eventually (eventually_ge_atTop R),hClose.2 ε hε] with n hn h z hz
    have hb : z.1 ≤ R := hR (mem_image_of_mem _ hz)
    have hs : z.1-ℓ n ≤ 0 := by linarith
    have e₀ : c n+(z.1-ℓ n) = z.1+cL n := by dsimp [c,ℓ]; ring
    have e₁ : z.1-ℓ n+ℓ n = z.1 := sub_add_cancel _ _
    have h' := h.1 (z.1-ℓ n) hs (chordParameter z.2)
    rw [e₀,e₁,dist_comm] at h'
    simp only [reverseProbeWindow,ContinuousMap.coe_mk,stripMap_compactStripShift,add_zero]
    simpa only [Floer.Strip.slice,stripMap,ContinuousMap.curry_apply] using h'
  · apply ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.2
    intro K hK
    obtain ⟨R,hR⟩ := (hK.image continuous_fst).bddBelow
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hClose.1.eventually (eventually_ge_atTop (-R)),hClose.2 ε hε] with n hn h z hz
    have hb : R ≤ z.1 := hR (mem_image_of_mem _ hz)
    have hs : 0 ≤ z.1+ℓ n := by linarith
    have e₀ : c n+(z.1+ℓ n) = z.1+cR n := by dsimp [c,ℓ]; ring
    have e₁ : z.1+ℓ n-ℓ n = z.1 := add_sub_cancel_right _ _
    have h' := h.2.1 (z.1+ℓ n) hs (chordParameter z.2)
    rw [e₀,e₁,dist_comm] at h'
    simp only [reverseProbeWindow,ContinuousMap.coe_mk,stripMap_compactStripShift,add_zero]
    simpa only [Floer.Strip.slice,stripMap,ContinuousMap.curry_apply] using h'

private theorem reverse_component_shift_uniform
    (v : C(ChordInterval × ChordInterval,M)) (a : ℕ → ℝ) (ha : Tendsto a atTop (𝓝 0)) :
    ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s : ℝ, ∀ t : ChordInterval,
       dist (v (stripParameter (s+a n),t)) (v (stripParameter s,t)) < ε := by
  have ht : Tendsto (fun n ↦ compactStripShift (a n) v) atTop (𝓝 v) := by
    have h := continuous_compactStripShift.continuousAt.tendsto.comp
      (ha.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ v) atTop (𝓝 v)))
    simpa only [Function.comp_def,compactStripShift_zero] using h
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.1 ht ε hε] with n hn s t
  have h := (ContinuousMap.dist_apply_le_dist (f := compactStripShift (a n) v) (g := v)
    (stripParameter s,t)).trans_lt hn
  simpa only [compactStripShift_finite] using h

/-- Small independent component returns preserve the two physical exteriors and the actual broken middle chord, without any weighted smallness. -/
theorem reversePhase_recentered_physicalWindows
    {w : ℕ → Strip A input output} {u : Strip A li lo} {v : Strip A ri ro}
    {cL cR : ℕ → ℝ} (hClose : reverseTwoProfilePhysicalSupClose w u v cL cR) (hMid : li = ro)
    (aL aR : ℕ → ℝ) (haL : Tendsto aL atTop (𝓝 0)) (haR : Tendsto aR atTop (𝓝 0)) :
    let c (n : ℕ) := (cL n+cR n)/2 + (aL n+aR n)/2
    let ℓ (n : ℕ) := (cR n-cL n)/2 + (aR n-aL n)/2
    Tendsto ℓ atTop atTop ∧
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop,
        (∀ s ≤ -1, ∀ t : ChordInterval, dist ((w n).slice (c n+s) t) (u.slice (s+ℓ n) t) < ε) ∧
        (∀ s ≥ 1, ∀ t : ChordInterval, dist ((w n).slice (c n+s) t) (v.slice (s-ℓ n) t) < ε) ∧
        ∀ s : ℝ, |s| ≤ 2 → ∀ t : ChordInterval,
          dist ((w n).slice (c n+s) t) (li.val t) < ε := by
  let c₀ (n : ℕ) := (cL n+cR n)/2
  let ℓ₀ (n : ℕ) := (cR n-cL n)/2
  let k (n : ℕ) := (aL n+aR n)/2
  let d (n : ℕ) := (aR n-aL n)/2
  let c (n : ℕ) := c₀ n+k n
  let ℓ (n : ℕ) := ℓ₀ n+d n
  change Tendsto ℓ₀ atTop atTop ∧ _ at hClose
  have hk : Tendsto k atTop (𝓝 0) := by simpa only [add_zero,zero_div] using (haL.add haR).div_const 2
  have hd : Tendsto d atTop (𝓝 0) := by simpa only [sub_zero,zero_div] using (haR.sub haL).div_const 2
  have hkSmall : ∀ᶠ n in atTop, |k n| < 1 := by
    have h := hk.abs
    simpa only [abs_zero] using h.eventually_lt_const (by norm_num : |(0:ℝ)| < 1)
  have hdSmall : ∀ᶠ n in atTop, -1 ≤ d n := (hd.eventually (lt_mem_nhds (by norm_num : (-1:ℝ) < 0))).mono fun _ h ↦ h.le
  have hℓ : Tendsto ℓ atTop atTop := by
    apply tendsto_atTop_mono' atTop (f₁ := fun n ↦ ℓ₀ n + (-1:ℝ))
    · exact hdSmall.mono fun n hn ↦ add_le_add le_rfl hn
    · exact tendsto_atTop_add_const_right atTop (-1) hClose.1
  refine ⟨hℓ,?_⟩
  intro ε hε
  obtain ⟨U,hU⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput (ε/2) (half_pos hε))
  obtain ⟨V,hV⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atOutput (ε/2) (half_pos hε))
  filter_upwards [hkSmall,hClose.2 (ε/2) (half_pos hε),
    reverse_component_shift_uniform u.map aL haL (ε/2) (half_pos hε),
    reverse_component_shift_uniform v.map aR haR (ε/2) (half_pos hε),
    hClose.1.eventually (eventually_ge_atTop (max (U+3) (3-V)))]
    with n hkₙ hNear hShiftL hShiftR hLong
  have hk' := abs_lt.mp hkₙ
  have ec (s : ℝ) : c n+s = c₀ n+(s+k n) := by dsimp [c]; ring
  refine ⟨?_,?_,?_⟩
  · intro s hs t
    have e : s+k n+ℓ₀ n = (s+ℓ n)+aL n := by dsimp [k,ℓ,d]; ring
    have h₀ := hNear.1 (s+k n) (by linarith only [hs,hk'.2]) t
    rw [← ec,e] at h₀
    have h₁ : dist (u.slice ((s+ℓ n)+aL n) t) (u.slice (s+ℓ n) t) < ε/2 := by
      simpa only [Floer.Strip.slice,ContinuousMap.curry_apply] using hShiftL (s+ℓ n) t
    exact (dist_triangle _ (u.slice ((s+ℓ n)+aL n) t) _).trans_lt (by linarith only [h₀,h₁])
  · intro s hs t
    have e : s+k n-ℓ₀ n = (s-ℓ n)+aR n := by dsimp [k,ℓ,d]; ring
    have h₀ := hNear.2.1 (s+k n) (by linarith only [hs,hk'.1]) t
    rw [← ec,e] at h₀
    have h₁ : dist (v.slice ((s-ℓ n)+aR n) t) (v.slice (s-ℓ n) t) < ε/2 := by
      simpa only [Floer.Strip.slice,ContinuousMap.curry_apply] using hShiftR (s-ℓ n) t
    exact (dist_triangle _ (v.slice ((s-ℓ n)+aR n) t) _).trans_lt (by linarith only [h₀,h₁])
  · intro s hs t
    rw [ec]
    have hs' := abs_le.mp hs
    by_cases h : s+k n ≤ 0
    · have h₀ := hNear.1 (s+k n) h t
      have hU₀ : U ≤ s+k n+ℓ₀ n := by
        linarith only [hs'.1,hk'.1,(le_max_left (U+3) (3-V)).trans hLong]
      have h₁ := (ContinuousMap.dist_apply_le_dist (f := u.slice (s+k n+ℓ₀ n)) (g := li.val) t).trans_lt
        (hU _ hU₀)
      exact (dist_triangle _ (u.slice (s+k n+ℓ₀ n) t) _).trans_lt (by linarith only [h₀,h₁])
    · have h₀ := hNear.2.1 (s+k n) (le_of_not_ge h) t
      have hV₀ : s+k n-ℓ₀ n ≤ V := by
        linarith only [hs'.2,hk'.2,(le_max_right (U+3) (3-V)).trans hLong]
      have h₁ := (ContinuousMap.dist_apply_le_dist (f := v.slice (s+k n-ℓ₀ n)) (g := ro.val) t).trans_lt
        (hV _ hV₀)
      rw [hMid]
      exact (dist_triangle _ (v.slice (s+k n-ℓ₀ n) t) _).trans_lt (by linarith only [h₀,h₁])

end ReverseWindows

/-- One small readback ball fits both retained component inverse readers. -/
theorem exists_reversePhase_commonValueRadius
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (eL eR : E ≃L[ℝ] E) {ρ σL σR : ℝ} (hρ : 0 < ρ) (hL : 0 < σL) (hR : 0 < σR) :
    ∃ r > (0:ℝ), r < ρ ∧
      ∀ x : E, ‖x‖ ≤ r → eL x ∈ ball (0:E) σL ∧ eR x ∈ ball (0:E) σR := by
  have H (e : E ≃L[ℝ] E) (σ : ℝ) (hσ : 0 < σ) :
      ∃ r > (0:ℝ), ∀ x : E, ‖x‖ ≤ r → e x ∈ ball (0:E) σ := by
    obtain ⟨s,hs,h⟩ := Metric.mem_nhds_iff.1 (e.continuous.continuousAt.preimage_mem_nhds
      (show ball (0:E) σ ∈ 𝓝 (e 0) by rw [map_zero]; exact isOpen_ball.mem_nhds (mem_ball_self hσ)))
    refine ⟨s/2,half_pos hs,fun x hx ↦ h (mem_ball_zero_iff.mpr (hx.trans_lt (half_lt_self hs)))⟩
  obtain ⟨rL,hrL,hRL⟩ := H eL σL hL
  obtain ⟨rR,hrR,hRR⟩ := H eR σR hR
  let r := min (ρ/2) (min rL rR)
  refine ⟨r,lt_min (half_pos hρ) (lt_min hrL hrR),
    (min_le_left _ _).trans_lt (half_lt_self hρ),fun x hx ↦
    ⟨hRL x (hx.trans ((min_le_right _ _).trans (min_le_left _ _))),
      hRR x (hx.trans ((min_le_right _ _).trans (min_le_right _ _)))⟩⟩

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindricalPhysicalPhase_zero_of_reverseProbe_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindricalPhysicalPhase_zero_of_reverseProbe_returns

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseProbePhase_window_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseProbePhase_window_add

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseProbeWindows_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseProbeWindows_tendsto

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reversePhase_recentered_physicalWindows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reversePhase_recentered_physicalWindows

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reversePhase_commonValueRadius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reversePhase_commonValueRadius
