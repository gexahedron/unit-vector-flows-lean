module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhaseWindows
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryPhaseCorrection
public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReversePhysicalSup
public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.Analysis.StripShiftIntegral

import all TauCeti.Geometry.Symplectic.Floer.Pregluing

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

section SameFamily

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
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}
  {u : Strip A middle output} {v : Strip A input middle}
  {F₀ : CobordismFixedBoundaryAmbientFrame i u.map} {F₁ : CobordismFixedBoundaryAmbientFrame i v.map}
  {T₀ : CobordismFixedBoundaryCompactTube i j₀ j₁ u.map F₀.matrix}
  {T₁ : CobordismFixedBoundaryCompactTube i j₀ j₁ v.map F₁.matrix}
  {δ : ℝ} {PL PR : Bool → ℝ → Submodule ℝ E}
  (ψ : PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)
  (S : SpatialStripTube I (M := M) δ PL) (R : SpatialStripTube I (M := M) δ PR)
  (eL eR : E ≃L[ℝ] E) (B : Bool → Submodule ℝ E)

local notation "P" ℓ:max => (DirectSplice.tracePlanes ψ S R eL eR B ℓ)
local notation "UOf" ℓ:max => (SpatialStripTube I (M := M) δ (P ℓ))
local notation "DTube" ℓ:max => (DirectSplice.tube ψ S R eL eR ℓ)

/-- The selected middle zero section converges uniformly to the actual middle chord on the fixed buffered band. -/
theorem eventually_directSplice_middleCentre_nativeClose
    (hZero : ∀ t y, A.hamiltonian (t,y) = 0)
    (hx : middle.val chordStart ∈ ψ.source) (hψ : ψ (middle.val chordStart) = 0)
    (hS₀ : ∀ z ∈ closedStrip, S.tube (z,0) = stripMap u.map z)
    (hR₀ : ∀ z ∈ closedStrip, R.tube (z,0) = stripMap v.map z) :
    ∀ ε > (0:ℝ), ∀ᶠ ℓ in atTop, ∀ s : ℝ, |s| ≤ 2 → ∀ t : ChordInterval,
      dist ((DTube ℓ) ((s,t.val),0)) (middle.val t) < ε := by
  let x := middle.val chordStart
  let e := ψ.toOpenPartialHomeomorph
  have hChord (t : ChordInterval) : middle.val t = x :=
    Native.Gluing.chord_constant_of_zeroHamiltonian A hZero middle t
  have hTarget : (0:E) ∈ e.target := hψ ▸ e.map_source hx
  have hx' : e.symm 0 = x := by rw [← hψ]; exact e.left_inv hx
  intro ε hε
  have hinv := (e.symm.continuousAt hTarget).preimage_mem_nhds
    (show ball x ε ∈ 𝓝 (e.symm 0) by rw [hx']; exact isOpen_ball.mem_nhds (mem_ball_self hε))
  obtain ⟨r,hr,hInv⟩ := Metric.mem_nhds_iff.1 hinv
  have hfor := (e.continuousAt hx).preimage_mem_nhds
    (show ball (0:E) (r/3) ∈ 𝓝 (e x) from by
      rw [show e x = 0 from hψ]
      exact isOpen_ball.mem_nhds (mem_ball_self (div_pos hr (by norm_num))))
  obtain ⟨η,hη,hFor⟩ := Metric.mem_nhds_iff.1 hfor
  let tol := min ε η
  have htol : 0 < tol := lt_min hε hη
  obtain ⟨U,hU⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 u.tendsto_slice_atInput tol htol)
  obtain ⟨V,hV⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 v.tendsto_slice_atOutput tol htol)
  filter_upwards [eventually_ge_atTop (max (U+2) (2-V))] with ℓ hℓ s hs t
  have hs' := abs_le.mp hs
  have hU₀ : U ≤ s+ℓ := by linarith only [hs'.1,(le_max_left (U+2) (2-V)).trans hℓ]
  have hV₀ : s-ℓ ≤ V := by linarith only [hs'.2,(le_max_right (U+2) (2-V)).trans hℓ]
  have hu : dist (u.slice (s+ℓ) t) x < tol := by
    rw [← hChord t]
    exact (ContinuousMap.dist_apply_le_dist (f := u.slice (s+ℓ)) (g := middle.val) t).trans_lt (hU _ hU₀)
  have hv : dist (v.slice (s-ℓ) t) x < tol := by
    rw [← hChord t]
    exact (ContinuousMap.dist_apply_le_dist (f := v.slice (s-ℓ)) (g := middle.val) t).trans_lt (hV _ hV₀)
  let z : Point := (s,t.val)
  have hz : z ∈ closedStrip := t.property
  have hc : chordParameter (t:ℝ) = t :=
    Subtype.ext (congrArg Subtype.val (projIcc_of_mem zero_le_one t.property))
  have huValue : stripMap u.map (z+(ℓ,0)) = u.slice (s+ℓ) t := by
    change u.map (stripParameter (s+ℓ),chordParameter (t.val+0)) = _
    rw [add_zero,hc]
    rfl
  have hvValue : stripMap v.map (z-(ℓ,0)) = v.slice (s-ℓ) t := by
    change v.map (stripParameter (s-ℓ),chordParameter (t.val-0)) = _
    rw [sub_zero,hc]
    rfl
  change dist ((DTube ℓ) (z,0)) _ < _
  rw [hChord t,DirectSplice.tube_zero_eq_chartPreglue ψ S R eL eR ℓ
    (stripMap u.map) (stripMap v.map) hS₀ hR₀ hz]
  by_cases hL : z.1 ≤ -1
  · rw [StripGluing.chartPreglue_left _ _ _ hL,huValue]
    exact hu.trans_le (min_le_left _ _)
  by_cases hR : 1 ≤ z.1
  · rw [StripGluing.chartPreglue_right _ _ _ hR,hvValue]
    exact hv.trans_le (min_le_left _ _)
  · simp only [StripGluing.chartPreglue,ite_eq_right hL,ite_eq_right hR,TauCeti.Floer.preglue,
      sub_zero,zero_add,Function.comp_apply,huValue,hvValue]
    apply hInv
    apply mem_ball_zero_iff.mpr
    have hl := mem_ball_zero_iff.mp (hFor (show u.slice (s+ℓ) t ∈ ball x η from
      hu.trans_le (min_le_right _ _)))
    have hr' := mem_ball_zero_iff.mp (hFor (show v.slice (s-ℓ) t ∈ ball x η from
      hv.trans_le (min_le_right _ _)))
    calc
      _ ≤ ‖TauCeti.Floer.pregluingCutoff s • e (u.slice (s+ℓ) t)‖ +
          ‖TauCeti.Floer.pregluingCutoff (-s) • e (v.slice (s-ℓ) t)‖ := norm_add_le _ _
      _ ≤ ‖e (u.slice (s+ℓ) t)‖ + ‖e (v.slice (s-ℓ) t)‖ := by
        simp only [norm_smul,Real.norm_of_nonneg (TauCeti.Floer.pregluingCutoff_nonneg _)]
        exact add_le_add
          (mul_le_of_le_one_left (norm_nonneg _) (TauCeti.Floer.pregluingCutoff_le_one _))
          (mul_le_of_le_one_left (norm_nonneg _) (TauCeti.Floer.pregluingCutoff_le_one _))
      _ < r := by linarith only [hl,hr',hr]


/-- Independent returns are solved before looking up the retained forward chart at the adjusted neck length. -/
theorem exists_reverseCentered_regionalState_for_sameFamily
    (hS : S.compactTube = T₀.tube) (hR : R.compactTube = T₁.tube)
    (P₀ P₁ : InteriorPhaseTest E)
    (hP₀ : (∫ z, P₀.cutoff z * P₀.covector (cobordismFixedBoundary_longitudinalField u.map F₀.frame z)) = 1)
    (hP₁ : (∫ z, P₁.cutoff z * P₁.covector (cobordismFixedBoundary_longitudinalField v.map F₁.frame z)) = 1)
    (hδ : 0 ≤ δ) {ρ : ℝ} (hρ : 0 < ρ)
    (valueCap : ℝ) (hValueCap : 0 < valueCap)
    (Supply : (ℓ : ℝ) → UOf ℓ → Prop)
    (hSupply : ∀ᶠ ℓ in atTop, ∃ U : UOf ℓ, Supply ℓ U ∧ U.radius = ρ ∧ U.tube = DTube ℓ)
    (hReference : ∀ ε > (0:ℝ), ∀ᶠ ℓ in atTop, ∀ s : ℝ, |s| ≤ 2 → ∀ t : ChordInterval,
      dist ((DTube ℓ) ((s,t.val),0)) (middle.val t) < ε)
    (hReader : ∀ rad > (0:ℝ), rad < ρ → ∃ ε > (0:ℝ), ∀ᶠ ℓ in atTop,
      ∀ (U : UOf ℓ), U.radius = ρ → U.tube = DTube ℓ →
        ∀ w' : Strip A input output,
        (∀ s ≤ -1, ∀ t : ChordInterval, dist (w'.slice s t) (u.slice (s+ℓ) t) < ε) →
        (∀ s ≥ 1, ∀ t : ChordInterval, dist (w'.slice s t) (v.slice (s-ℓ) t) < ε) →
        (∀ s : ℝ, |s| ≤ 2 → ∀ t : ChordInterval,
          dist (w'.slice s t) (middle.val t) < ε ∧ dist ((DTube ℓ) ((s,t.val),0)) (middle.val t) < ε) →
        ∃ x : StripW1p δ (P ℓ) 4, x ∈ U.region ∧ U.map x = w'.map ∧
          ∀ z ∈ closedStrip, ‖U.fullBoundedValue x z‖ ≤ rad)
    (w : ℕ → Strip A input output) (cL cR : ℕ → ℝ)
    (hClose : reverseTwoProfilePhysicalSupClose w u v cL cR) :
    ∃ aL aR : ℕ → ℝ, Tendsto aL atTop (𝓝 0) ∧ Tendsto aR atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        let c := (cL n+cR n)/2 + (aL n+aR n)/2
        let ℓ := (cR n-cL n)/2 + (aR n-aL n)/2
        ∃ (U : UOf ℓ) (x : StripW1p δ (P ℓ) 4), Supply ℓ U ∧
          x ∈ U.region ∧ U.map x = ((w n).longitudinalShift c).map ∧
          cylindricalPhysicalPhase P₀ P₁ hδ ℓ eL eR x = 0 ∧
          ‖U.fullBoundedValue x‖ ≤ valueCap := by
  obtain ⟨k₀,σ₀,hσ₀,hOff₀,hRead₀,hC₀,hD₀,hZero₀,hSlope₀⟩ :=
    exists_reverseComponentProbe T₀ u.smooth P₀ hP₀
  obtain ⟨k₁,σ₁,hσ₁,hOff₁,hRead₁,hC₁,hD₁,hZero₁,hSlope₁⟩ :=
    exists_reverseComponentProbe T₁ v.smooth P₁ hP₁
  obtain ⟨r,hr,hrρ,hSmall⟩ := exists_reversePhase_commonValueRadius eL eR hρ hσ₀ hσ₁
  have hLim := reverseProbeWindows_tendsto hClose
  have hCtr (m : C(ChordInterval × ChordInterval,M)) :
      reverseProbeWindow 0 m = ⟨stripMap m,SpatialStripTube.continuous_stripMap m⟩ := by
    ext z
    simp only [reverseProbeWindow,ContinuousMap.coe_mk,compactStripShift_zero]
  have hZ₀ : reverseProbePhase (i := i) k₀ 0 (reverseProbeWindow 0 u.map) = 0 := by rw [hCtr]; exact hZero₀
  have hZ₁ : reverseProbePhase (i := i) k₁ 0 (reverseProbeWindow 0 v.map) = 0 := by rw [hCtr]; exact hZero₁
  have hSl₀ : HasDerivAt (fun s ↦ reverseProbePhase (i := i) k₀ s (reverseProbeWindow 0 u.map)) 1 0 := by
    rw [hCtr]; exact hSlope₀
  have hSl₁ : HasDerivAt (fun s ↦ reverseProbePhase (i := i) k₁ s (reverseProbeWindow 0 v.map)) 1 0 := by
    rw [hCtr]; exact hSlope₁
  obtain ⟨aL,aR,haL,haR,hRoot⟩ := exists_reversePhase_two_returns
    (reverseProbePhase (i := i) k₀) (reverseProbePhase (i := i) k₁) hC₀ hC₁ hD₀ hD₁
    hZ₀ hZ₁ hSl₀ hSl₁ _ _ hLim.1 hLim.2
  let c (n : ℕ) := (cL n+cR n)/2 + (aL n+aR n)/2
  let ℓ (n : ℕ) := (cR n-cL n)/2 + (aR n-aL n)/2
  obtain ⟨hℓ,hPhysical⟩ := reversePhase_recentered_physicalWindows hClose rfl aL aR haL haR
  obtain ⟨ε,hε,hRdr⟩ := hReader (min r valueCap) (lt_min hr hValueCap)
    ((min_le_left _ _).trans_lt hrρ)
  obtain ⟨M₀,hM₀⟩ := P₀.compact.bddAbove_image (continuous_abs.comp continuous_fst).continuousOn
  obtain ⟨M₁,hM₁⟩ := P₁.compact.bddAbove_image (continuous_abs.comp continuous_fst).continuousOn
  refine ⟨aL,aR,haL,haR,?_⟩
  filter_upwards [hRoot,hℓ.eventually hSupply,hℓ.eventually hRdr,hPhysical ε hε,
    hℓ.eventually (hReference ε hε),hℓ.eventually (eventually_ge_atTop (max (M₀+1) (M₁+1)))]
    with n hnRoot hnSupply hnRead hnPhys hnRef hnBig
  obtain ⟨U,hRetain,hUρ,hUTube⟩ := hnSupply
  let w' := (w n).longitudinalShift (c n)
  have hw (s : ℝ) (t : ChordInterval) : w'.slice s t = (w n).slice (c n+s) t := by
    change w'.map (stripParameter s,t) = (w n).map (stripParameter (c n+s),t)
    simp only [w',Strip.longitudinalShift_map,compactStripShift_finite,add_comm]
  obtain ⟨x,hx,hMap,hVal⟩ := hnRead U hUρ hUTube w'
    (fun s hs t ↦ by rw [hw]; exact hnPhys.1 s hs t)
    (fun s hs t ↦ by rw [hw]; exact hnPhys.2.1 s hs t)
    (fun s hs t ↦ by rw [hw]; exact ⟨hnPhys.2.2 s hs t,hnRef s hs t⟩)
  have hLenL : c n-ℓ n = cL n+aL n := by dsimp [c,ℓ]; ring
  have hLenR : c n+ℓ n = cR n+aR n := by dsimp [c,ℓ]; ring
  have hW : reverseProbeWindow 0 (U.map x) = reverseProbeWindow (c n) (w n).map := by
    rw [hMap]
    ext z
    simp only [w',reverseProbeWindow,ContinuousMap.coe_mk,Strip.longitudinalShift_map,compactStripShift_zero]
  have hPhaseL : reverseProbePhase (i := i) k₀ (-ℓ n) (reverseProbeWindow 0 (U.map x)) = 0 := by
    rw [hW,reverseProbePhase_window_add,show -ℓ n+c n = aL n+cL n by linarith only [hLenL],
      ← reverseProbePhase_window_add]
    exact hnRoot.1
  have hPhaseR : reverseProbePhase (i := i) k₁ (ℓ n) (reverseProbeWindow 0 (U.map x)) = 0 := by
    rw [hW,reverseProbePhase_window_add,show ℓ n+c n = aR n+cR n by linarith only [hLenR],
      ← reverseProbePhase_window_add]
    exact hnRoot.2
  have hValCap : ‖U.fullBoundedValue x‖ ≤ valueCap := by
    apply (BoundedContinuousFunction.norm_le hValueCap.le).mpr
    intro z
    let z' := closedStripValuePoint z
    have hz' : z'.val ∈ closedStrip := z'.property
    have heq : U.fullBoundedValue x z = U.fullBoundedValue x z'.val := by
      simp only [U.fullBoundedValue_apply]
      exact congrArg (U.value x) (Subtype.ext (closedStripValuePoint_coe hz').symm)
    rw [heq]
    exact (hVal z'.val hz').trans (min_le_right _ _)
  refine ⟨U,x,hRetain,hx,hMap,?_,hValCap⟩
  apply cylindricalPhysicalPhase_zero_of_reverseProbe_returns ψ S R hS hR eL eR B P₀ P₁ k₀ k₁
    hOff₀ hOff₁ hRead₀ hRead₁ hδ (ℓ n) U hUTube x hx
  · intro z hz
    have hb : |z.1| ≤ M₀ := hM₀ ⟨z,hz,rfl⟩
    have hl : M₀+1 ≤ ℓ n := (le_max_left (M₀+1) (M₁+1)).trans hnBig
    linarith only [hb,hl,le_abs_self z.1]
  · intro z hz
    have hb : |z.1| ≤ M₁ := hM₁ ⟨z,hz,rfl⟩
    have hl : M₁+1 ≤ ℓ n := (le_max_right (M₀+1) (M₁+1)).trans hnBig
    linarith only [hb,hl,neg_le_abs z.1]
  · intro z hz
    apply (hSmall _ ((hVal _ ?_).trans (min_le_left _ _))).1
    have h := Ioo_subset_Icc_self (P₀.interior hz)
    change z.2 - 0 ∈ Icc (0:ℝ) 1
    rw [sub_zero]
    exact h
  · intro z hz
    apply (hSmall _ ((hVal _ ?_).trans (min_le_left _ _))).2
    have h := Ioo_subset_Icc_self (P₁.interior hz)
    change z.2 - 0 ∈ Icc (0:ℝ) 1
    rw [sub_zero]
    exact h
  · exact (hCtr (U.map x)) ▸ hPhaseL
  · exact (hCtr (U.map x)) ▸ hPhaseR

end SameFamily

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_directSplice_middleCentre_nativeClose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.eventually_directSplice_middleCentre_nativeClose

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseCentered_regionalState_for_sameFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseCentered_regionalState_for_sameFamily
