module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingReadout
public import JainFirst.Pairwise.NativeSelectedContinuationSectionMovingFrame
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactReadout

/-!
# Geometry of the reference chart of the original moving homotopy

The chart is straightened to the identity-neck boundary by the literal relative
clock.  Both complete chord paths are fixed by this chart change.  The frame
bounds use the supplied solution's actual end jets; the target and original
weight are unchanged.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti WithLp
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference

open Floer Floer.V4 Analysis NativeInterface.V2 Unconditional.ContinuationEndJets
  NativeCylindricalSelectedComparison NativeSelectedContinuationSection
  NativeRelativeContinuationSection NativeRelativeContinuationMoving.Readout
open JainFirst.Native.Slice.Block (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "R³" => Fin 3 → ℝ
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "rawSphere" => (fun x : UnitSphere ↦ ofLp (x : Vec3))

/-- The fixed reference and identity clocks have identical exact tails. -/
theorem referenceClock_common_tails (forward : Bool) (T : ℝ) {s : ℝ}
    (hs : s ∈ sourceTails (|T| + 2)) (t : ChordInterval) :
    sectionGaugeClock forward T 0 (stripParameter s, t) = 0 ∧
      sectionGaugeClock forward 0 T (stripParameter s, t) = 0 := by
  have hclock : compactClock forward T (stripParameter s) =
      compactClock forward 0 (stripParameter s) := by
    rw [compactClock_stripParameter, moving_clock_common_tails (by linarith) hs,
      compactClock_zero]
    cases forward <;> norm_num
  simp only [sectionGaugeClock, hclock, sub_self, mul_zero, and_self]

/-- Saturating the original source at the fixed reference cutoff preserves
its entire finite reference clock, at all displacements and both sides. -/
theorem referenceClock_at_boundedLength (forward : Bool) (T : ℝ)
    (s : ℝ) (t : ChordInterval) :
    sectionGaugeClock forward 0 T
        (stripParameter (continuationBoundedLength (|T| + 2) s), t) =
      sectionGaugeClock forward 0 T (stripParameter s, t) := by
  by_cases hleft : s ≤ -(|T| + 2)
  · rw [(referenceClock_common_tails forward T
        (Or.inl (continuationBoundedLength_le_left (by positivity) hleft)) t).2,
      (referenceClock_common_tails forward T (Or.inl hleft) t).2]
  by_cases hright : |T| + 2 ≤ s
  · rw [(referenceClock_common_tails forward T
        (Or.inr (le_continuationBoundedLength_right (by positivity) hright)) t).2,
      (referenceClock_common_tails forward T (Or.inr hright) t).2]
  · rw [continuationBoundedLength_eq_of_mem ⟨le_of_not_ge hleft, le_of_not_ge hright⟩]

/-- The actual smooth compactly supported clock has a bounded first jet. -/
theorem exists_referenceClock_firstJetBound (forward : Bool) (T : ℝ) :
    ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ sectionGaugeClock forward T 0
        (stripParameter w.1, chordParameter w.2)) Floer.closedStrip z‖ ≤ B := by
  have hSmooth : ContDiffOn ℝ ∞ (fun w : Point ↦ sectionGaugeClock forward T 0
      (stripParameter w.1, chordParameter w.2)) Floer.closedStrip :=
    (contDiffOn_sectionGaugeClock_spatial forward T).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  apply exists_continuationClock_firstJetBound_of_affineTails _ hSmooth
    (-(|T| + 2)) (|T| + 2) 0 0 0 0
  · intro z _ h
    simpa only [zero_mul, add_zero] using
      (referenceClock_common_tails forward T (Or.inl h) (chordParameter z.2)).1
  · intro z _ h
    simpa only [zero_mul, add_zero] using
      (referenceClock_common_tails forward T (Or.inr h) (chordParameter z.2)).1

variable {D : Type} [Fintype D]
local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) (forward : Bool)

/-- Straightening at a finite reference neck retains smoothness up to both
boundaries. It is only a change of map coordinates. -/
theorem referencePullback_smooth (T₀ : ℝ) (u : C(Square, M))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) Floer.closedStrip) :
    ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap (sectionGaugePhysicalMap W forward T₀ 0 u)) Floer.closedStrip := by
  have hclock : ContDiffOn ℝ ∞ (fun w : Point ↦ sectionGaugeClock forward T₀ 0
      (stripParameter w.1, chordParameter w.2)) Floer.closedStrip :=
    (contDiffOn_sectionGaugeClock_spatial forward T₀).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  exact (contMDiff_planarGaugeMotion W).comp_contMDiffOn (hclock.contMDiffOn.prodMk hu)

/-- The full product frame is built from the same original full end jets.
The shear changes no sphere coordinate and its planar frame is constant. -/
theorem exists_reference_fullAmbientFrameBounded
    {form : SmoothTwoForm I M} {A : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip A lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ) (T₀ : ℝ) :
    let v := sectionGaugePhysicalMap W forward T₀ 0 u.map
    ∃ F : CobordismFixedBoundaryAmbientFrame incl v, ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ B := by
  dsimp only
  let v := sectionGaugePhysicalMap W forward T₀ 0 u.map
  have hv := referencePullback_smooth W forward T₀ u.map u.smooth
  let c : C(Square, ℂ) := ⟨fun q ↦ (v q).1.1, v.continuous.fst.fst⟩
  let v₀ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.1, v.continuous.fst.snd.fst⟩
  let v₁ : C(Square, UnitSphere) := ⟨fun q ↦ (v q).1.2.2, v.continuous.fst.snd.snd⟩
  let d : C(Square, D → UnitSphere) := ⟨fun q ↦ (v q).2, v.continuous.snd⟩
  have hv₀ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap v₀) Floer.closedStrip :=
    fun z hz ↦ (hv z hz).fst.snd.fst
  have hv₁ : ContMDiffOn 𝓘(ℝ, Point) (𝓡 2) ∞ (stripMap v₁) Floer.closedStrip :=
    fun z hz ↦ (hv z hz).fst.snd.snd
  have hd : ContMDiffOn 𝓘(ℝ, Point) (sphereProductModel D) ∞ (stripMap d) Floer.closedStrip :=
    fun z hz ↦ (hv z hz).snd
  let j₀ : M → R³ := fun x ↦ rawSphere x.1.2.1
  let j₁ : M → R³ := fun x ↦ rawSphere x.1.2.2
  let j (k : D) : M → R³ := fun x ↦ rawSphere (x.2 k)
  have hj₀ : ContMDiff I 𝓘(ℝ, R³) ∞ j₀ := contMDiff_unitSphere_raw.comp
    (contMDiff_fst.comp (contMDiff_snd.comp contMDiff_fst))
  have hj₁ : ContMDiff I 𝓘(ℝ, R³) ∞ j₁ := contMDiff_unitSphere_raw.comp
    (contMDiff_snd.comp (contMDiff_snd.comp contMDiff_fst))
  have hj (k : D) : ContMDiff I 𝓘(ℝ, R³) ∞ (j k) := contMDiff_unitSphere_raw.comp
    ((contMDiff_apply (i := k)).comp contMDiff_snd)
  obtain ⟨B₀, hB₀, hRd₀⟩ := global_firstJet_bound_of_continuationStripFullEndJets hEnd j₀ hj₀
  obtain ⟨B₁, hB₁, hRd₁⟩ := global_firstJet_bound_of_continuationStripFullEndJets hEnd j₁ hj₁
  have hRd (k : D) : ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w ↦ rawSphere (stripMap d w k)) Floer.closedStrip z‖ ≤ B :=
    by
      have heq : (fun w ↦ rawSphere (stripMap d w k)) = j k ∘ stripMap u.map := by
        funext w
        rfl
      rw [heq]
      exact global_firstJet_bound_of_continuationStripFullEndJets hEnd (j k) (hj k)
  obtain ⟨F₀, C₀, hC₀, hF₀⟩ := exists_nativeContinuation_sphereFrameBounded v₀ hv₀ hB₀ hRd₀
  obtain ⟨F₁, C₁, hC₁, hF₁⟩ := exists_nativeContinuation_sphereFrameBounded v₁ hv₁ hB₁ hRd₁
  obtain ⟨Fd, Cd, hCd, hFd⟩ := exists_nativeContinuation_productSphereFrameBounded d hd hRd
  let Fc := cobordismFixedBoundary_complexFrame c
  have hFc : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap Fc.matrix) Floer.closedStrip z‖ ≤ 0 := by
    intro z _
    change ‖fderivWithin ℝ (fun _ : Point ↦ ContinuousLinearMap.id ℝ ℂ) Floer.closedStrip z‖ ≤ 0
    rw [fderivWithin_const_apply]
    exact le_of_eq ContinuousLinearMap.opNorm_zero
  obtain ⟨C₂, hC₂, hF₂⟩ := (F₀.prodMap_firstJetBound F₁ hC₀ hC₁ hF₀ hF₁)
  obtain ⟨C₃, hC₃, hF₃⟩ := Fc.prodMap_firstJetBound (F₀.prodMap F₁) le_rfl hC₂ hFc hF₂
  let F := ((Fc.prodMap (F₀.prodMap F₁)).prodMap Fd)
  have h : (c.prodMk (v₀.prodMk v₁)).prodMk d = v := ContinuousMap.ext fun _ ↦ rfl
  change ∃ F : CobordismFixedBoundaryAmbientFrame incl v,
    ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap F.matrix) Floer.closedStrip z‖ ≤ B
  rw [← h]
  exact ⟨F, (Fc.prodMap (F₀.prodMap F₁)).prodMap_firstJetBound Fd hC₃ hCd hF₃ hFd⟩


/-- The ambient position of the same straightened map has a bounded first
jet. The actual compact clock and actual native map supply the bound. -/
theorem exists_reference_ambient_firstJetBound
    {form : SmoothTwoForm I M} {A : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip A lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ) (T₀ : ℝ) :
    let v := sectionGaugePhysicalMap W forward T₀ 0 u.map
    ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦ incl (stripMap v w)) Floer.closedStrip z‖ ≤ B := by
  dsimp only
  let r : C(Square, ℝ) :=
    ⟨sectionGaugeClock forward T₀ 0, continuous_sectionGaugeClock forward T₀ 0⟩
  let p : C(Square, Ambient) := ⟨incl ∘ u.map, incl.contMDiff.continuous.comp u.map.continuous⟩
  have pSmooth : ContDiffOn ℝ ∞ (stripMap p) Floer.closedStrip :=
    (incl.contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  have rSmooth : ContDiffOn ℝ ∞ (stripMap r) Floer.closedStrip :=
    (contDiffOn_sectionGaugeClock_spatial forward T₀).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ ⟨mem_univ _, hz⟩)
  obtain ⟨BP, hBP, hP⟩ :=
    global_firstJet_bound_of_continuationStripFullEndJets hEnd incl incl.contMDiff
  obtain ⟨BR, hBR, hRbound⟩ := exists_referenceClock_firstJetBound forward T₀
  obtain ⟨BA, hBA, hA⟩ := exists_nativeContinuation_prodMk_firstJetBound r p
    rSmooth pSmooth hBR hBP hRbound hP
  let m (q : ℝ × Ambient) := planarGaugeAmbientMotion W q.1 q.2
  have hm : ContDiff ℝ ∞ m := contDiff_planarGaugeAmbientMotion W
  obtain ⟨B, hB, hBound⟩ := exists_nativeContinuation_comp_firstJetBound (r.prodMk p) m hm
    (rSmooth.prodMk pSmooth) hBA hA
  refine ⟨B, hB, ?_⟩
  have heq : stripMap ((⟨m, hm.continuous⟩ : C(ℝ × Ambient, Ambient)).comp (r.prodMk p)) =
      fun w : Point ↦ incl (stripMap (sectionGaugePhysicalMap W forward T₀ 0 u.map) w) := by
    funext w
    exact planarGaugeAmbientMotion_inclusion W _ _
  rwa [heq] at hBound

end JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference
