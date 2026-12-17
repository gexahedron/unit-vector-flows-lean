module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHInverseGaugeMapBudget
public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport

public import JainFirst.Unconditional.ContinuationEndJets.Interfaces
public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckGauge
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart
import JainFirst.Pairwise.NativeSelectedContinuationSectionReadout
import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound
import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameConstruct
import JainFirst.Native.StripAnalysis.StripPlateauCompactification
import all JainFirst.Floer.StripDomain

/-! Map-side first jets for the literal inverse gauge of a finite round trip.
The actual continuation strip and its end jets at the retained weight are
unchanged. In particular this supplies no bound on a separately given frame. -/

/-! This additive extension includes the original zero-neck state. All
physical data and the proof are retained; only the unnecessary strict
positivity premise is weakened to nonnegativity. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationActualIndexAttachment

open JainFirst.Unconditional.ContinuationActualIndex

open JainFirst.Floer JainFirst.Pairwise
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Native.StripAnalysis
  JainFirst.Unconditional.ContinuationEndJets
  JainFirst.Unconditional.ContinuationRemovable

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {D : Type} [Fintype D]
local notation "M" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "A" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

/-- The literal finite round-trip inverse graph has a bounded ambient first
jet on the original closed strip. The two affine taper tails use the same
oriented starting clock at physical cutoffs -T and T+1. The original datum
can in particular be the actual two-direction translated datum; this lemma
does not change the datum, its selected parameters, the full end paths, or
the weight of its supplied native end certificate. -/
theorem exists_finiteNeckInverseGraph_ambient_firstJetBound_nonnegative
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    {form : SmoothTwoForm I M} {D₀ : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
    (u : ContinuationStrip D₀ lower upper input output) {δ : ℝ}
    (hEnd : ContinuationStripFullEndJets u δ) :
    (∃ Br ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (finiteNeckClockExtended forward T) Floer.closedStrip z‖ ≤ Br) ∧
    ∃ Bv ≥ (0 : ℝ), ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦
        incl (finiteNeckInverseGraph W forward T (stripMap u.map) w).2)
          Floer.closedStrip z‖ ≤ Bv := by
  let κ : ℝ := if forward then 0 else 1
  let ψ (s : ℝ) := compactClock forward T (stripParameter s)
  have hψ : ContDiff ℝ ∞ ψ :=
    (contDiff_compactClock_stripParameter forward).comp (contDiff_const.prodMk contDiff_id)
  have hLeft (s : ℝ) (hs : s ≤ -T) : ψ s = κ := by
    change compactClock forward T (stripParameter s) = κ
    rw [compactClock_stripParameter, clock_negative_tail hT hs, sub_zero]
  have hRight (s : ℝ) (hs : T + 1 ≤ s) : ψ s = κ := by
    change compactClock forward T (stripParameter s) = κ
    rw [compactClock_stripParameter, clock_positive_tail hT hs, sub_zero]
  obtain ⟨c, hc, _, _⟩ := exists_stripPlateauCompactification ψ hψ.continuous κ κ (T + 1)
    (fun s hs ↦ hLeft s (by linarith)) hRight
  let r : C(Square, ℝ) := ⟨fun q ↦ (1 - (q.2 : ℝ)) * c q.1,
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
      (c.continuous.comp continuous_fst)⟩
  have hrEq : EqOn (stripMap r) (finiteNeckClockExtended forward T) Floer.closedStrip := by
    intro z hz
    change (1 - (chordParameter z.2 : ℝ)) * c (stripParameter z.1) = (1 - z.2) * ψ z.1
    rw [hc, congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  have hrSmooth : ContDiffOn ℝ ∞ (stripMap r) Floer.closedStrip :=
    (finiteNeckClockExtended_smooth forward T).contDiffOn.congr (fun z hz ↦ hrEq hz)
  obtain ⟨Br, hBr, hrBound⟩ := exists_continuationClock_firstJetBound_of_affineTails
    (finiteNeckClockExtended forward T) (finiteNeckClockExtended_smooth forward T).contDiffOn
    (-T) (T + 1) κ (-κ) κ (-κ)
    (fun z _ hz ↦ by
      change (1 - z.2) * ψ z.1 = κ + -κ * z.2
      rw [hLeft z.1 hz]
      ring)
    (fun z _ hz ↦ by
      change (1 - z.2) * ψ z.1 = κ + -κ * z.2
      rw [hRight z.1 hz]
      ring)
  have hr (z : Point) (hz : z ∈ Floer.closedStrip) :
      ‖fderivWithin ℝ (stripMap r) Floer.closedStrip z‖ ≤ Br := by
    rw [fderivWithin_congr hrEq (hrEq hz)]
    exact hrBound z hz
  let p : C(Square, A) := ⟨incl ∘ u.map, (incl).contMDiff.continuous.comp u.map.continuous⟩
  have hpSmooth : ContDiffOn ℝ ∞ (stripMap p) Floer.closedStrip :=
    ((incl).contMDiff.comp_contMDiffOn u.smooth).contDiffOn
  obtain ⟨_, _, _, _, _, _, _, _, hGlob⟩ := hEnd
  obtain ⟨Bp, hBp, hp⟩ := hGlob.2 incl (incl).contMDiff
  obtain ⟨Bpair, hBpair, hpair⟩ :=
    exists_nativeContinuation_prodMk_firstJetBound r p hrSmooth hpSmooth hBr hBp hr hp
  let m (q : ℝ × A) := planarGaugeAmbientMotion W (-q.1) q.2
  have hm : ContDiff ℝ ∞ m :=
    (contDiff_planarGaugeAmbientMotion W).comp (contDiff_fst.neg.prodMk contDiff_snd)
  obtain ⟨Bv, hBv, hmap⟩ := exists_nativeContinuation_comp_firstJetBound (r.prodMk p) m hm
    (hrSmooth.prodMk hpSmooth) hBpair hpair
  refine ⟨⟨Br, hBr, hrBound⟩, Bv, hBv, ?_⟩
  have hRead : EqOn (m ∘ stripMap (r.prodMk p))
      (fun z : Point ↦ incl (finiteNeckInverseGraph W forward T (stripMap u.map) z).2)
      Floer.closedStrip := by
    intro z hz
    change planarGaugeAmbientMotion W (-stripMap r z) (incl (stripMap u.map z)) =
      incl (planarGaugeMotion W (-finiteNeckClockExtended forward T z) (stripMap u.map z))
    rw [hrEq hz]
    exact planarGaugeAmbientMotion_inclusion W _ _
  intro z hz
  rw [← fderivWithin_congr hRead (hRead hz)]
  exact hmap z hz

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_finiteNeckInverseGraph_ambient_firstJetBound_nonnegative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_finiteNeckInverseGraph_ambient_firstJetBound_nonnegative

open JainFirst.Floer.V4 JainFirst.NativeInterface.V2 FiniteHReadoutTransport

/-- The bounded source-coordinate cap is independent of the original neck.
The actual inverse centre, gauge clock, frame and their first-jet bounds are
unchanged.  This allows the frozen state feature at cap `T + 1` and the joint
neck feature at cap `|T| + 2` to be built before choosing one common tube
radius, without identifying the two bounded clocks. -/
theorem exists_physicalFeature_firstJetBound_of_actualBudgets_atCap
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) {T : ℝ} (_hT : 0 ≤ T) {cap : ℝ} (hcap : 0 ≤ cap)
    (u v : C(Square, M))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) Floer.closedStrip)
    (hV : ∀ z ∈ Floer.closedStrip, stripMap v z =
      (finiteNeckInverseGraph W forward T (stripMap u) z).2)
    (frame : CobordismFixedBoundaryAmbientFrame incl v)
    (c : C(ChordInterval, ℝ))
    (hc : ∀ s, c (stripParameter s) = continuationBoundedLength cap s)
    (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) *
      JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock forward T q.1)
    {Br Bv BF : ℝ} (hBr : 0 ≤ Br) (hBv : 0 ≤ Bv) (hBF : 0 ≤ BF)
    (hrB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (finiteNeckClockExtended forward T) Floer.closedStrip z‖ ≤ Br)
    (hvB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦
        incl (finiteNeckInverseGraph W forward T (stripMap u) w).2) Floer.closedStrip z‖ ≤ Bv)
    (hFB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap frame.matrix) Floer.closedStrip z‖ ≤ BF) :
    let χ := clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v frame.matrix)
    ContDiffOn ℝ ∞ (stripMap χ) Floer.closedStrip ∧
      ∃ Bχ ≥ 0, ∀ z ∈ Floer.closedStrip,
        ‖fderivWithin ℝ (stripMap χ) Floer.closedStrip z‖ ≤ Bχ := by
  let time : C(Square, ℝ) :=
    ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let length : C(Square, ℝ) := ⟨fun q ↦ c q.1, c.continuous.comp continuous_fst⟩
  let x : C(Square, A) := ⟨incl ∘ v, (incl).contMDiff.continuous.comp v.continuous⟩
  let base := cobordismFixedBoundaryFeature incl v frame.matrix
  have ht : ContDiffOn ℝ ∞ (stripMap time) Floer.closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hl : ContDiffOn ℝ ∞ (stripMap length) Floer.closedStrip := by
    have hLength : stripMap length =
        fun z : Point ↦ continuationBoundedLength cap z.1 := by
      funext z
      exact hc z.1
    rw [hLength]
    exact ((contDiff_continuationBoundedLength cap).comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Point → ℝ))).contDiffOn
  have hτOn : EqOn (stripMap τ) (finiteNeckClockExtended forward T) Floer.closedStrip := by
    intro z hz
    change τ (stripParameter z.1, chordParameter z.2) =
      (1 - z.2) * JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock
        forward T (stripParameter z.1)
    rw [hτ, congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  have hτs : ContDiffOn ℝ ∞ (stripMap τ) Floer.closedStrip :=
    (finiteNeckClockExtended_smooth forward T).contDiffOn.congr hτOn
  have hτB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap τ) Floer.closedStrip z‖ ≤ Br := by
    intro z hz
    rw [fderivWithin_congr' hτOn hz]
    exact hrB z hz
  have hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) Floer.closedStrip :=
    (contMDiff_snd.comp_contMDiffOn
      (finiteNeckInverseGraph_smooth W forward T hu)).congr hV
  have hx : ContDiffOn ℝ ∞ (stripMap x) Floer.closedStrip :=
    ((incl).contMDiff.comp_contMDiffOn hv).contDiffOn
  have hxOn : EqOn (stripMap x)
      (fun z : Point ↦ incl (finiteNeckInverseGraph W forward T (stripMap u) z).2)
      Floer.closedStrip := fun z hz ↦ congrArg incl (hV z hz)
  have hxB : ∀ z ∈ Floer.closedStrip,
      ‖fderivWithin ℝ (stripMap x) Floer.closedStrip z‖ ≤ Bv := by
    intro z hz
    rw [fderivWithin_congr' hxOn hz]
    exact hvB z hz
  obtain ⟨Bt, hBt, htB⟩ :
      ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
        ‖fderivWithin ℝ (stripMap time) Floer.closedStrip z‖ ≤ B := by
    apply exists_continuationClock_firstJetBound_of_affineTails _
      ht 0 0 0 1 0 1 <;> intro z hz _ <;>
      simp only [time, stripMap, ContinuousMap.coe_mk, zero_add, one_mul] <;>
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  obtain ⟨Bl, hBl, hlB⟩ :
      ∃ B ≥ 0, ∀ z ∈ Floer.closedStrip,
        ‖fderivWithin ℝ (stripMap length) Floer.closedStrip z‖ ≤ B := by
    apply exists_continuationClock_firstJetBound_of_affineTails _
      hl (-(cap + 1)) (cap + 1) (-(cap + 1)) 0 (cap + 1) 0
    · intro z _ hs
      change c (stripParameter z.1) = -(cap + 1) + 0 * z.2
      calc
        _ = continuationBoundedLength cap z.1 := hc z.1
        _ = -(cap + 1) := continuationBoundedLength_left_const
          (R := cap) (s := z.1) hcap hs
        _ = _ := by ring
    · intro z _ hs
      change c (stripParameter z.1) = (cap + 1) + 0 * z.2
      calc
        _ = continuationBoundedLength cap z.1 := hc z.1
        _ = cap + 1 := continuationBoundedLength_right_const
          (R := cap) (s := z.1) hcap hs
        _ = _ := by ring
  obtain ⟨Bxf, hBxf, hxf⟩ := exists_nativeContinuation_prodMk_firstJetBound
    x frame.matrix hx frame.matrix_smooth hBv hBF hxB hFB
  obtain ⟨Bb, hBb, hbB⟩ := exists_nativeContinuation_prodMk_firstJetBound
    time (x.prodMk frame.matrix) ht (hx.prodMk frame.matrix_smooth) hBt hBxf htB hxf
  have hb : ContDiffOn ℝ ∞ (stripMap base) Floer.closedStrip :=
    ht.prodMk (hx.prodMk frame.matrix_smooth)
  obtain ⟨Blp, hBlp, hlp⟩ := exists_nativeContinuation_prodMk_firstJetBound
    length time hl ht hBl hBt hlB htB
  obtain ⟨Btb, hBtb, htb⟩ := exists_nativeContinuation_prodMk_firstJetBound
    τ base hτs hb hBr hBb hτB hbB
  refine ⟨(hl.prodMk ht).prodMk (hτs.prodMk hb), ?_⟩
  exact exists_nativeContinuation_prodMk_firstJetBound
    (length.prodMk time) (τ.prodMk base)
    (hl.prodMk ht) (hτs.prodMk hb) hBlp hBtb hlp htb

/-- info: 'JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_physicalFeature_firstJetBound_of_actualBudgets_atCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_physicalFeature_firstJetBound_of_actualBudgets_atCap

end JainFirst.Unconditional.ContinuationActualIndexAttachment
