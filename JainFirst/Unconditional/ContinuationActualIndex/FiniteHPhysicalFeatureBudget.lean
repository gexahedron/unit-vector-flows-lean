module

public import JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport
public import JainFirst.Unconditional.ContinuationRemovable.FiniteNeckGauge
public import JainFirst.Pairwise.NativeSelectedContinuationSectionFrameConstruct
public import JainFirst.Pairwise.NativeSelectedContinuationSectionClockBound
import all JainFirst.Floer.StripDomain

/-!
The next fixed-member input after exact readout transport: one bound for
the entire physical feature jet. The two actual inverse-gauge map/clock
budgets are supplied by the end-jet lane. The derivative budget of the
same supplied frame remains explicit; no new frame, tube, weight, datum,
end label or common varying-neck radius is selected.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationActualIndex.FiniteHPhysicalFeatureBudget

open Floer Floer.V4 JainFirst.Pairwise NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.ContinuationRemovable
  JainFirst.Unconditional.ContinuationActualIndex.FiniteHReadoutTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
local notation "Fibre" => ((ℂ × (R² × R²)) × (D → R²))
local notation "Ambient" => ((ℂ × (Vec3 × Vec3)) × (D → Vec3))
local notation "incl" => cobordismFixedBoundary_fullAmbientInclusion D

variable {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)

/-- All slots belong to the exact finite-neck inverse center and this
same given frame. In particular BF is not inferred for an arbitrary frame
from end regularity. Only within-strip equalities transfer Br and Bv. -/
theorem exists_physicalFeature_firstJetBound_of_actualBudgets
    (forward : Bool) {T : ℝ} (hT : 0 ≤ T)
    (u v : C(Square, Target))
    (hu : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap u) closedStrip)
    (hV : ∀ z ∈ closedStrip, stripMap v z =
      (finiteNeckInverseGraph W forward T (stripMap u) z).2)
    (frame : CobordismFixedBoundaryAmbientFrame incl v)
    (c : C(ChordInterval, ℝ))
    (hc : ∀ s, c (stripParameter s) = continuationBoundedLength (T + 1) s)
    (τ : C(Square, ℝ))
    (hτ : ∀ q, τ q = (1 - (q.2 : ℝ)) *
      JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock forward T q.1)
    {Br Bv BF : ℝ} (hBr : 0 ≤ Br) (hBv : 0 ≤ Bv) (hBF : 0 ≤ BF)
    (hrB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (finiteNeckClockExtended forward T) closedStrip z‖ ≤ Br)
    (hvB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (fun w : Point ↦
        incl (finiteNeckInverseGraph W forward T (stripMap u) w).2) closedStrip z‖ ≤ Bv)
    (hFB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap frame.matrix) closedStrip z‖ ≤ BF) :
    let χ := clockedPhysicalFeature c τ (cobordismFixedBoundaryFeature incl v frame.matrix)
    ContDiffOn ℝ ∞ (stripMap χ) closedStrip ∧
      ∃ Bχ ≥ 0, ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (stripMap χ) closedStrip z‖ ≤ Bχ := by
  let time : C(Square, ℝ) :=
    ⟨fun q ↦ (q.2 : ℝ), continuous_subtype_val.comp continuous_snd⟩
  let length : C(Square, ℝ) := ⟨fun q ↦ c q.1, c.continuous.comp continuous_fst⟩
  let x : C(Square, Ambient) := ⟨incl ∘ v, (incl).contMDiff.continuous.comp v.continuous⟩
  let base := cobordismFixedBoundaryFeature incl v frame.matrix
  have ht : ContDiffOn ℝ ∞ (stripMap time) closedStrip :=
    contDiff_snd.contDiffOn.congr fun z hz ↦
      congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  have hl : ContDiffOn ℝ ∞ (stripMap length) closedStrip := by
    have hLength : stripMap length =
        fun z : Point ↦ continuationBoundedLength (T + 1) z.1 := by
      funext z
      exact hc z.1
    rw [hLength]
    exact ((contDiff_continuationBoundedLength (T + 1)).comp
      (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : Point → ℝ))).contDiffOn
  have hτOn : EqOn (stripMap τ) (finiteNeckClockExtended forward T) closedStrip := by
    intro z hz
    change τ (stripParameter z.1, chordParameter z.2) =
      (1 - z.2) * JainFirst.Pairwise.NativeRelativeContinuationMoving.compactClock
        forward T (stripParameter z.1)
    rw [hτ, congrArg Subtype.val (projIcc_of_mem zero_le_one hz)]
  have hτs : ContDiffOn ℝ ∞ (stripMap τ) closedStrip :=
    (finiteNeckClockExtended_smooth forward T).contDiffOn.congr hτOn
  have hτB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap τ) closedStrip z‖ ≤ Br := by
    intro z hz
    rw [fderivWithin_congr' hτOn hz]
    exact hrB z hz
  have hv : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap v) closedStrip :=
    (contMDiff_snd.comp_contMDiffOn
      (finiteNeckInverseGraph_smooth W forward T hu)).congr hV
  have hx : ContDiffOn ℝ ∞ (stripMap x) closedStrip :=
    ((incl).contMDiff.comp_contMDiffOn hv).contDiffOn
  have hxOn : EqOn (stripMap x)
      (fun z : Point ↦ incl (finiteNeckInverseGraph W forward T (stripMap u) z).2)
      closedStrip := fun z hz ↦ congrArg incl (hV z hz)
  have hxB : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (stripMap x) closedStrip z‖ ≤ Bv := by
    intro z hz
    rw [fderivWithin_congr' hxOn hz]
    exact hvB z hz
  obtain ⟨Bt, hBt, htB⟩ :
      ∃ B ≥ 0, ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (stripMap time) closedStrip z‖ ≤ B := by
    apply exists_continuationClock_firstJetBound_of_affineTails _
      ht 0 0 0 1 0 1 <;> intro z hz _ <;>
      simp only [time, stripMap, ContinuousMap.coe_mk, zero_add, one_mul] <;>
      exact congrArg Subtype.val (projIcc_of_mem zero_le_one hz)
  obtain ⟨Bl, hBl, hlB⟩ :
      ∃ B ≥ 0, ∀ z ∈ closedStrip,
        ‖fderivWithin ℝ (stripMap length) closedStrip z‖ ≤ B := by
    apply exists_continuationClock_firstJetBound_of_affineTails _
      hl (-(T + 2)) (T + 2) (-(T + 2)) 0 (T + 2) 0
    · intro z _ hs
      change c (stripParameter z.1) = -(T + 2) + 0 * z.2
      calc
        _ = continuationBoundedLength (T + 1) z.1 := hc z.1
        _ = -((T + 1) + 1) := continuationBoundedLength_left_const
          (R := T + 1) (s := z.1) (by linarith) (by linarith)
        _ = _ := by ring
    · intro z _ hs
      change c (stripParameter z.1) = (T + 2) + 0 * z.2
      calc
        _ = continuationBoundedLength (T + 1) z.1 := hc z.1
        _ = (T + 1) + 1 := continuationBoundedLength_right_const
          (R := T + 1) (s := z.1) (by linarith) (by linarith)
        _ = _ := by ring
  obtain ⟨Bxf, hBxf, hxf⟩ := exists_nativeContinuation_prodMk_firstJetBound
    x frame.matrix hx frame.matrix_smooth hBv hBF hxB hFB
  obtain ⟨Bb, hBb, hbB⟩ := exists_nativeContinuation_prodMk_firstJetBound
    time (x.prodMk frame.matrix) ht (hx.prodMk frame.matrix_smooth) hBt hBxf htB hxf
  have hb : ContDiffOn ℝ ∞ (stripMap base) closedStrip :=
    ht.prodMk (hx.prodMk frame.matrix_smooth)
  obtain ⟨Blp, hBlp, hlp⟩ := exists_nativeContinuation_prodMk_firstJetBound
    length time hl ht hBl hBt hlB htB
  obtain ⟨Btb, hBtb, htb⟩ := exists_nativeContinuation_prodMk_firstJetBound
    τ base hτs hb hBr hBb hτB hbB
  refine ⟨(hl.prodMk ht).prodMk (hτs.prodMk hb), ?_⟩
  exact exists_nativeContinuation_prodMk_firstJetBound
    (length.prodMk time) (τ.prodMk base)
    (hl.prodMk ht) (hτs.prodMk hb) hBlp hBtb hlp htb

/-- info: 'JainFirst.Unconditional.ContinuationActualIndex.FiniteHPhysicalFeatureBudget.exists_physicalFeature_firstJetBound_of_actualBudgets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_physicalFeature_firstJetBound_of_actualBudgets

end JainFirst.Unconditional.ContinuationActualIndex.FiniteHPhysicalFeatureBudget
