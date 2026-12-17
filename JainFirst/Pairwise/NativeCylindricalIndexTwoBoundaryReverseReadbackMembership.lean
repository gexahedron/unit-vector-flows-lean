module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySplice
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackExterior
import all JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryReverseReadbackExterior
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryTubeGeometry
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryRetainedPhysicalPatches
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTraceRecovery
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryNeckBall
public import JainFirst.Analysis.CompactFiberFirstJetComposition
public import JainFirst.Floer.V4.PairExistence.CompactFibreCoordinateInverse
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
public import JainFirst.Pairwise.CobordismFixedBoundaryNativeTubeRecovery
public import JainFirst.Pairwise.CobordismFixedBoundaryPhysicalEndProfiles
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Thickening
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative
import all JainFirst.Floer.V4.PairExistence.CompactChordFibreSplice

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-!
# Reverse readback on the literal cylindrical splice

The finite feature ball is opened in its target, not merely proved
injective in its source. Reverse traces use an estimate on both actual
branches. Actual strip tails are only used to produce regional
Sobolev membership: the tail constants and thresholds may depend on
the given strip and on its translation. There is deliberately no assertion
of uniform convergence in the growing weighted norm and no phase choice.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Pointwise Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open Floer Floer.V4 NativeInterface.V2 JainFirst.Native.StripAnalysis
open TauCeti.Floer (pregluingCutoff pregluingCutoff_nonneg pregluingCutoff_le_one)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local notation "Sq" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

section Membership

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "W" => StripW1p δ planes 4
local notation "μ" => (volume.restrict openStrip : Measure Point)

def reverseReadbackJet (ξ : Point → E) (z : Point) :=
  (ξ z, fderivWithin ℝ ξ closedStrip z (1, 0), fderivWithin ℝ ξ closedStrip z (0, 1))

/-- Local exterior and middle inverse functions agree on overlaps
because they return values in the *same* original source ball of the
*same* physical tube. The resulting readback is smooth across the two
seams, and its actual first jet equals the corresponding local first jet. -/
theorem exists_reverseReadback_glue
    {ι : Type} (S : SpatialStripTube I (M := M) δ planes) (u : C(Sq,M))
    (V : ι → Set Point) (ξ₀ : ι → Point → E) {r : ℝ} (hr : r < S.radius)
    (hOpen : ∀ i, IsOpen (V i))
    (hCover : ∀ z ∈ closedStrip, ∃ i, z ∈ V i)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (ξ₀ i) (closedStrip ∩ V i))
    (hSmall : ∀ i, ∀ z ∈ closedStrip ∩ V i, ‖ξ₀ i z‖ ≤ r)
    (hTube : ∀ i, ∀ z ∈ closedStrip ∩ V i, S.tube (z,ξ₀ i z) = stripMap u z) :
    ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ closedStrip ∧
      (∀ z ∈ closedStrip, ‖ξ z‖ ≤ r ∧ S.tube (z,ξ z) = stripMap u z) ∧
      ∀ i, ∀ z ∈ closedStrip ∩ V i,
         ξ z = ξ₀ i z ∧ reverseReadbackJet ξ z = reverseReadbackJet (ξ₀ i) z := by
  classical
  let ξ (z : Point) : E :=
    if h : z ∈ closedStrip then ξ₀ (Classical.choose (hCover z h)) z else 0
  have hξEq (i : ι) (z : Point) (hz : z ∈ closedStrip ∩ V i) : ξ z = ξ₀ i z := by
    let j := Classical.choose (hCover z hz.1)
    have hj : z ∈ V j := Classical.choose_spec (hCover z hz.1)
    have hiBall : ξ₀ i z ∈ ball (0:E) S.radius :=
      mem_ball_zero_iff.mpr ((hSmall i z hz).trans_lt hr)
    have hjBall : ξ₀ j z ∈ ball (0:E) S.radius :=
      mem_ball_zero_iff.mpr ((hSmall j z ⟨hz.1,hj⟩).trans_lt hr)
    have hEq : ξ₀ j z = ξ₀ i z :=
      S.tube_injective z hjBall hiBall ((hTube j z ⟨hz.1,hj⟩).trans (hTube i z hz).symm)
    change (if h : z ∈ closedStrip then ξ₀ (Classical.choose (hCover z h)) z else 0) = _
    exact (dite_eq_left hz.1).trans hEq
  have hξ : ContDiffOn ℝ ∞ ξ closedStrip := by
    intro z hz
    obtain ⟨i,hi⟩ := hCover z hz
    exact (contDiffWithinAt_inter ((hOpen i).mem_nhds hi)).1
      (contDiffWithinAt_congr_of_mem (hξEq i) ⟨hz,hi⟩ |>.2 (hSmooth i z ⟨hz,hi⟩))
  refine ⟨ξ,hξ,?_,?_⟩
  · intro z hz
    obtain ⟨i,hi⟩ := hCover z hz
    rw [hξEq i z ⟨hz,hi⟩]
    exact ⟨hSmall i z ⟨hz,hi⟩,hTube i z ⟨hz,hi⟩⟩
  · intro i z hz
    have hD : fderivWithin ℝ ξ closedStrip z = fderivWithin ℝ (ξ₀ i) closedStrip z := by
      calc
        _ = fderivWithin ℝ ξ (closedStrip ∩ V i) z :=
          (fderivWithin_inter ((hOpen i).mem_nhds hz.2)).symm
        _ = fderivWithin ℝ (ξ₀ i) (closedStrip ∩ V i) z :=
          fderivWithin_congr' (hξEq i) hz
        _ = _ := fderivWithin_inter ((hOpen i).mem_nhds hz.2)
    exact ⟨hξEq i z hz,by simp only [reverseReadbackJet,hξEq i z hz,hD]⟩

/-- Regional membership of the readback on one given physical splice.
Only the two *separate* exterior estimates are needed; their constants
are allowed to be different and to depend on this translated strip.
No middle weighted-norm estimate occurs. The compactified map read out
is exactly the given smooth map, not an independently chosen solution. -/
theorem reverseReadback_regionalState_of_two_exteriors
    (S : SpatialStripTube I (M := M) δ planes) (u : C(Sq,M))
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hplanes : ∀ s, ξ (s,0) ∈ planes false s ∧ ξ (s,1) ∈ planes true s)
    {r rateL rateR CL CR RL RR : ℝ}
    (hr : 0 ≤ r) (hrS : r < S.radius) (hSmall : ∀ z ∈ closedStrip, ‖ξ z‖ ≤ r)
    (hδL : δ < rateL) (hδR : δ < rateR) (hCL : 0 ≤ CL) (hCR : 0 ≤ CR)
    (hL : ∀ z ∈ closedStrip, z.1 ≤ -RL →
      ‖reverseReadbackJet ξ z‖ ≤ CL * Real.exp (-(rateL * |z.1|)))
    (hR : ∀ z ∈ closedStrip, RR ≤ z.1 →
      ‖reverseReadbackJet ξ z‖ ≤ CR * Real.exp (-(rateR * |z.1|)))
    (hTube : ∀ z ∈ closedStrip, S.tube (z,ξ z) = stripMap u z) :
    ∃ b : W, b ∈ S.region ∧ S.map b = u ∧
      (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ ∧
      ∀ z ∈ closedStrip, S.fullBoundedValue b z = ξ z := by
  let R := max RL RR
  let C := max CL CR
  let rate := min rateL rateR
  have hδ : δ < rate := lt_min hδL hδR
  have hLrate (z : Point) : Real.exp (-(rateL * |z.1|)) ≤ Real.exp (-(rate * |z.1|)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)))
  have hRrate (z : Point) : Real.exp (-(rateR * |z.1|)) ≤ Real.exp (-(rate * |z.1|)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)))
  have hDecay (z : Point) (hz : z ∈ closedStrip) (hRz : R ≤ |z.1|) :
      ‖reverseReadbackJet ξ z‖ ≤ C * Real.exp (-(rate * |z.1|)) := by
    by_cases hz₀ : 0 ≤ z.1
    · have hRz' : RR ≤ z.1 := (le_max_right RL RR).trans
        (by simpa only [abs_of_nonneg hz₀] using hRz)
      exact (hR z hz hRz').trans
        (mul_le_mul (le_max_right _ _) (hRrate z) (Real.exp_pos _).le
          (hCR.trans (le_max_right _ _)))
    · have hRz' : z.1 ≤ -RL := by
        rw [abs_of_neg (lt_of_not_ge hz₀)] at hRz
        linarith only [hRz, le_max_left RL RR]
      exact (hL z hz hRz').trans
        (mul_le_mul (le_max_left _ _) (hLrate z) (Real.exp_pos _).le
          (hCL.trans (le_max_left _ _)))
  obtain ⟨b,hb,hjet,hvalue⟩ := S.exists_regional_state_of_exp_decay
    hδ hr hrS ξ hξ hplanes hSmall hDecay
  exact ⟨b,hb,S.map_eq_of_smooth_representative b hb ξ hξ hjet u hTube,hjet,hvalue⟩

/-- Exterior jets are only needed on the open exterior piece. In
particular, the left readback need not be (and usually is not) valid on
the distant right core. Its constant can depend on the chosen strip.
The derivative in the conclusion is the full closed-strip first jet. -/
theorem exists_reverseExterior_readout_firstJetBound
    {Z D : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D] [CompleteSpace E]
    {U K : Set Z} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {ρ A₀ : ℝ} (hρ : 0 < ρ) (hA₀ : 0 ≤ A₀)
    (Q : Z × D → E) (hQ : ContDiffOn ℝ ∞ Q (U ×ˢ ball (0:D) ρ))
    (χ : Point → Z) (d : Point → D)
    (hχ : ContDiffOn ℝ ∞ χ closedStrip) (hd : ContDiffOn ℝ ∞ d closedStrip)
    (hχK : MapsTo χ closedStrip K)
    (hDχ : ∀ z ∈ closedStrip, ‖fderivWithin ℝ χ closedStrip z‖ ≤ A₀)
    (hZero : ∀ z ∈ closedStrip, Q (χ z,0) = 0)
    {Ω : Set Point} (hΩ : IsOpen Ω)
    (hSmall : ∀ z ∈ closedStrip ∩ Ω, ‖d z‖ ≤ ρ/2) :
    let ξ : Point → E := fun z ↦ Q (χ z,d z)
    ContDiffOn ℝ ∞ ξ (closedStrip ∩ Ω) ∧
    ∃ B > (0:ℝ), ∀ z ∈ closedStrip ∩ Ω,
      ‖reverseReadbackJet ξ z‖ ≤ B * (‖d z‖ + ‖fderivWithin ℝ d closedStrip z‖) := by
  let ξ : Point → E := fun z ↦ Q (χ z,d z)
  let O := closedStrip ∩ Ω
  have hΩD : UniqueDiffOn ℝ O :=
    cylindricalReverse_uniqueDiffOn_closedStrip.inter hΩ
  have hMap : MapsTo (fun z ↦ (χ z,d z)) O (U ×ˢ ball (0:D) ρ) :=
    fun z hz ↦ ⟨hKU (hχK hz.1),mem_ball_zero_iff.mpr ((hSmall z hz).trans_lt (by linarith))⟩
  have hξ : ContDiffOn ℝ ∞ ξ O :=
    hQ.comp ((hχ.mono inter_subset_left).prodMk (hd.mono inter_subset_left)) hMap
  have hDχ' (z : Point) (hz : z ∈ O) : ‖fderivWithin ℝ χ O z‖ ≤ A₀ := by
    rw [show O = closedStrip ∩ Ω from rfl, fderivWithin_inter (hΩ.mem_nhds hz.2)]
    exact hDχ z hz.1
  obtain ⟨B,hB,hBound⟩ := JainFirst.Analysis.exists_fiberDifference_comp_firstJet_bound
    Q U hU hρ hQ K hK hKU (r := ρ/2) (by positivity) (by linarith) hA₀ O hΩD χ d
    ((hχ.mono inter_subset_left).of_le (by simp))
    ((hd.mono inter_subset_left).of_le (by simp))
    (fun z hz ↦ hχK hz.1) hSmall hDχ'
  refine ⟨hξ,B,hB,fun z hz ↦ ?_⟩
  have hEq : EqOn (fun w ↦ Q (χ w,d w) - Q (χ w,0)) ξ O := by
    intro w hw
    dsimp only [ξ]
    rw [hZero w hw.1,sub_zero]
  have hDξ :
      fderivWithin ℝ (fun w ↦ Q (χ w,d w) - Q (χ w,0)) O z =
        fderivWithin ℝ ξ closedStrip z :=
    (fderivWithin_congr' hEq hz).trans (fderivWithin_inter (hΩ.mem_nhds hz.2))
  have hDir (v : Point) (hv : ‖v‖ ≤ 1) :
      ‖ξ z‖ + ‖fderivWithin ℝ ξ closedStrip z v‖ ≤
        B * (‖d z‖ + ‖fderivWithin ℝ d closedStrip z‖) := by
    have h := hBound z hz v hv
    rw [hZero z hz.1,sub_zero,hDξ,show O = closedStrip ∩ Ω from rfl,
      fderivWithin_inter (hΩ.mem_nhds hz.2)] at h
    exact h
  have h₀ := hDir (1,0) (by simp [Prod.norm_def])
  have h₁ := hDir (0,1) (by simp [Prod.norm_def])
  exact norm_prod_le_iff.2 ⟨(le_add_of_nonneg_right (norm_nonneg _)).trans h₀,
    norm_prod_le_iff.2 ⟨(le_add_of_nonneg_left (norm_nonneg _)).trans h₀,
      (le_add_of_nonneg_left (norm_nonneg _)).trans h₁⟩⟩

/-- The buffered physical cover for the reverse readback. The strict
outer intervals use exactly the two literal exterior formulas at ±1;
the middle keeps the overlap buffer ±2 for the same Darboux formula. -/
def reverseReadbackPiece : Option Bool → Set Point
  | none => {z | |z.1| < 2}
  | some false => {z | z.1 < -1}
  | some true => {z | 1 < z.1}

/-- Feed the three original inverse functions into one regional state on
the actual spliced tube. Each inverse may be only regional. The proof
does not impose a weighted bound on the centre of the growing strip. -/
theorem exists_regionalState_of_literal_reverseReadbackPieces
    (S : SpatialStripTube I (M := M) δ planes) (u : C(Sq,M))
    (ξpiece : Option Bool → Point → E) {r rateL rateR CL CR RL RR : ℝ}
    (hr : 0 ≤ r) (hrS : r < S.radius)
    (hSmooth : ∀ i, ContDiffOn ℝ ∞ (ξpiece i) (closedStrip ∩ reverseReadbackPiece i))
    (hSmall : ∀ i, ∀ z ∈ closedStrip ∩ reverseReadbackPiece i, ‖ξpiece i z‖ ≤ r)
    (hTube : ∀ i, ∀ z ∈ closedStrip ∩ reverseReadbackPiece i,
      S.tube (z,ξpiece i z) = stripMap u z)
    (hTrace₀ : ∀ i s, (s,0) ∈ reverseReadbackPiece i → ξpiece i (s,0) ∈ planes false s)
    (hTrace₁ : ∀ i s, (s,1) ∈ reverseReadbackPiece i → ξpiece i (s,1) ∈ planes true s)
    (hδL : δ < rateL) (hδR : δ < rateR) (hCL : 0 ≤ CL) (hCR : 0 ≤ CR)
    (hL : ∀ z ∈ closedStrip, z.1 ≤ -RL → z ∈ reverseReadbackPiece (some false) →
      ‖reverseReadbackJet (ξpiece (some false)) z‖ ≤ CL * Real.exp (-(rateL * |z.1|)))
    (hR : ∀ z ∈ closedStrip, RR ≤ z.1 → z ∈ reverseReadbackPiece (some true) →
      ‖reverseReadbackJet (ξpiece (some true)) z‖ ≤ CR * Real.exp (-(rateR * |z.1|))) :
    ∃ ξ : Point → E, ContDiffOn ℝ ∞ ξ closedStrip ∧ (∀ z ∈ closedStrip, ‖ξ z‖ ≤ r) ∧
      ∃ b : W, b ∈ S.region ∧ S.map b = u ∧
        (b.val : Point → E × E × E) =ᵐ[μ] stripJet δ ξ ∧
        ∀ z ∈ closedStrip, S.fullBoundedValue b z = ξ z := by
  have hOpen (i : Option Bool) : IsOpen (reverseReadbackPiece i) := by
    rcases i with _|i
    · exact isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    · cases i
      · exact isOpen_lt continuous_fst continuous_const
      · exact isOpen_lt continuous_const continuous_fst
  have hCover (z : Point) (_hz : z ∈ closedStrip) : ∃ i, z ∈ reverseReadbackPiece i := by
    by_cases hLz : z.1 < -1
    · exact ⟨some false,hLz⟩
    by_cases hRz : (1:ℝ) < z.1
    · exact ⟨some true,hRz⟩
    refine ⟨none,?_⟩
    change |z.1| < 2
    exact abs_lt.mpr ⟨by linarith only [le_of_not_gt hLz],by linarith only [le_of_not_gt hRz]⟩
  obtain ⟨ξ,hξ,hξBasic,hEq⟩ := exists_reverseReadback_glue S u reverseReadbackPiece
    ξpiece hrS hOpen hCover hSmooth hSmall hTube
  have hPlanes (s : ℝ) : ξ (s,0) ∈ planes false s ∧ ξ (s,1) ∈ planes true s := by
    have hz₀ : (s,(0:ℝ)) ∈ closedStrip := ⟨le_rfl,zero_le_one⟩
    have hz₁ : (s,(1:ℝ)) ∈ closedStrip := ⟨zero_le_one,le_rfl⟩
    obtain ⟨i,hi⟩ := hCover (s,0) hz₀
    obtain ⟨j,hj⟩ := hCover (s,1) hz₁
    constructor
    · rw [(hEq i (s,0) ⟨hz₀,hi⟩).1]
      exact hTrace₀ i s hi
    · rw [(hEq j (s,1) ⟨hz₁,hj⟩).1]
      exact hTrace₁ j s hj
  have hL' (z : Point) (hz : z ∈ closedStrip) (h : z.1 ≤ -(max RL 2)) :
      ‖reverseReadbackJet ξ z‖ ≤ CL * Real.exp (-(rateL * |z.1|)) := by
    have hp : z ∈ reverseReadbackPiece (some false) := by
      change z.1 < -1
      linarith only [h,le_max_right RL (2:ℝ)]
    rw [(hEq (some false) z ⟨hz,hp⟩).2]
    exact hL z hz (h.trans (neg_le_neg (le_max_left RL 2))) hp
  have hR' (z : Point) (hz : z ∈ closedStrip) (h : max RR 2 ≤ z.1) :
      ‖reverseReadbackJet ξ z‖ ≤ CR * Real.exp (-(rateR * |z.1|)) := by
    have hp : z ∈ reverseReadbackPiece (some true) := by
      change 1 < z.1
      linarith only [h,le_max_right RR (2:ℝ)]
    rw [(hEq (some true) z ⟨hz,hp⟩).2]
    exact hR z hz ((le_max_left RR 2).trans h) hp
  exact ⟨ξ,hξ,fun z hz ↦ (hξBasic z hz).1,
    reverseReadback_regionalState_of_two_exteriors S u ξ hξ hPlanes hr hrS
      (fun z hz ↦ (hξBasic z hz).1) hδL hδR hCL hCR hL' hR'
      (fun z hz ↦ (hξBasic z hz).2)⟩

end Membership

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseReadback_glue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseReadback_glue

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseReadback_regionalState_of_two_exteriors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.reverseReadback_regionalState_of_two_exteriors

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_readout_firstJetBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_reverseExterior_readout_firstJetBound

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_regionalState_of_literal_reverseReadbackPieces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_regionalState_of_literal_reverseReadbackPieces
