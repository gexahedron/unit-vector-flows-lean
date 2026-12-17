module

public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardExteriorProfiles

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Exact original cylindrical projector profile inputs: use the
original moving frames, closed curved boundary trace, and retained
end readout/decay, not projector data from another source chart. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
set_option quotPrecheck false in
local notation "side" b:max => (if b = true then chordFinish else chordStart)
set_option quotPrecheck false in
local notation "tail" b:max => (if b = true then (atTop : Filter ℝ) else atBot)
local notation "mid" => stripTransportMidpoint

variable {E W H M B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [FiniteDimensional ℝ B₀]
  [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [FiniteDimensional ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  (i : SmoothEmbedding I 𝓘(ℝ,W) ∞ M W)
  (j₀ : SmoothEmbedding I₀ I ∞ N₀ M) (j₁ : SmoothEmbedding I₁ I ∞ N₁ M)
  (u : C(Square,M)) (F : CobordismFixedBoundaryAmbientFrame i u)


/-- On each ACTUAL original trace plane, both the projector and its
first derivative have the exact limits needed for the real-length
source gauge. No new end decay or choice of transverse chart occurs. -/
theorem exists_cylindrical_forward_originalProjectorLimits
    (h₀ : ∀ s, u (s,chordStart) ∈ range j₀) (h₁ : ∀ s, u (s,chordFinish) ∈ range j₁)
    (hu : ContMDiffOn 𝓘(ℝ,Point) I ∞ (stripMap u) closedStrip) {r : ℝ} (hr : 0 < r)
    (hFace : ∀ (b : Bool) (t : ChordInterval), u (side b,t) = u (side b,mid))
    (hRead : ∀ b : Bool, CobordismFixedBoundaryEndReadoutJets I (stripMap u) (u (side b,mid)) (!b) r)
    (hF : ∀ b : Bool, CobordismFixedBoundaryMatrixProfile F.matrix b (fun s ↦ Real.exp (-r * |s|))) :
    ∃ (Proj : Bool → ℝ → (E →L[ℝ] E)) (pLo pHi : Bool → (E →L[ℝ] E)),
      (∀ j, ContDiff ℝ ∞ (Proj j)) ∧
      (∀ j, Tendsto (Proj j) atBot (𝓝 (pLo j)) ∧ Tendsto (Proj j) atTop (𝓝 (pHi j)) ∧
        Tendsto (deriv (Proj j)) atBot (𝓝 0) ∧ Tendsto (deriv (Proj j)) atTop (𝓝 0)) ∧
      ∀ j s, let P := cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame h₀ h₁ j s
        (Proj j s).range = P ∧ ∀ v ∈ P, Proj j s v = v := by
  obtain ⟨p₀,q₀,hp₀,hP₀,_,hRate₀⟩ :=
    exists_cobordismFixedBoundary_traceProjection_exp_limit i j₀ u F chordStart h₀ hu hr hFace hRead hF
  obtain ⟨p₁,q₁,hp₁,hP₁,_,hRate₁⟩ :=
    exists_cobordismFixedBoundary_traceProjection_exp_limit i j₁ u F chordFinish h₁ hu hr hFace hRead hF
  let p (j : Bool) : ℝ → (E →L[ℝ] E) := if j then p₁ else p₀
  let q (j d : Bool) : (E →L[ℝ] E) := if j then q₁ d else q₀ d
  have hTail (j d : Bool) : Tendsto (p j) (tail d) (𝓝 (q j d)) ∧
      Tendsto (deriv (p j)) (tail d) (𝓝 0) := by
    have hRate : ∃ K > (0 : ℝ), ∀ᶠ s in tail d,
        ‖p j s-q j d‖ + ‖deriv (p j) s‖ ≤ K * Real.exp (-r*|s|) := by
      cases j <;> first | exact hRate₀ d | exact hRate₁ d
    obtain ⟨K,_,hK⟩ := hRate
    have hLim : Tendsto (fun s : ℝ ↦ K*Real.exp (-r*|s|)) (tail d) (𝓝 0) := by
      simpa only [mul_zero] using (cobordismFixedBoundary_exponentialMatrixRate_tendsto hr d).const_mul K
    have hV : Tendsto (fun s ↦ ‖p j s-q j d‖) (tail d) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hK.mono fun _ h ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans h) hLim
    have hD : Tendsto (fun s ↦ ‖deriv (p j) s‖) (tail d) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (hK.mono fun _ h ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans h) hLim
    refine ⟨tendsto_iff_norm_sub_tendsto_zero.2 hV,tendsto_zero_iff_norm_tendsto_zero.2 hD⟩
  refine ⟨p,fun j ↦ q j false,fun j ↦ q j true,fun j ↦ ?_,fun j ↦ ?_,?_⟩
  · cases j <;> first | exact hp₀ | exact hp₁
  · exact ⟨(hTail j false).1,(hTail j true).1,(hTail j false).2,(hTail j true).2⟩
  · intro j s
    cases j
    · exact hP₀ s _ (h₀ (stripParameter s)).choose_spec
    · exact hP₁ s _ (h₁ (stripParameter s)).choose_spec

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_forward_originalProjectorLimits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.exists_cylindrical_forward_originalProjectorLimits
