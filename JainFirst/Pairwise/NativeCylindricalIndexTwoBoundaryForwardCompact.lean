module
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundaryForwardMiddle
import all JainFirst.Floer.StripParameterInverse

import all Mathlib.Analysis.Normed.Operator.Basic
import all Mathlib.Analysis.Normed.Group.Constructions

/-! Compact confinement for the actual forward spliced strips. No
compactness of the ambient or global convergence is presumed. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

open JainFirst.Analysis Floer Floer.V4 NativeInterface.V2
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

local instance forwardCompactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input middle output : HamiltonianChord A L₀ L₁}

local instance forwardCompactFibreProper : ProperSpace E := FiniteDimensional.proper ℝ E
local notation "Chart" => (PartialDiffeomorph I 𝓘(ℝ,E) M E ∞)

private theorem forwardCompact_param_cases (s : ChordInterval) :
    s = 0 ∨ s = 1 ∨ ∃ a : ℝ, s = stripParameter a := by
  by_cases h₀ : s = 0
  · exact Or.inl h₀
  by_cases h₁ : s = 1
  · exact Or.inr (Or.inl h₁)
  have hs : (s : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne s.property.1 (fun h ↦ h₀ (Subtype.ext h.symm)),
      lt_of_le_of_ne s.property.2 (fun h ↦ h₁ (Subtype.ext h))⟩
  exact Or.inr (Or.inr ⟨_, (stripParameter_finiteStripParameter s hs).symm⟩)

/-- All full original profile maps, and eventually every full actual
corrected map, lie in ONE compact image set. Use the two fixed physical
exterior tubes on compactified half-balls and the original common
stationary Darboux chart on a single compact ball strictly in its
target. The limiting outer chord maps are literally the original
profile endpoints and are already in the same compact images. -/
theorem cylindrical_forward_exists_compact_image
    (S : SpatialStripTube I (M := M) δ P) (T : SpatialStripTube I (M := M) δ Q)
    (u : Strip A middle output) (v : Strip A input middle)
    (hS : ∀ q : Square, S.compactTube (q,0) = u.map q)
    (hT : ∀ q : Square, T.compactTube (q,0) = v.map q)
    (ψ : Chart) (eL eR : E ≃L[ℝ] E)
    {ι : Type} {p : Filter ι} (ℓ : ι → ℝ) (B : ι → Bool → ℝ → Submodule ℝ E)
    (U : ∀ i, SpatialStripTube I (M := M) δ (B i)) (x : ∀ i, StripW1p δ (B i) 4)
    (w : ι → Strip A input output)
    (hPacket : ∀ᶠ i in p, x i ∈ (U i).region ∧
      (U i).tube = DirectSplice.tube ψ S T eL eR (ℓ i) ∧ (w i).map = (U i).map (x i))
    (hSmall : Tendsto (fun i ↦ ‖(U i).fullBoundedValue (x i)‖) p (𝓝 0))
    {R : ℝ} (hChart : closedBall (0 : E) R ⊆ ψ.target)
    (hMiddle : ∀ᶠ i in p, ∀ z ∈ closedStrip, |z.1| ≤ 1 →
      stripMap ((U i).map (x i)) z ∈ ψ.symm '' closedBall (0 : E) R) :
    ∃ K : Set M, IsCompact K ∧ range u.map ⊆ K ∧ range v.map ⊆ K ∧
      ∀ᶠ i in p, range (w i).map ⊆ K := by
  let L := (univ : Set Square) ×ˢ closedBall (0 : E) (S.radius/2)
  let R' := (univ : Set Square) ×ˢ closedBall (0 : E) (T.radius/2)
  let K₀ := S.compactTube '' L
  let K₁ := T.compactTube '' R'
  let Km := ψ.symm '' closedBall (0 : E) R
  let K := (K₀ ∪ K₁) ∪ Km
  have hK₀ : IsCompact K₀ := (isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (S.compactTube_continuous.mono (by intro q hq; exact
      ⟨mem_univ _,(mem_closedBall.1 hq.2).trans_lt (by linarith [S.radius_pos])⟩))
  have hK₁ : IsCompact K₁ := (isCompact_univ.prod (isCompact_closedBall _ _)).image_of_continuousOn
    (T.compactTube_continuous.mono (by intro q hq; exact
      ⟨mem_univ _,(mem_closedBall.1 hq.2).trans_lt (by linarith [T.radius_pos])⟩))
  have hKm : IsCompact Km :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ.contMDiffOn_invFun.continuousOn.mono hChart)
  have heL : 0 < ‖eL.toContinuousLinearMap‖+1 := by positivity
  have heR : 0 < ‖eR.toContinuousLinearMap‖+1 := by positivity
  let ηL := (S.radius/2)/(‖eL.toContinuousLinearMap‖+1)
  let ηR := (T.radius/2)/(‖eR.toContinuousLinearMap‖+1)
  have hη : 0 < min ηL ηR :=
    lt_min (div_pos (half_pos S.radius_pos) heL) (div_pos (half_pos T.radius_pos) heR)
  have hs := hSmall.eventually (gt_mem_nhds hη)
  have hu (q : Square) : u.map q ∈ K :=
    Or.inl (Or.inl ⟨(q,0),⟨mem_univ _,mem_closedBall_self (half_pos S.radius_pos).le⟩,hS q⟩)
  have hv (q : Square) : v.map q ∈ K :=
    Or.inl (Or.inr ⟨(q,0),⟨mem_univ _,mem_closedBall_self (half_pos T.radius_pos).le⟩,hT q⟩)
  refine ⟨K,(hK₀.union hK₁).union hKm,range_subset_iff.mpr hu,range_subset_iff.mpr hv,?_⟩
  filter_upwards [hPacket,hs,hMiddle] with i hi hxi hm
  rintro _ ⟨⟨s,t⟩,rfl⟩
  rcases forwardCompact_param_cases s with rfl | rfl | ⟨s,rfl⟩
  · change (w i).map (chordStart,t) ∈ K
    rw [(w i).atOutput,← u.atOutput]
    exact hu _
  · change (w i).map (chordFinish,t) ∈ K
    rw [(w i).atInput,← v.atInput]
    exact hv _
  let z : Point := (s,(t : ℝ))
  have hz : z ∈ closedStrip := t.property
  have ht : chordParameter (t : ℝ) = t := projIcc_of_mem zero_le_one t.property
  have hMap : (w i).map (stripParameter s,t) = stripMap ((U i).map (x i)) z := by
    rw [← hi.2.2]
    change _ = (w i).map (stripParameter s,chordParameter (t : ℝ))
    rw [ht]
  rw [hMap]
  let ξ := (U i).fullBoundedValue (x i) z
  have hNorm : ‖ξ‖ < min ηL ηR := ((U i).fullBoundedValue (x i)).norm_coe_le_norm z |>.trans_lt hxi
  by_cases hL : z.1 ≤ -1
  · have hδL : ‖eL ξ‖ ≤ S.radius/2 := by
      calc
        ‖eL ξ‖ ≤ ‖eL.toContinuousLinearMap‖ * ‖ξ‖ := eL.toContinuousLinearMap.le_opNorm ξ
        _ ≤ (‖eL.toContinuousLinearMap‖+1)*‖ξ‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ S.radius/2 := by
          have h := (lt_div_iff₀ heL).1 (hNorm.trans_le (min_le_left _ _))
          nlinarith only [h]
    rw [(U i).stripMap_eq_tube_fullBoundedValue hi.1 hz,hi.2.1,DirectSplice.tube_left ψ S T eL eR (ℓ i) ξ hL,
      ← S.compactTube_pullback]
    exact Or.inl (Or.inl ⟨_,⟨mem_univ _,by simpa only [mem_closedBall,dist_zero_right] using hδL⟩,rfl⟩)
  by_cases hR : 1 ≤ z.1
  · have hδR : ‖eR ξ‖ ≤ T.radius/2 := by
      calc
        ‖eR ξ‖ ≤ ‖eR.toContinuousLinearMap‖ * ‖ξ‖ := eR.toContinuousLinearMap.le_opNorm ξ
        _ ≤ (‖eR.toContinuousLinearMap‖+1)*‖ξ‖ :=
          mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ T.radius/2 := by
          have h := (lt_div_iff₀ heR).1 (hNorm.trans_le (min_le_right _ _))
          nlinarith only [h]
    rw [(U i).stripMap_eq_tube_fullBoundedValue hi.1 hz,hi.2.1,DirectSplice.tube_right ψ S T eL eR (ℓ i) ξ hR,
      ← T.compactTube_pullback]
    exact Or.inl (Or.inr ⟨_,⟨mem_univ _,by simpa only [mem_closedBall,dist_zero_right] using hδR⟩,rfl⟩)
  · exact Or.inr (hm z hz (abs_le.mpr ⟨le_of_not_ge hL,le_of_not_ge hR⟩))

end JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_exists_compact_image' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary.cylindrical_forward_exists_compact_image
