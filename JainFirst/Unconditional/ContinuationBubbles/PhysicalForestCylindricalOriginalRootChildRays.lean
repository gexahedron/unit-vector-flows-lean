module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRaySelected
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestRootLevelOuterRayShape
public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckBypassPackedRays
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonSign
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassCommonParentClock

/-! Child endpoints for the actual moving-cylinder original-root band.
Read the already packed physical affine map past its finite exceptions,
without a graph re-extraction or any hypothesis about the energy of the
neck between the selected filled level and this chart. -/

@[expose] public noncomputable section

open Bornology Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer ContinuationRemovable StableExtraction

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "HP" => boundaryHalfPlane

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
  {u : ℕ → ContinuationStrip D lower upper input output} {σ : ℕ → ℕ}
  {D' : ContinuationData form} {q : R2} {lo hi K : Set M}
  {v : ℂ → M} {S : Set ℂ} {F : Finset ℂ} {c : ℕ → ℂ} {r : ℕ → ℝ}

/-- The true confinement of the packed map and its mark are inherited
from its own native sphere or disc, not from an energy equality. -/
theorem FrozenPayloadOnChart.original_root_ray_confined
    (T : FrozenPayloadOnChart D' q lo hi K v S) :
    MapsTo v S K ∧ T.payload.attachmentValue ∈ K := by
  have hc := T.confined
  have hd := T.domain
  have hr := T.readback
  generalize hb : T.payload = payload at hc hd hr ⊢
  cases payload with
  | sphere s hn hp =>
    exact ⟨fun z hz ↦ (hr hz) ▸ hc (z : OnePoint ℂ),hc OnePoint.infty⟩
  | disc top hp d hn hpos =>
    refine ⟨fun z hz ↦ ?_,hc (mem_closedBall.2 (by simp))⟩
    rw [← hr hz]
    change d.val ((z-Complex.I)/(z+Complex.I)) ∈ K
    have hz' : z ∈ HP := by
      change S = HP at hd
      rwa [← hd]
    exact hc (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hz').1

/-- On a plane chart both signs of the real coordinate have the same
true mark. The unshifted prelimit sample below is exactly the original
physical point with positive absolute radius. -/
theorem packed_original_root_sphere_child_ray
    (T : FrozenPayloadOnChart D' q lo hi K v (univ : Set ℂ))
    (hMap : NativePhysicalAffineMapReadback u σ c r v univ F)
    (a : ℕ → ℝ) {χ : ℝ} (hχ : χ = 1 ∨ χ = -1)
    (hSign : ∀ᶠ n in atTop, |r n| = χ*r n) :
    let child := fun t : ℝ ↦ v ((χ*t : ℝ) : ℂ)
    MapsTo child univ K ∧ T.payload.attachmentValue ∈ K ∧
    Tendsto child atTop (𝓝 T.payload.attachmentValue) ∧
    ∃ B : ℝ, ∀ t ≥ B, Tendsto (fun n ↦ selectedBubbleWindowMap u σ a n
      (L (c n - (a n : ℂ) + ((|r n| *t : ℝ) : ℂ)))) atTop (𝓝 (child t)) := by
  have hInf : Tendsto v (cocompact ℂ) (𝓝 T.payload.attachmentValue) := by
    have h := T.mark
    have hd := T.domain
    generalize hb : T.payload = payload at h hd ⊢
    cases payload with
    | sphere s hn hp => exact h
    | disc top hp d hn hpos =>
      have hm : (-Complex.I) ∈ HP := by
        change (univ : Set ℂ) = HP at hd
        rw [← hd]
        exact mem_univ _
      change 0 ≤ (-Complex.I).im at hm
      simp at hm
      linarith only [hm]
  have hVals : TendstoLocallyUniformlyOn
      (fun n ↦ (stripMap (u (σ n)).map ∘ L) ∘ planeRescale (c n) (r n))
      v atTop (F : Set ℂ)ᶜ := by
    have hFun : (fun n ↦ (stripMap (u (σ n)).map ∘ L) ∘ planeRescale (c n) (r n)) =
        nativeOriginalPhysicalAffineMap u σ c r := by
      funext n z
      rfl
    rw [hFun,compl_eq_univ_sdiff]
    exact hMap.values
  obtain ⟨hLim,B,hR⟩ := native_plane_abs_width_real_ray_to_existing_mark hχ hSign hVals hInf
  obtain ⟨hK,hMarkK⟩ := T.original_root_ray_confined
  exact ⟨fun _ _ ↦ hK (mem_univ _),hMarkK,hLim,B,fun t ht ↦
    native_original_width_ray_read_at_selected_clock a (hR t ht)⟩

/-- A true disc's projected signed neck centre, then returning the
original horizontal clock, is eventually the literal saved chart centre. -/
theorem native_original_root_boundary_center_eq
    (a : ℕ → ℝ) (hShape : NativePhysicalChartShape c r S) {top : Bool}
    (hEdge : hShape.edge = some top) (hq : q.2 = if top then 1 else 0) :
    ∀ᶠ n in atTop,
      LInv (boundarySourceAffine top q (compactSignedNeckCenter top q (c n - (a n : ℂ)))) +
        (a n : ℂ) = c n := by
  filter_upwards [hShape.local_center_eq_projection_on_edge a hEdge] with n hn
  have h := native_root_level_signed_ray_eq_boundarySourceAffine top q hq
    (c n - (a n : ℂ)) 0
  simp only [neg_zero,ite_self,Complex.ofReal_zero,add_zero] at h
  rw [← h,Complex.equivRealProdCLM.symm_apply_apply,hn,sub_add_cancel]

/-- At the signed real edge, the child samples are on the original
disc chart with its genuine positive width, including the upper-edge
half-turn. The physical limit and compactified mark are not changed. -/
theorem packed_original_root_disc_child_ray
    (T : FrozenPayloadOnChart D' q lo hi K v HP)
    (hMap : NativePhysicalAffineMapReadback u σ c r v HP F)
    (a : ℕ → ℝ) (hShape : NativePhysicalChartShape c r HP) {top : Bool}
    (hEdge : hShape.edge = some top) (hq : q.2 = if top then 1 else 0) :
    let b := fun n ↦ compactSignedNeckCenter top q (c n - (a n : ℂ))
    let child := fun t : ℝ ↦ v (t : ℂ)
    MapsTo child univ K ∧ T.payload.attachmentValue ∈ K ∧
    Tendsto child atTop (𝓝 T.payload.attachmentValue) ∧
    ∃ B : ℝ, ∀ t ≥ B, Tendsto (fun n ↦ selectedBubbleWindowMap u σ a n
      (boundarySourceAffine top q (b n + ((|r n| *t : ℝ) : ℂ)))) atTop (𝓝 (child t)) := by
  have hSign : ∀ᶠ n in atTop, (if top then -|r n| else |r n|) = r n := by
    filter_upwards [hShape.signedEdge top hEdge] with n hn
    cases top
    · exact abs_of_pos hn
    · simp only [ite_true,abs_of_neg hn,neg_neg]
  obtain ⟨hLim,B,hR⟩ := packed_boundary_child_signed_ray_to_infinity T hMap top a
    (native_original_root_boundary_center_eq a hShape hEdge hq) hSign
  obtain ⟨hK,hMarkK⟩ := T.original_root_ray_confined
  exact ⟨fun t _ ↦ hK (by change 0 ≤ (t : ℂ).im; simp),hMarkK,hLim,B,hR⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.original_root_ray_confined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.FrozenPayloadOnChart.original_root_ray_confined

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_original_root_sphere_child_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_original_root_sphere_child_ray

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_original_root_boundary_center_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_original_root_boundary_center_eq

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.packed_original_root_disc_child_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.packed_original_root_disc_child_ray
