module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmCoreValuePhysical
import JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.FlowBound

/-! A scale-independent bound for the actual same-chart disc-arm frame,
before multiplication by the cutoff. The constant uses the fixed marked
disc's inverse-frame bound, compact-time smoothness of the original flow
and the native W row's own frame bound. No uniformity of arbitrary old
charts, or first spatial derivatives of the composed frame, is asserted. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace DiscRightInverse
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "μS" => ((volume : Measure Point).restrict Floer.openStrip)

local notation "V6F[" X "]" => (Dart X → EuclideanSpace ℝ (Fin 2))
local notation "V6I[" X "]" => (sphereProductModel (Dart X))

/-- On the physical source chosen by V6, the actual composed frame has
one operator bound for all node/scale/point and identifies all physical
old-tangent readbacks. The fixed old chart is selected before the bound. -/
theorem exists_ordinaryMarkedDiscArm_original_frame_bound
    {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
    {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
    (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
    (c : RetainedOrdinaryDiscCarrier P s)
    (d : DiscFaceChart
    (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (μL := ordinaryFaceMaslov G φ s c.2.1)
    (p₀ := sideChordPoint c.1 c.2.1)
    (faceBrane G φ s c.2.1) (potentialProductStructure (Dart E))
    (c.2.2 : OrdinaryFaceFibre G φ P s c.1 c.2.1) (4 : ℝ≥0∞)) :
    ∃ C > (0 : ℝ), ∀ (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε),
      let q := ordinaryMarkedDiscArmSource s c f node ε
      let Q := W.ordinaryMeasured s c node ε hε
      let S := d.marked.toGraphDiscSection
      let g := chordFlow (P.data s) (sideTime c.2.1)
      MapsTo q Floer.closedStrip Floer.closedDisc →
      EqOn (fun p : Point ↦ g p.2 (d.disc.map.val (q p)))
        (stripMap (Q.map 0)) Floer.closedStrip →
      ∀ p ∈ Floer.closedStrip,
        let Γ : V6F[E] →L[ℝ] V6F[E] :=
          (Q.frame 0 p : V6F[E] ≃L[ℝ] V6F[E]).toContinuousLinearMap.comp
            ((mfderiv V6I[E] V6I[E] (g p.2) (S.map 0 (q p)) :
                V6F[E] →L[ℝ] V6F[E]).comp
              ((S.frame 0 (q p)).symm : V6F[E] ≃L[ℝ] V6F[E]).toContinuousLinearMap)
        g p.2 (S.map 0 (q p)) = stripMap (Q.map 0) p ∧ ‖Γ‖ ≤ C ∧
          ∀ ξ : ℂ → V6F[E], Γ (ξ (q p)) = Q.frame 0 p
            (ordinaryMarkedDiscArmPhysicalOldTangent s c d.disc S f node ε ξ p) := by
  let S := d.marked.toGraphDiscSection
  let g := chordFlow (P.data s) (sideTime c.2.1)
  have hg : ContMDiff (𝓘(ℝ).prod V6I[E]) V6I[E] ∞ (Function.uncurry g) :=
    (chordFlow_contMDiff (P.data s) (sphereProductForm_isSymplectic (Dart E)).isNondegenerate).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  obtain ⟨CF,hCF,hFlow⟩ :=
    JainFirst.Unconditional.CylindricalRegularity.Diagonal.Transport.exists_family_derivative_bound g hg
  obtain ⟨CD,hCD,hOld⟩ := d.geometry.frame_bounds
  let B := (W.ordinary s).frameBound
  have hB : 0 < B := (W.ordinary s).frameBound_pos
  have hC : 0 < B * CF * CD := mul_pos (mul_pos hB hCF) hCD
  refine ⟨B * CF * CD,hC,?_⟩
  intro f node ε hε
  dsimp only
  intro hq hcentre p hp
  let q := ordinaryMarkedDiscArmSource s c f node ε
  let Q := W.ordinaryMeasured s c node ε hε
  let w := q p
  let y := S.map 0 w
  have hw : w ∈ Floer.closedDisc := hq hp
  have hcentre' : g p.2 y = stripMap (Q.map 0) p := by
    change g p.2 (S.map 0 w) = _
    rw [S.map_zero]
    exact hcentre hp
  refine ⟨hcentre',?_,fun _ ↦ rfl⟩
  apply ContinuousLinearMap.opNorm_le_bound _ hC.le
  intro v
  let a : TangentSpace V6I[E] y := (S.frame 0 w).symm v
  let b : TangentSpace V6I[E] (g p.2 y) := mfderiv V6I[E] V6I[E] (g p.2) y a
  have ho := (hOld 0 (S.core_subset S.zero_core) w hw a).2
  change ‖(show V6F[E] from a)‖ ≤ CD * ‖S.frame 0 w a‖ at ho
  have ha : ‖(show V6F[E] from a)‖ ≤ CD * ‖v‖ := by
    simpa only [a,ContinuousLinearEquiv.apply_symm_apply] using ho
  have hb := hFlow p.2 hp y a
  change ‖(show V6F[E] from b)‖ ≤ CF * ‖(show V6F[E] from a)‖ at hb
  let Q₀ := ((W.ordinary s).rows c node ε hε).val
  have h0 : Q.sourceEquiv.symm 0 ∈ Q₀.chart.region := Q.zero_mem_region
  have ht := (((W.ordinary s).rows c node ε hε).property.2.2.2
    (Q.sourceEquiv.symm 0) h0 p hp (show V6F[E] from b)).1
  change ‖Q.frame 0 p b‖ ≤ B * ‖(show V6F[E] from b)‖ at ht
  change ‖Q.frame 0 p b‖ ≤ (B * CF * CD) * ‖v‖
  calc
    _ ≤ B * ‖(show V6F[E] from b)‖ := ht
    _ ≤ B * (CF * ‖(show V6F[E] from a)‖) := mul_le_mul_of_nonneg_left hb hB.le
    _ ≤ B * (CF * (CD * ‖v‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hCF.le) hB.le
    _ = _ := by ring

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_original_frame_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_original_frame_bound
