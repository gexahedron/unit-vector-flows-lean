module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmTrace

/-! A fixed-coordinate consumer of the actual old circle and centre
readbacks, with the terminal trace conclusion of the verified old disc
arm trace. This is used without independently reselecting an automorphism. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1550000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Pt" => (D → UnitSphere)
local notation "J₀" => potentialProductStructure D

omit [DecidableEq E] in
private theorem oldDiscArmTrace_tangent_of_supportEq
    {P₀ : ℂ → Submodule ℝ Fibre} {L : Set Pt} {centre : ℂ → Pt}
    {B : BraneData Iₛ Pt} (hL : L = B.support)
    (d : GraphDiscSection (p := 4) P₀ J₀ centre L)
    (hGeom : GraphDiscPhysicalGeometry B (ordinaryMarkedDiscArmCastSupport hL d))
    {w : ℂ} (hw : w ∈ discBoundary) (v : Fibre) (hv : d.frame 0 w v ∈ P₀ w) :
    B.TangentAt (d.map 0 w) v := by
  subst L
  change GraphDiscPhysicalGeometry B d at hGeom
  exact (hGeom.boundary_tangent 0 d.zero_core w hw v).1 hv

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)

local notation "side" => c.2.1
local notation "Bside" =>
  (if c.2.1 then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex)

variable (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))

local notation "hSupportOrd" => ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side

/-- Use the actual circle and centre readback of one supplied marked
coordinate, rather than choose a second automorphism. The hypotheses
are exactly the corresponding fields of the original source theorem. -/
theorem ordinaryMeasured_markedDiscArm_actual_traces_of_source
    (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hqEdge : ∀ x : ℝ, ordinaryMarkedDiscArmSource s c f node ε (x,sideTime side) ∈ discBoundary)
    (hOld : EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2
      (old.map.val (ordinaryMarkedDiscArmSource s c f node ε z)))
      (stripMap ((W.ordinaryMeasured s c node ε hε).map 0)) Floer.closedStrip)
    (ξ : ℂ → Fibre) (hξPlane : ∀ w ∈ discBoundary, ξ w ∈ planesD w) :
    let Q := W.ordinaryMeasured s c node ε hε
    let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
    let u := fun z : Point ↦ Q.frame 0 z (Φ z)
    (∀ x : ℝ, u (x,sideTime side) ∈ Q.native.chart.planes side x) ∧
      ∀ (κ : Point → ℝ), Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 4} →
        (∀ x : ℝ, κ (x,sideTime (!side)) = 0) ∧
        ∀ (b : Bool) (x : ℝ),
          κ (x,sideTime b) • u (x,sideTime b) ∈ Q.native.chart.planes b x := by
  let q := ordinaryMarkedDiscArmSource s c f node ε
  let Q := W.ordinaryMeasured s c node ε hε
  let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
  let u : Point → Fibre := fun z ↦ Q.frame 0 z (Φ z)
  have hZero :
      Q.sourceEquiv.symm (0 : FaceConformalW1p side node ε δ Q.native.chart.planes) =
        (0 : StripW1p δ Q.native.chart.planes 4) := Q.sourceEquiv.symm.map_zero
  have hQmap : Q.map 0 = Q.native.chart.map 0 := by
    change Q.native.chart.map (Q.sourceEquiv.symm 0) = Q.native.chart.map 0
    rw [hZero]
  have hQframe (z : Point) (w : Fibre) :
      Q.frame 0 z w = Q.native.chart.frame 0 z w := by
    change Q.native.chart.frame (Q.sourceEquiv.symm 0) z w = Q.native.chart.frame 0 z w
    rw [hZero]
  have hFlowAtSide : chordFlow (P.data s) (sideTime side) (sideTime side) = id :=
    funext (chordFlow_self (P.data s) (sideTime side))
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hLower,hUpper,_⟩ := Q.native.realized
  have hPlane (b : Bool) (x : ℝ) (w : Fibre) :
      (if b then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex).TangentAt
          (stripMap (Q.native.chart.map 0) (x,sideTime b)) w →
        Q.native.chart.frame 0 (x,sideTime b) w ∈ Q.native.chart.planes b x := by
    cases b
    · have hT₀ : sideTime false = (0 : ℝ) := by simp [sideTime]
      rw [hT₀]
      simpa only [Bool.false_eq_true,↓reduceIte] using (hLower 0 Q.native.zero_core x w).2
    · have hT₁ : sideTime true = (1 : ℝ) := by simp [sideTime]
      rw [hT₁]
      simpa only [↓reduceIte] using (hUpper 0 Q.native.zero_core x w).2
  have hTime (b : Bool) : sideTime b ∈ Set.Icc (0 : ℝ) 1 := by
    cases b <;> simp [sideTime]
  have hat (x : ℝ) : u (x,sideTime side) ∈ Q.native.chart.planes side x := by
    let z : Point := (x,sideTime side)
    let w : Fibre := (S.frame 0 (q z)).symm (ξ (q z))
    have hz : z ∈ Floer.closedStrip := by
      change sideTime side ∈ Set.Icc (0 : ℝ) 1
      exact hTime side
    have hζ : q z ∈ discBoundary := hqEdge x
    have hOldTangent : (Bside).TangentAt (S.map 0 (q z)) w := by
      apply oldDiscArmTrace_tangent_of_supportEq hSupportOrd S hGeom hζ w
      change S.frame 0 (q z) ((S.frame 0 (q z)).symm (ξ (q z))) ∈ planesD (q z)
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact hξPlane _ hζ
    have hPoint : S.map 0 (q z) = stripMap (Q.native.chart.map 0) z := by
      have hh := hOld hz
      change chordFlow (P.data s) (sideTime side) (sideTime side) (old.map.val (q z)) =
        stripMap (Q.map 0) z at hh
      rw [chordFlow_self,hQmap] at hh
      rw [S.map_zero]
      exact hh
    have hTan : (Bside).TangentAt (stripMap (Q.native.chart.map 0) z) w := by
      rw [← hPoint]
      exact hOldTangent
    have hΦ : Φ z = w := by
      change mfderiv Iₛ Iₛ (chordFlow (P.data s) (sideTime side) (sideTime side))
        (S.map 0 (q z)) w = w
      rw [hFlowAtSide,mfderiv_id]
      exact ContinuousLinearMap.id_apply (R₁ := ℝ) (M₁ := TangentSpace Iₛ (S.map 0 (q z))) w
    change Q.frame 0 z (Φ z) ∈ Q.native.chart.planes side x
    rw [hQframe z (Φ z),hΦ]
    exact hPlane side x w hTan
  refine ⟨hat,?_⟩
  intro κ hκ
  have hOpp (x : ℝ) : κ (x,sideTime (!side)) = 0 := by
    by_contra hne
    have hsmall : ‖sideCoordinate side node (x,sideTime (!side))‖ < 1 / 4 := hκ hne
    have hImGen (b : Bool) : (sideCoordinate b node (x,sideTime (!b))).im = 1 := by
      cases b <;> simp [sideTime,sideCoordinate_im]
    have hIm := hImGen side
    have him := Complex.abs_im_le_norm (sideCoordinate side node (x,sideTime (!side)))
    rw [hIm,abs_one] at him
    linarith
  refine ⟨hOpp,?_⟩
  intro b x
  by_cases hb : b = side
  · subst b
    exact (Q.native.chart.planes side x).smul_mem _ (hat x)
  · have he : b = !side := (Bool.not_eq_iff.mpr (Ne.symm hb)).symm
    have hzero : κ (x,sideTime b) = 0 := by
      rw [he]
      exact hOpp x
    rw [hzero,zero_smul]
    exact (Q.native.chart.planes b x).zero_mem

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedDiscArm_actual_traces_of_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedDiscArm_actual_traces_of_source
