module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryMarkedTailReadback
public import JainFirst.Floer.Cards.MinimalDiscCompactnessClass
public import JainFirst.HamiltonianBubbleTransport

/-! On the actual held-scale ordinary disc arm, the old representative of the
chosen marked section is recovered in its own disc coordinate. The first
variation in the old **state parameter** is transported by the original
Hamiltonian flow and read by the existing Q frame. This does not assert
spatial regularity of the old zero-frame in its source variable. -/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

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
local notation "Ambient" => (D → Vec3)
local notation "dι" => (mfderiv Iₛ 𝓘(ℝ, Ambient) (sphereProductInclusion D))
local notation "J₀" => potentialProductStructure D
local notation "hσ" => sphereProductForm_isSymplectic D

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)

local notation "side" => c.2.1
local notation "a" => c.2.2

/-- The old chart coordinate for the literal inserted representative;
the sign, centre, scale and mark rotation are those of the actual preglue. -/
def ordinaryMarkedDiscArmSource (f : DiscAutomorphism) (node ε : ℝ) (z : Point) : ℂ :=
  f.invFun (((fibreDisc a).mark : ℂ) * discCoordinate side node ε z)

private theorem markedDiscArgument_mem (node ε : ℝ) (hε : 0 < ε)
    {z : Point} (hz : z ∈ Floer.closedStrip) :
    ((fibreDisc a).mark : ℂ) * discCoordinate side node ε z ∈ Floer.closedDisc := by
  have hm : ‖((fibreDisc a).mark : ℂ)‖ = 1 := by
    simpa only [discBoundary,mem_sphere_zero_iff_norm] using (fibreDisc a).mark.property
  rw [Floer.closedDisc,mem_closedBall_zero_iff,norm_mul,hm,one_mul]
  exact discCoordinate_norm_le_one side node hε hz

private theorem markedDiscArgument_attach (node x ε : ℝ) (hε : 0 < ε) :
    ((fibreDisc a).mark : ℂ) * discCoordinate side node ε (x,sideTime side) ∈ discBoundary := by
  have hm : ‖((fibreDisc a).mark : ℂ)‖ = 1 := by
    simpa only [discBoundary,mem_sphere_zero_iff_norm] using (fibreDisc a).mark.property
  change ((fibreDisc a).mark : ℂ) * discCoordinate side node ε (x,sideTime side) ∈
    sphere (0 : ℂ) 1
  rw [mem_sphere_zero_iff_norm,norm_mul,hm,one_mul]
  simpa only [sideTime] using discCoordinate_attach_norm side node x hε

/-- The original marked section can supply its representative, quotient and
mark fields here without rebuilding an old disc chart. The single
automorphism is chosen before the node and positive scale. -/
theorem exists_ordinaryMeasured_markedDiscArm_source
    (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) side) J₀ 1 a.1.val)
    (hQuot : (Quotient.mk _ old : DiscModuli J₀ 1 a.1.val) = a.2.val)
    (hMark : (old.mark 0 : ℂ) = 1) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε),
      let q := ordinaryMarkedDiscArmSource s c f node ε
      let Q := W.ordinaryMeasured s c node ε hε
      ContDiffOn ℝ ∞ q Floer.closedStrip ∧ MapsTo q Floer.closedStrip Floer.closedDisc ∧
      (∀ x : ℝ, q (x,sideTime side) ∈ discBoundary) ∧
      (∀ x : ℝ, q (x,if side then 0 else 1) = 1) ∧
      EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2 (old.map.val (q z)))
        (stripMap (Q.map 0)) Floer.closedStrip := by
  have hRep : (Quotient.mk _ old : DiscModuli J₀ 1 a.1.val) =
      Quotient.mk _ (fibreRepresentative a) := hQuot.trans (fibreRepresentative_quotient a).symm
  obtain ⟨f,hf,hm⟩ := Quotient.exact hRep
  have hMarkDisc : (1 : ℂ) ∈ Floer.closedDisc := by simp [Floer.closedDisc]
  have hMarkEq : f.toFun 1 = ((fibreDisc a).mark : ℂ) := by
    simpa only [hMark,fibreDisc] using hm 0
  refine ⟨f,fun node ε hε ↦ ?_⟩
  let q := ordinaryMarkedDiscArmSource s c f node ε
  let Q := W.ordinaryMeasured s c node ε hε
  have hD : MapsTo (fun z : Point ↦ ((fibreDisc a).mark : ℂ) * discCoordinate side node ε z)
      Floer.closedStrip Floer.closedDisc := fun _ hz ↦ markedDiscArgument_mem s c node ε hε hz
  have hq : MapsTo q Floer.closedStrip Floer.closedDisc := f.mapsTo_closed_inv.comp hD
  have hSmooth : ContDiffOn ℝ ∞ q Floer.closedStrip :=
    f.symm.contDiffOn_closedDisc.comp (contDiffOn_const.mul (discCoordinate_contDiffOn side node hε)) hD
  have hQ : Q.map 0 = ordinaryPreglue a node hε := by
    change Q.native.chart.map (Q.sourceEquiv.symm 0) = ordinaryPreglue a node hε
    rw [Q.sourceEquiv.symm.map_zero]
    exact Q.native.centre_eq
  refine ⟨hSmooth,hq,fun x ↦ f.boundary_inv (markedDiscArgument_attach s c node x ε hε),?_,?_⟩
  · intro x
    change f.invFun (((fibreDisc a).mark : ℂ) *
      discCoordinate side node ε (x,if side then 0 else 1)) = 1
    rw [discCoordinate_opposite_edge,mul_one,← hMarkEq]
    exact f.inverse.1 hMarkDisc
  · intro z hz
    have hOld : old.map.val (q z) = markedDiscMap (fibreDisc a) node ε z := by
      rw [hf (hq hz)]
      change (fibreRepresentative a).map.val
        (f.toFun (f.invFun (((fibreDisc a).mark : ℂ) * discCoordinate side node ε z))) =
          (fibreRepresentative a).map.val (((fibreDisc a).mark : ℂ) * discCoordinate side node ε z)
      rw [f.inverse.2 (hD hz)]
    change chordFlow (P.data s) (sideTime side) z.2 (old.map.val (q z)) = stripMap (Q.map 0) z
    calc
      _ = physicalMap (fibreDisc a) node ε z :=
        congrArg (chordFlow (P.data s) (sideTime side) z.2) hOld
      _ = stripMap (ordinaryPreglue a node hε) z := (ordinaryPreglue_stripMap a node hε hz).symm
      _ = _ := congrArg (fun u ↦ stripMap u z) hQ.symm

/-- At each closed physical point the actual variation of the old section
in its state parameter is pushed forward by the original time map. The
installed Q-zero frame is exactly the checked smooth ambient reader of
that pushforward. The old spatial jet is not assumed or manufactured:
`hOldDerivative` is the old section's scalar state-variation clause. -/
theorem ordinaryMeasured_markedDiscArm_stateVariation
    (node ε : ℝ) (hε : 0 < ε) (hDomains : W.PhysicalDomains)
    (f : DiscAutomorphism) (oldPath : ℝ → ℂ → Pt) (oldVelocity : ℂ → Fibre)
    (hCoordinate : MapsTo (ordinaryMarkedDiscArmSource s c f node ε)
      Floer.closedStrip Floer.closedDisc)
    (hCentre : EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2
      (oldPath 0 (ordinaryMarkedDiscArmSource s c f node ε z)))
      (stripMap ((W.ordinaryMeasured s c node ε hε).map 0)) Floer.closedStrip)
    (hOldDerivative : ∀ q ∈ Floer.closedDisc,
      HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ oldPath t q) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight (oldVelocity q))) {z : Point} (hz : z ∈ Floer.closedStrip) :
    let q := ordinaryMarkedDiscArmSource s c f node ε z
    let g := chordFlow (P.data s) (sideTime side) z.2
    let Φ := mfderiv Iₛ Iₛ g (oldPath 0 q) (oldVelocity q)
    let Q := W.ordinaryMeasured s c node ε hε
    let L := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
    HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ g (oldPath t q)) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight Φ) ∧
      Q.frame 0 z Φ = L z (dι (g (oldPath 0 q)) Φ) := by
  let q := ordinaryMarkedDiscArmSource s c f node ε z
  let g := chordFlow (P.data s) (sideTime side) z.2
  let Φ := mfderiv Iₛ Iₛ g (oldPath 0 q) (oldVelocity q)
  let Q := W.ordinaryMeasured s c node ε hε
  have hG : MDifferentiableAt Iₛ Iₛ g (oldPath 0 q) :=
    ((chordFlowDiffeomorph (P.data s) hσ (sideTime side) z.2).contMDiff.mdifferentiableAt (by simp))
  have hOld := hOldDerivative q (hCoordinate hz)
  have hD := hG.hasMFDerivAt.comp 0 hOld
  have hEq : (mfderiv Iₛ Iₛ g (oldPath 0 q)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (oldVelocity q)) =
      ((1 : ℝ →L[ℝ] ℝ).smulRight Φ) := by
    apply ContinuousLinearMap.ext
    intro r
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul,Φ]
  have hFlow : HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ g (oldPath t q)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight Φ) := by
    simpa only [Function.comp_def,hEq] using hD
  obtain ⟨_,hRead⟩ := ordinaryMeasured_markedTail_zeroFrame_readback W s c node ε hε hDomains
  refine ⟨hFlow,(hRead z hz Φ).trans ?_⟩
  rw [← hCentre hz]

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_source

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedDiscArm_stateVariation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.ordinaryMeasured_markedDiscArm_stateVariation
