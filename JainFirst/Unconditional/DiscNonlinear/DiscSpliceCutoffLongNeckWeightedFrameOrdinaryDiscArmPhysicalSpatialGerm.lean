module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmTubeProducer
public import JainFirst.Floer.GraphDiscPhysicalGeometry

/-! The verified old disc-tube derivative is read through the actual old
inverse frame. Only the support index is transported from the ordinary side
label to its native brane support; the original section, state family, frame,
marked representative, flow and current Q are unchanged. The existing
endpoint geometry projects to exactly this physical certificate, with no
new analytic hypothesis. This is a held-scale smooth-core result. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open Floer Floer.V4 NativeInterface.V2 NativeDiscFacePreglue
open _root_.JainFirst.Pairwise _root_.JainFirst.Pairwise.TrineAmbient
open JainFirst.Analysis OrdinaryStage SelectedWeight TrineFace
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000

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
local notation "ι" => sphereProductInclusion D
local notation "dι" => (mfderiv Iₛ 𝓘(ℝ, Ambient) ι)
local notation "J₀" => potentialProductStructure D
local notation "hω" => (sphereProductForm_isSymplectic D).isNondegenerate

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)

local notation "side" => c.2.1
local notation "a" => c.2.2
local notation "Bside" => (if side then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex)

/-- The literal ordinary disc support, expressed by its original native
brane embedding. The equality changes a type index, not a section. -/
theorem ordinaryMarkedDiscArm_originalSupport (upper : Bool) :
    sideBrane G.vertexConstraint (edgeStage s) upper =
      (if upper then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex).support := by
  cases upper
  · exact (graphBranes_support G φ Floer.V2.Label.vertex).symm
  · exact (nativeStageBrane_support s).symm

variable (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))

local notation "Vdisc" => RealCompactDiscW1p (p := 4) planesD
local notation "μdisc" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jetDisc" => surfaceJet compactDiscNorm Floer.closedDisc

/-- Re-index the exact old section along a proved support equality.
The equality motive changes only the support parameter. -/
def ordinaryMarkedDiscArmCastSupport {support support' : Set Pt} {centre : ℂ → Pt}
    (hSupport : support = support')
    (d : GraphDiscSection (p := 4) planesD J₀ centre support) :
    GraphDiscSection (p := 4) planesD J₀ centre support' :=
  Eq.ndrec (motive := fun L : Set Pt ↦ GraphDiscSection (p := 4) planesD J₀ centre L) d hSupport

omit [DecidableEq E] in
/-- Transport `state_variation` back to the exact old section. Its support
parameter is the only dependent data changed by the equality eliminator. -/
private theorem discArm_stateVariation_of_supportEq
    {B : BraneData Iₛ Pt} {support : Set Pt} {centre : ℂ → Pt}
    (hSupport : support = B.support)
    (d : GraphDiscSection (p := 4) planesD J₀ centre support)
    (hGeom : GraphDiscPhysicalGeometry B (ordinaryMarkedDiscArmCastSupport hSupport d))
    (ξ : ℂ → Fibre) (v : Vdisc) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedDisc)
    (hJet : (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μdisc] jetDisc ξ)
    {z : ℂ} (hz : z ∈ Floer.closedDisc) :
    HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ d.map (t • v) z) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((d.frame 0 z).symm (ξ z))) := by
  subst support
  change GraphDiscPhysicalGeometry B d at hGeom
  have h := hGeom.state_variation 0 d.zero_core ξ v hξ hJet z hz
  exact h.congr_of_eventuallyEq_abuse (Filter.Eventually.of_forall fun t : ℝ ↦
    congrArg (fun u : Vdisc ↦ d.map u z) (zero_add (t • v)).symm)

local notation "hSupportOrd" => ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side

variable (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)

local notation "qD" => ordinaryMarkedDiscArmSource s c f node ε
local notation "Q" => W.ordinaryMeasured s c node ε hε
local notation "g" => chordFlow (P.data s) (sideTime side)

/-- The literal old zero-frame inverse, pushed by the actual attachment
flow at the held physical strip point. -/
def ordinaryMarkedDiscArmPhysicalOldTangent (ξ : ℂ → Fibre) (z : Point) : Fibre :=
  mfderiv Iₛ Iₛ (g z.2) (S.map 0 (qD z)) ((S.frame 0 (qD z)).symm (ξ (qD z)))

/-- One smooth ambient vertical frame is produced from the precise old
tube, before choosing a smooth represented variation of the old state.
Every output column is identified via the same actual state path. -/
private theorem exists_ordinaryDiscArm_physical_oldTube_ambientFrame
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hDomains : W.PhysicalDomains)
    (hqSm : ContDiffOn ℝ ∞ qD Floer.closedStrip)
    (hq : MapsTo qD Floer.closedStrip Floer.closedDisc)
    (hCentre : EqOn (fun z : Point ↦ g z.2 (S.map 0 (qD z)))
      (stripMap ((Q).map 0)) Floer.closedStrip) :
    ∃ A : Point → Fibre →L[ℝ] Ambient,
      ContDiffOn ℝ ∞ A Floer.closedStrip ∧
      ∀ (ξ : ℂ → Fibre) (v : Vdisc), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
        (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μdisc] jetDisc ξ →
        EqOn (fun z ↦ A z (ξ (qD z)))
          (fun z ↦ dι (stripMap ((Q).map 0) z)
            (ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ z)) Floer.closedStrip := by
  obtain ⟨A,hA,hTubeDer⟩ := exists_ordinaryMarkedDiscArm_oldTube_stateDerivative
    s c old S f node ε hqSm hq
  refine ⟨A,hA,?_⟩
  intro ξ v hξ hJet z hz
  let w : Floer.closedDisc := ⟨qD z,hq hz⟩
  let x : Fibre := ξ w
  let Φ : Fibre := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ z
  let xPath : ℝ → ℂ → Pt := fun t ↦ S.map (t • v)
  let xVel (y : ℂ) : Fibre := (S.frame 0 y).symm (ξ y)
  have hPath0 : xPath 0 = S.map 0 := by simp [xPath]
  have hPathCentre : EqOn (fun z : Point ↦ g z.2 (xPath 0 (qD z)))
      (stripMap ((Q).map 0)) Floer.closedStrip := fun z hz ↦ by
    change g z.2 (xPath 0 (qD z)) = stripMap ((Q).map 0) z
    rw [hPath0]
    exact hCentre hz
  have hOldDer : ∀ y ∈ Floer.closedDisc,
      HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ xPath t y) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight (xVel y)) := by
    intro y hy
    exact discArm_stateVariation_of_supportEq hSupportOrd S hGeom ξ v hξ hJet hy
  obtain ⟨hFlow,-⟩ := ordinaryMeasured_markedDiscArm_stateVariation W s c node ε hε hDomains
    f xPath xVel hq hPathCentre hOldDer hz
  have hFlowAtPathBase : HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ g z.2 (xPath t w)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv Iₛ Iₛ (g z.2) (xPath 0 w) (xVel w))) := hFlow
  have hFlow' : HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ g z.2 (xPath t w)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight Φ) :=
    hFlowAtPathBase.congr_mfderiv
      (congrArg (fun y : Pt ↦ (1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv Iₛ Iₛ (g z.2) y (xVel w))) (congrFun hPath0 w))
  have hInc : MDifferentiableAt Iₛ 𝓘(ℝ, Ambient) ι (g z.2 (xPath 0 w)) :=
    (sphereProductInclusion_contMDiff D).mdifferentiableAt (by simp)
  let L : Fibre →L[ℝ] Ambient := dι (g z.2 (xPath 0 w))
  let j : ℝ →L[ℝ] Fibre := (1 : ℝ →L[ℝ] ℝ).smulRight Φ
  have hOldAmb : HasFDerivAt (fun t : ℝ ↦ ι (g z.2 (xPath t w))) (L.comp j) 0 :=
    (hInc.hasMFDerivAt.comp 0 hFlow').hasFDerivAt
  have hScalar : j (1 : ℝ) = Φ := by
    change ((1 : ℝ →L[ℝ] ℝ).smulRight Φ) (1 : ℝ) = Φ
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_apply, one_smul]
  have hOuter : (L.comp j) (1 : ℝ) = L Φ :=
    (ContinuousLinearMap.comp_apply L j (1 : ℝ)).trans
      (congrArg (fun y : Fibre ↦ L y) hScalar)
  have hFromTube := hTubeDer ξ v hξ hJet z hz
  have hDer := hFromTube.fderiv.symm.trans hOldAmb.fderiv
  have hAtOne := (congrArg (fun T : ℝ →L[ℝ] Ambient ↦ T 1) hDer).trans hOuter
  have hCentre' : g z.2 (xPath 0 w) = stripMap ((Q).map 0) z := hPathCentre hz
  have hAtOne' : A z (ξ (qD z)) = L Φ := by
    simpa only [ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, one_smul] using hAtOne
  have hEnd : L Φ = dι (stripMap ((Q).map 0) z) Φ := by
    change dι (g z.2 (xPath 0 w)) Φ = dι (stripMap ((Q).map 0) z) Φ
    exact congrArg (fun p : Pt ↦ dι p Φ) hCentre'
  change A z x = dι (stripMap ((Q).map 0) z) Φ
  exact hAtOne'.trans hEnd

/-- Same old marked section, same signed insertion and same held-scale Q:
the actual old physical tangent has a smooth ambient realization and the
existing Q reads its exact first spatial jet, including the attaching edge.
Neither the outer strip arm nor an extension to the completion is included. -/
theorem exists_ordinaryMeasured_markedDiscArm_physical_spatial_germ
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hQuot : (Quotient.mk _ old : DiscModuli J₀ 1 a.1.val) = a.2.val)
    (hMark : (old.mark 0 : ℂ) = 1)
    (hDomains : W.PhysicalDomains) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε),
      let q := ordinaryMarkedDiscArmSource s c f node ε
      let Q' := W.ordinaryMeasured s c node ε hε
      let L := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
      ∃ A : Point → Fibre →L[ℝ] Ambient, ContDiffOn ℝ ∞ A Floer.closedStrip ∧
        ∀ (ξ : ℂ → Fibre) (v : Vdisc), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
          (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μdisc] jetDisc ξ →
          let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
          let η := fun z : Point ↦ A z (ξ (q z))
          EqOn η (fun z ↦ dι (stripMap (Q'.map 0) z) (Φ z)) Floer.closedStrip ∧
          ContDiffOn ℝ ∞ η Floer.closedStrip ∧
          ContDiffOn ℝ ∞ (fun z ↦ Q'.frame 0 z (Φ z)) Floer.closedStrip ∧
          ∀ z ∈ Floer.closedStrip,
            HasFDerivWithinAt (fun p ↦ Q'.frame 0 p (Φ p))
              ((L z).comp (fderivWithin ℝ η Floer.closedStrip z) +
                (fderivWithin ℝ L Floer.closedStrip z).flip (η z)) Floer.closedStrip z := by
  obtain ⟨f,hSources⟩ := exists_ordinaryMeasured_markedDiscArm_source W s c old hQuot hMark
  refine ⟨f,fun n e he ↦ ?_⟩
  let q := ordinaryMarkedDiscArmSource s c f n e
  let Q₀ := W.ordinaryMeasured s c n e he
  let L := ordinaryMeasuredMarkedTailAmbientReadback W s c n e he
  obtain ⟨hqSm,hq,_,_,hReadOld⟩ := hSources n e he
  have hCentre : EqOn (fun z : Point ↦ g z.2 (S.map 0 (q z)))
      (stripMap (Q₀.map 0)) Floer.closedStrip := fun z hz ↦ by
    change g z.2 (S.map 0 (q z)) = stripMap (Q₀.map 0) z
    rw [S.map_zero]
    exact hReadOld hz
  obtain ⟨A,hA,hPhys⟩ := exists_ordinaryDiscArm_physical_oldTube_ambientFrame W s c old S f n e he
    hGeom hDomains hqSm hq hCentre
  refine ⟨A,hA,?_⟩
  intro ξ v hξ hJet
  let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f n e ξ
  let η : Point → Ambient := fun z ↦ A z (ξ (q z))
  have hη : ContDiffOn ℝ ∞ η Floer.closedStrip := hA.clm_apply (hξ.comp hqSm hq)
  have hPEq := hPhys ξ v hξ hJet
  obtain ⟨hL,hRead⟩ := ordinaryMeasured_markedTail_zeroFrame_readback W s c n e he hDomains
  have hValue : ContDiffOn ℝ ∞ (fun z ↦ Q₀.frame 0 z (Φ z)) Floer.closedStrip := by
    refine (hL.clm_apply hη).congr fun z hz ↦ ?_
    exact (hRead z hz (Φ z)).trans (congrArg (L z) (hPEq hz)).symm
  refine ⟨hPEq,hη,hValue,fun z hz ↦ ?_⟩
  have hGerm : η =ᶠ[𝓝[Floer.closedStrip] z] fun p ↦ dι (stripMap (Q₀.map 0) p) (Φ p) :=
    Filter.eventually_of_mem self_mem_nhdsWithin hPEq
  exact (ordinaryMeasured_markedTail_zeroFrame_readback_germ W s c n e he hDomains hz
    Φ η _ ((hη.differentiableOn (by simp) z hz).hasFDerivWithinAt) hGerm).2

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_physical_spatial_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_physical_spatial_germ
