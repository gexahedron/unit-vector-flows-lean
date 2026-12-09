module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckPhysicalReaderSeam
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmCore
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Binding the genuine-Ψ seam input to the published original physical
disc core producer. The one old marked automorphism is retained before all
nodes and positive scales. No original completed lift is replaced. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Floer NativeInterface.V2 TrineFace JainFirst.Native.Gluing NativeDiscFacePreglue
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy (uniqueDiffOn_closedStrip)

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1450000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "Sq" => ChordInterval × ChordInterval

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L₀ L₁ : Set M} {A : StripData form}
  {x : HamiltonianChord A L₀ L₁} {lower upper : BraneData I M} {centre : C(Sq, M)}
  {δ : ℝ} {side : Bool} {node ε : ℝ}
  (Q : ConformalRetainedDiscSection A x lower upper centre δ side node ε)

local notation "X₀" => StripW1p δ Q.native.chart.planes 4
local notation "X" => FaceConformalW1p side node ε δ Q.native.chart.planes

/-- A represented localized reader supplies the genuine unlocalized raw
jets on the closed cut support, because κ is one on a whole neighborhood.
This says nothing about a different, previously installed lift. -/
theorem discSplice_physical_activeJets_of_localized_rep
    (cD : DiscSpliceScalarCut) (κ : Point → ℝ)
    (hPlateau : ∀ z ∈ tsupport cD.cutoff, ∀ᶠ w in 𝓝 z, κ w = 1)
    (b : X) (Ψ : Point → E)
    (hJet : ((Q.sourceEquiv.symm b).val : Point → E × E × E) =ᵐ[μ]
      stripJet δ (fun z ↦ κ z • Ψ z)) :
    ∀ᵐ z ∂μ, z ∈ tsupport cD.cutoff →
      ((Q.sourceEquiv.symm b).val : Point → E × E × E) z = stripJet δ Ψ z := by
  filter_upwards [hJet] with z hz hmem
  have hGerm : (fun w ↦ κ w • Ψ w) =ᶠ[𝓝 z] Ψ := by
    filter_upwards [hPlateau z hmem] with w hw
    simp only [hw,one_smul]
  have hD : fderivWithin ℝ (fun w ↦ κ w • Ψ w) Floer.closedStrip z =
      fderivWithin ℝ Ψ Floer.closedStrip z :=
    hGerm.fderivWithin_eq_of_nhds
  rw [hz]
  simp only [stripJet,hGerm.self_of_nhds,hD]

end JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection

open Filter Function Manifold MeasureTheory Set TauCeti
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
local notation "J₀" => potentialProductStructure D
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)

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

local notation "Vdisc" => RealCompactDiscW1p (p := 4) planesD
local notation "hSupportOrd" => ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side

/-- On the SAME marked automorphism and represented old source, the
published physical core producer supplies both smooth κΨ and the exact
active jets needed by PhysicalReaderSeam. The original UD is not selected
or changed: transport to UD(v) is conditional on its literal equality with
the returned b. A core-restriction/extension agreement may supply that
equality elsewhere; no such agreement or density is proved here. -/
theorem exists_ordinaryMeasured_physicalReader_core_binding
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hQuot : (Quotient.mk _ old : DiscModuli J₀ 1 c.2.2.1.val) = c.2.2.2.val)
    (hMark : (old.mark 0 : ℂ) = 1)
    (hDomains : W.PhysicalDomains) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε)
      (κ : Point → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ →
      Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 4} →
      ∀ (v : Vdisc) (ξ : ℂ → Fibre), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
        (∀ w ∈ discBoundary, ξ w ∈ planesD w) →
        (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD]
          surfaceJet compactDiscNorm Floer.closedDisc ξ →
      let Q := W.ordinaryMeasured s c node ε hε
      let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
      let Ψ := fun z : Point ↦ Q.frame 0 z (Φ z)
      ∃ b : FaceConformalW1p side node ε δ Q.native.chart.planes,
        ContDiffOn ℝ ∞ (fun z ↦ κ z • Ψ z) Floer.closedStrip ∧
        ((Q.sourceEquiv.symm b).val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
          stripJet δ (fun z ↦ κ z • Ψ z) ∧
        ∀ (cD : ConformalRetainedDiscSection.DiscSpliceScalarCut)
          (_hMultiply : (fun z ↦ cD.cutoff z * κ z) = cD.cutoff)
          (_hPlateau : ∀ z ∈ tsupport cD.cutoff, ∀ᶠ w in 𝓝 z, κ w = 1),
          (∀ p ∈ Floer.closedStrip,
            Q.readValue (Q.discSpliceSourceCut cD b) p = cD.cutoff p • Ψ p) ∧
          ∀ (UD : Vdisc →L[ℝ]
            FaceConformalW1p side node ε δ Q.native.chart.planes), UD v = b →
            ∀ᵐ z ∂μ, z ∈ tsupport cD.cutoff →
              ((Q.sourceEquiv.symm (UD v)).val : Point → Fibre × Fibre × Fibre) z =
                stripJet δ Ψ z := by
  obtain ⟨f,hf⟩ := exists_ordinaryMeasured_markedDiscArm_smooth_core_with_source
    W s c old S hGeom hQuot hMark hDomains
  refine ⟨f,?_⟩
  intro node ε hε κ hκ hκc hκS v ξ hξ hξPlane hξJet
  dsimp only
  let Q := W.ordinaryMeasured s c node ε hε
  let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
  let Ψ := fun z : Point ↦ Q.frame 0 z (Φ z)
  obtain ⟨b,hSmooth,_,_,hJet,_,_,_⟩ :=
    (hf node ε hε).2 κ hκ hκc hκS v ξ hξ hξPlane hξJet
  refine ⟨b,hSmooth,hJet,?_⟩
  intro cD hMultiply hPlateau
  have hActive := Q.discSplice_physical_activeJets_of_localized_rep
    cD κ hPlateau b Ψ hJet
  constructor
  · intro p hp
    exact Q.discSpliceSourceCut_readValue_of_physical_localized_core
      cD κ hMultiply hPlateau b Ψ hSmooth hActive hp
  · intro UD hLift
    rw [hLift]
    exact hActive

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSplice_physical_activeJets_of_localized_rep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.ConformalRetainedDiscSection.discSplice_physical_activeJets_of_localized_rep

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_physicalReader_core_binding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_physicalReader_core_binding

