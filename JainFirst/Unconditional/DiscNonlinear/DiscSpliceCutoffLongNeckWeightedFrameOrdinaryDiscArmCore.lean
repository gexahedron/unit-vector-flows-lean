module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmTraceOfSource
public import JainFirst.Unconditional.CylindricalRegularity.Conjugacy.CompactJets
import all JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckWeightedFrameOrdinaryDiscArmPhysicalSpatialGerm

/-! The supported smooth original disc arm lands in both actual moving
strip traces and the literal raw strip core. Choose the original marked
coordinate only once. Its boundary and physical readback feed the fixed
trace consumer and the same old tube's spatial germ. The auxiliary
cutoff is not identified with the splice cutoff here. No completed arm
operator or uniform estimate is constructed. -/

@[expose] public noncomputable section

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

/-- The exact source readbacks are retained with the smooth-core output.
The one old automorphism chosen here supplies the circle and centre for
the fixed trace consumer and the very same old tube's smooth germ. -/
theorem exists_ordinaryMeasured_markedDiscArm_smooth_core_with_source
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hQuot : (Quotient.mk _ old : DiscModuli J₀ 1 c.2.2.1.val) = c.2.2.2.val)
    (hMark : (old.mark 0 : ℂ) = 1)
    (hDomains : W.PhysicalDomains) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε),
      let Q := W.ordinaryMeasured s c node ε hε
      let q := ordinaryMarkedDiscArmSource s c f node ε
      (ContDiffOn ℝ ∞ q Floer.closedStrip ∧ MapsTo q Floer.closedStrip Floer.closedDisc ∧
        (∀ x : ℝ, q (x,sideTime side) ∈ discBoundary) ∧
        (∀ x : ℝ, q (x,if side then 0 else 1) = 1) ∧
        EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2 (old.map.val (q z)))
          (stripMap (Q.map 0)) Floer.closedStrip) ∧
      ∀ (κ : Point → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ →
        Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 4} →
      ∀ (v : Vdisc) (ξ : ℂ → Fibre), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
        (∀ w ∈ discBoundary, ξ w ∈ planesD w) →
        (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD]
          surfaceJet compactDiscNorm Floer.closedDisc ξ →
        let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
        let u := fun z : Point ↦ κ z • Q.frame 0 z (Φ z)
        ∃ b : FaceConformalW1p side node ε δ Q.native.chart.planes,
          ContDiffOn ℝ ∞ u Floer.closedStrip ∧ HasCompactSupport u ∧
          (∀ x, u (x,0) ∈ Q.native.chart.planes false x ∧
            u (x,1) ∈ Q.native.chart.planes true x) ∧
          ((Q.sourceEquiv.symm b).val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
            stripJet δ u ∧
          (Q.sourceEquiv.symm b).val ∈ stripCore δ Q.native.chart.planes 4 ∧
          EqOn (Q.readValue b) u Floer.closedStrip ∧
          ∀ z : Point, 1 / 4 ≤ |z.1 - node| → u z = 0 := by
  obtain ⟨f,hSource⟩ :=
    exists_ordinaryMeasured_markedDiscArm_source W s c old hQuot hMark
  refine ⟨f,?_⟩
  intro node ε hε
  dsimp only
  refine ⟨hSource node ε hε,?_⟩
  intro κ hκ hκc hκS v ξ hξ hξPlane hξJet
  let q := ordinaryMarkedDiscArmSource s c f node ε
  let Q := W.ordinaryMeasured s c node ε hε
  let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
  let u₀ : Point → Fibre := fun z ↦ Q.frame 0 z (Φ z)
  let u : Point → Fibre := fun z ↦ κ z • u₀ z
  let l := ordinaryMeasuredMarkedTailAmbientReadback W s c node ε hε
  obtain ⟨hqSm,hq,hqEdge,_,hOld⟩ := hSource node ε hε
  have hCentre : EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2
      (S.map 0 (q z))) (stripMap (Q.map 0)) Floer.closedStrip := fun z hz ↦ by
    change chordFlow (P.data s) (sideTime side) z.2 (S.map 0 (q z)) =
      stripMap (Q.map 0) z
    rw [S.map_zero]
    exact hOld hz
  obtain ⟨A,hA,hPhys⟩ := exists_ordinaryDiscArm_physical_oldTube_ambientFrame
    W s c old S f node ε hε hGeom hDomains hqSm hq hCentre
  have hAEq := hPhys ξ v hξ hξJet
  obtain ⟨hl,hFrame⟩ := ordinaryMeasured_markedTail_zeroFrame_readback W s c node ε hε hDomains
  have hu₀ : ContDiffOn ℝ ∞ u₀ Floer.closedStrip := by
    refine (hl.clm_apply (hA.clm_apply (hξ.comp hqSm hq))).congr fun z hz ↦ ?_
    exact (hFrame z hz (Φ z)).trans (congrArg (l z) (hAEq hz)).symm
  have hu : ContDiffOn ℝ ∞ u Floer.closedStrip := hκ.contDiffOn.smul hu₀
  have huc : HasCompactSupport u := hκc.smul_right
  have hTrace (b : Bool) (x : ℝ) : u (x,sideTime b) ∈ Q.native.chart.planes b x :=
    ((ordinaryMeasured_markedDiscArm_actual_traces_of_source W s c old S f node ε hε
      hGeom hqEdge hOld ξ hξPlane).2 κ hκS).2 b x
  have hTrace' (x : ℝ) :
      u (x,0) ∈ Q.native.chart.planes false x ∧ u (x,1) ∈ Q.native.chart.planes true x :=
    ⟨by simpa only [sideTime, Bool.false_eq_true, ↓reduceIte] using hTrace false x,
      by simpa only [sideTime, ↓reduceIte] using hTrace true x⟩
  obtain ⟨b₀,hJet,hCore⟩ :=
    mem_stripW1p_of_hasCompactSupport δ Q.native.chart.planes hu huc hTrace'
  let b := Q.sourceEquiv b₀
  have hback : Q.sourceEquiv.symm b = b₀ := Q.sourceEquiv.symm_apply_apply b₀
  refine ⟨b,hu,huc,hTrace',?_,?_,?_,?_⟩
  · rw [hback]
    exact hJet
  · rw [hback]
    exact hCore
  · intro z hz
    change Q.native.tube.fullBoundedValue (Q.sourceEquiv.symm b) z = u z
    rw [hback]
    exact Q.native.tube.fullBoundedValue_smooth u b₀ hu hJet hz
  · intro z hz
    have hzero : κ z = 0 := by
      by_contra hn
      have hlt : ‖sideCoordinate side node z‖ < 1 / 4 := hκS hn
      exact (not_lt_of_ge (hz.trans (abs_longitudinal_le_norm_sideCoordinate side node z))) hlt
    change κ z • u₀ z = 0
    rw [hzero,zero_smul]

/-- The cutoff of the exact old disc tangent, read in the actual Q-zero
frame, produces a literal raw strip-core jet for a represented variation
in the actual old disc source. The attaching trace is proved
using the old physical tangent and the identity time map; the other trace
and the infinite tails vanish by the auxiliary cutoff. -/
theorem exists_ordinaryMeasured_markedDiscArm_smooth_core
    (hGeom : GraphDiscPhysicalGeometry Bside (ordinaryMarkedDiscArmCastSupport hSupportOrd S))
    (hQuot : (Quotient.mk _ old : DiscModuli J₀ 1 c.2.2.1.val) = c.2.2.2.val)
    (hMark : (old.mark 0 : ℂ) = 1)
    (hDomains : W.PhysicalDomains) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε),
      let Q := W.ordinaryMeasured s c node ε hε
      ∀ (κ : Point → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ →
        Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 4} →
      ∀ (v : Vdisc) (ξ : ℂ → Fibre), ContDiffOn ℝ ∞ ξ Floer.closedDisc →
        (∀ w ∈ discBoundary, ξ w ∈ planesD w) →
        (v.val : ℂ → Fibre × Fibre × Fibre) =ᵐ[μD]
          surfaceJet compactDiscNorm Floer.closedDisc ξ →
        let Φ := ordinaryMarkedDiscArmPhysicalOldTangent s c old S f node ε ξ
        let u := fun z : Point ↦ κ z • Q.frame 0 z (Φ z)
        ∃ b : FaceConformalW1p side node ε δ Q.native.chart.planes,
          ContDiffOn ℝ ∞ u Floer.closedStrip ∧ HasCompactSupport u ∧
          (∀ x, u (x,0) ∈ Q.native.chart.planes false x ∧
            u (x,1) ∈ Q.native.chart.planes true x) ∧
          ((Q.sourceEquiv.symm b).val : Point → Fibre × Fibre × Fibre) =ᵐ[μ]
            stripJet δ u ∧
          (Q.sourceEquiv.symm b).val ∈ stripCore δ Q.native.chart.planes 4 ∧
          EqOn (Q.readValue b) u Floer.closedStrip ∧
          ∀ z : Point, 1 / 4 ≤ |z.1 - node| → u z = 0 := by
  obtain ⟨f,h⟩ := exists_ordinaryMeasured_markedDiscArm_smooth_core_with_source W s c old S
    hGeom hQuot hMark hDomains
  exact ⟨f,fun node ε hε ↦ (h node ε hε).2⟩

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_smooth_core_with_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_smooth_core_with_source

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_smooth_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMeasured_markedDiscArm_smooth_core
