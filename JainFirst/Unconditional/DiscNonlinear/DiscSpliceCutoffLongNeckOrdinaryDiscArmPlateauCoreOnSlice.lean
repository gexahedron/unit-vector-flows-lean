module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreExtension
public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckOrdinaryDiscArmPlateauCoreLinearWithSource
public import JainFirst.Unconditional.DiscRightInverse.DiscChart
public import JainFirst.Unconditional.DiscRightInverse.Brane

/-! A fixed-scale bounded plateau arm on the literal marked normalization
slice of the old disc chart. The same choice supplies source smoothness,
trace, the old centre, and all raw core jets. Restriction is by the
normalization kernel's actual subtype inclusion, not by assuming any
smooth-density statement in this kernel. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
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
set_option maxHeartbeats 2300000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "μD" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "μ" => ((volume : Measure Point).restrict Floer.openStrip)
local notation "discJet" => surfaceJet compactDiscNorm Floer.closedDisc

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3}
  {εL : ℝ} {F : TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
  {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "J₀" => potentialProductStructure D

variable (W : RetainedJointOriginalDiscW P δ) (s : Finset E)
  (c : RetainedOrdinaryDiscCarrier P s)

local notation "side" => c.2.1
local notation "Bside" =>
  (if c.2.1 then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex)

omit [DecidableEq E] in
/-- Recover the physical geometry of the same section after changing
only its support index to the embedding range. -/
private theorem ordinaryDiscArmPhysical_of_endpointGeometry
    {planes : ℂ → Submodule ℝ Fibre} {L : Set Pt} {centre : ℂ → Pt}
    {B : BraneData Iₛ Pt} (hL : L = B.support)
    (S₀ : GraphDiscSection (p := 4) planes J₀ centre L)
    (hGeom : GraphDiscEndpointGeometry B S₀) :
    GraphDiscPhysicalGeometry B (ordinaryMarkedDiscArmCastSupport hL S₀) := by
  subst L
  change GraphDiscPhysicalGeometry B S₀
  exact hGeom.toPhysicalGeometry

/-- The original same-f compact value reader. Its premise is a.e. equality
of the underlying real L⁴ jet to the actual compact-disc jet. -/
abbrev ordinaryMarkedDiscArmPlateauValueReaderSpec
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {planes : ℂ → Submodule ℝ Y}
    (R : RealCompactDiscW1p (p := 4) planes →L[ℝ] C(Floer.closedDisc,Y)) : Prop :=
  ∀ (ξ : ℂ → Y) (v : RealCompactDiscW1p (p := 4) planes),
    ContDiffOn ℝ ∞ ξ Floer.closedDisc →
    @Filter.EventuallyEq ℂ (Y × Y × Y) (MeasureTheory.ae μD)
      (fun z : ℂ ↦ (v.val : Lp (Y × Y × Y) 4 μD) z)
      (NativeInterface.V2.surfaceJet compactDiscNorm Floer.closedDisc ξ) →
    ∀ w : Floer.closedDisc, R v w = ξ w

section OrdinaryMarkedDiscArmRawReadback

variable (old : MarkedDisc (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
    (potentialProductStructure (Dart E)) 1 c.2.2.1.val)
  {planesD : ℂ → Submodule ℝ (Dart E → EuclideanSpace ℝ (Fin 2))}
  (S₀ : GraphDiscSection (p := 4) planesD (potentialProductStructure (Dart E))
    old.map.val.toFun (sideBrane G.vertexConstraint (edgeStage s) c.2.1))

/-- The original smooth-generator jet readback for a held-scale plateau arm,
with the input value and the raw strip state already typed. -/
abbrev ordinaryMarkedDiscArmPlateauGeneratorRawReadback
    (f : DiscAutomorphism) (node ε : ℝ) (hε : 0 < ε)
    (R : RealCompactDiscW1p (p := 4) planesD →L[ℝ] C(Floer.closedDisc,Fibre))
    (hq : MapsTo (ordinaryMarkedDiscArmSource s c f node ε)
      Floer.closedStrip Floer.closedDisc)
    (κ : Point → ℝ) (v : RealCompactDiscW1p (p := 4) planesD)
    (raw : StripW1p δ (W.ordinaryMeasured s c node ε hε).native.chart.planes 4) : Prop :=
  let u : Point → Fibre :=
    ordinaryMarkedDiscArmCoreValue W s c old (planesD := planesD) S₀ f node ε hε R hq κ v
  ContDiffOn ℝ ∞ u Floer.closedStrip ∧
    (raw.val : Point → Fibre × Fibre × Fibre) =ᵐ[μ] stripJet δ u ∧
    raw.val ∈ stripCore δ (W.ordinaryMeasured s c node ε hε).native.chart.planes 4

end OrdinaryMarkedDiscArmRawReadback

variable (d : DiscFaceChart
  (L := sideBrane G.vertexConstraint (edgeStage s) c.2.1)
  (μL := ordinaryFaceMaslov G φ s c.2.1)
  (p₀ := sideChordPoint c.1 c.2.1)
  (faceBrane G φ s c.2.1) (potentialProductStructure (Dart E))
  (c.2.2 : OrdinaryFaceFibre G φ P s c.1 c.2.1) (4 : ℝ≥0∞))

local notation "S" => d.marked.toGraphDiscSection
local notation "Vdisc" => RealCompactDiscW1p (p := 4) d.planes
local notation "CoreD" => ordinaryDiscArmSmoothGenerators d.planes

/-- The old disc-arm map at a held scale, on the original marked slice
used by the old disc operator and evaluation. Its measured output is the
same fixed raw extension in the actual `Q.sourceEquiv` coordinates.
The resulting estimate is only for the auxiliary plateau cutoff. -/
theorem exists_ordinaryMarkedDiscArm_plateau_extension_on_old_slice
    (_hDomains : W.PhysicalDomains) :
    ∃ f : DiscAutomorphism, ∀ (node ε : ℝ) (hε : 0 < ε),
      let Q₀ := W.ordinaryMeasured s c node ε hε
      let q := ordinaryMarkedDiscArmSource s c f node ε
      ∃ hq : MapsTo q Floer.closedStrip Floer.closedDisc,
        ContDiffOn ℝ ∞ q Floer.closedStrip ∧
        (∀ x : ℝ, q (x,sideTime side) ∈ discBoundary) ∧
        (∀ x : ℝ, q (x,if side then 0 else 1) = 1) ∧
        EqOn (fun z : Point ↦ chordFlow (P.data s) (sideTime side) z.2 (d.disc.map.val (q z)))
          (stripMap (Q₀.map 0)) Floer.closedStrip ∧
        ∀ (κ : Point → ℝ), ContDiff ℝ ∞ κ → HasCompactSupport κ →
          Function.support κ ⊆ {z | ‖sideCoordinate side node z‖ < 1 / 8} →
          ∃ (R : Vdisc →L[ℝ] C(Floer.closedDisc,Fibre))
            (C : ℝ) (L₀ : Vdisc →L[ℝ] StripW1p δ Q₀.native.chart.planes 4)
            (Lε : Vdisc →L[ℝ] FaceConformalW1p side node ε δ Q₀.native.chart.planes)
            (UD : d.source →L[ℝ] FaceConformalW1p side node ε δ Q₀.native.chart.planes),
            ordinaryMarkedDiscArmPlateauValueReaderSpec (planes := d.planes) R ∧
            0 ≤ C ∧ ‖L₀‖ ≤ C ∧ ‖Lε‖ ≤ ‖Q₀.sourceEquiv.toContinuousLinearMap‖ * C ∧
            UD = Lε.comp d.marked.normalization.slice.ker.subtypeL ∧
            ‖UD‖ ≤ ‖Q₀.sourceEquiv.toContinuousLinearMap‖ * C ∧
            (∀ v : d.source, Q₀.sourceEquiv.symm (UD v) = L₀ v.val) ∧
            ∀ v : d.source, v.val ∈ CoreD →
              ordinaryMarkedDiscArmPlateauGeneratorRawReadback W s c d.disc
                (planesD := d.planes) S f node ε hε R hq κ v.val (Q₀.sourceEquiv.symm (UD v)) := by
  have hMark : (d.disc.mark 0 : ℂ) = 1 := congrArg Subtype.val d.mark
  have hBrane (upper : Bool) : faceBrane G φ s upper =
      (if upper then nativeStageBrane s else graphBranes G φ Floer.V2.Label.vertex) := by
    cases upper <;> rfl
  have hEndGeom : GraphDiscEndpointGeometry Bside S := by
    rw [← hBrane side]
    exact d.geometry
  have hGeom : GraphDiscPhysicalGeometry Bside
      (ordinaryMarkedDiscArmCastSupport
        (ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side) S) :=
    ordinaryDiscArmPhysical_of_endpointGeometry
      (ordinaryMarkedDiscArm_originalSupport (G := G) (φ := φ) s side) S hEndGeom
  obtain ⟨f,hf⟩ := exists_ordinaryMarkedDiscArm_plateau_core_linear_with_source W s c d.disc S
    hGeom d.quotient hMark _hDomains
  refine ⟨f,?_⟩
  intro node ε hε
  dsimp only
  let Q₀ := W.ordinaryMeasured s c node ε hε
  obtain ⟨hq,hqSm,hqEdge,hqOpp,hOld,hCore⟩ := hf node ε hε
  refine ⟨hq,hqSm,hqEdge,hqOpp,hOld,?_⟩
  intro κ hκ hκc hκCore
  obtain ⟨R,U,hR,hout⟩ := hCore κ hκ hκc hκCore
  let u (v : Vdisc) := ordinaryMarkedDiscArmCoreValue W s c d.disc S f node ε hε R hq κ v
  have hU (v : CoreD) :
      ((U v).val : Point → Fibre × Fibre × Fibre) =ᵐ[μ] stripJet δ (u v.val) :=
    (hout v).2.1
  obtain ⟨C,L₀,Lε,hC,hRaw,hMeas,hBack,hAgree,_⟩ :=
    exists_ordinaryMarkedDiscArm_plateau_core_extension_of_source W s c d.disc S f node ε hε
      hGeom _hDomains hqSm hq hOld κ hκ hκc hκCore R hR U hU
  let ι : d.source →L[ℝ] Vdisc := d.marked.normalization.slice.ker.subtypeL
  let UD := Lε.comp ι
  have hNormι : ‖ι‖ ≤ 1 := Submodule.norm_subtypeL_le d.marked.normalization.slice.ker
  have hNormUD : ‖UD‖ ≤ ‖Q₀.sourceEquiv.toContinuousLinearMap‖ * C := by
    calc
      ‖UD‖ ≤ ‖Lε‖ * ‖ι‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖Lε‖ * 1 := mul_le_mul_of_nonneg_left hNormι (ContinuousLinearMap.opNorm_nonneg _)
      _ = ‖Lε‖ := mul_one _
      _ ≤ _ := hMeas
  have hRead (v : d.source) : Q₀.sourceEquiv.symm (UD v) = L₀ v.val :=
    hBack v.val
  refine ⟨R,C,L₀,Lε,UD,hR,hC,hRaw,hMeas,rfl,hNormUD,hRead,?_⟩
  intro v hv
  let v₀ : CoreD := ⟨v.val,hv⟩
  have hEq : Q₀.sourceEquiv.symm (UD v) = U v₀ :=
    (hRead v).trans (hAgree v₀)
  rw [hEq]
  exact hout v₀

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_extension_on_old_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_ordinaryMarkedDiscArm_plateau_extension_on_old_slice
