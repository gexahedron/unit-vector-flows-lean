module

public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAllSiteGeometryCore
public import JainFirst.Unconditional.ContinuationBubbles.CylindricalBubbleAttachmentInterior
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestCylindricalPackedInteriorDiscGeometry
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingLabels
import all JainFirst.StripCompactnessRescaling

/-! Exact native callers for the actual moving central slice and the
literal signed escaping slices. Geometry is read from existing original
graph/brane theorems, without a new target or gauge. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness EquationPassage ContinuationCentralEquationPassage ContinuationRemovable
  ContinuationCentralSmallEnergy JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10700000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 850000

local notation "R2" => (ℝ × ℝ)
local notation "LInv" => Complex.equivRealProdCLM.symm

section RetainedCylinder

open Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a Uref Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)
  {forward : Bool}

local notation "RD" => RemainingDart edge
local notation "Target" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p s b
local notation "Lret" => NativeCylindricalSelectedComparison.movingLowerTrack G edge hRef upper hUpper WB a forward
local notation "Uret" => (NativeInterface.V2.BraneData.support (upperBrane edge hR s))
local notation "Bret" => NativeCylindricalSelectedComparison.cylindricalCompactPerturbationRegion edge WB
local notation "CylFamily" => Family G φ edge hRef upper hUpper hR WB s a Aret forward

local notation "L" => Complex.equivRealProdCLM
local notation "IR" => 𝓘(ℝ,R2)
local notation "Iret" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "Ig" => ModelWithCorners.prod IR Iret
local notation "Gmove" => (physicalGraphGauge (F := RD) WB forward)
local notation "Gfixed" => (Diffeomorph.refl Ig (R2 × Target) ∞)
local notation "Ω" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "hΩ" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))
local notation "hω" => (hΩ).isNondegenerate
local notation "Y" => ((ℂ × (Vec3 × Vec3)) × (RD → Vec3))
local notation "e" => (cobordismFixedBoundary_fullAmbientInclusion RD)
local notation "eG" => (Prod.map (id : R2 → R2) (e : Target → Y))
local notation "Lout" =>
  (cobordismFixedBoundaryLower (WB).outgoingProfile
    (compactSupport edge (originalMovedLower G hRef upper hUpper a)))

/-- The selected central site has the original tapered graph, with
closed actual moving-to-fixed traces. Its frozen disc completion is
the native moving lower or static upper closure. -/
theorem retained_cylindrical_central_all_site_geometry
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    (σ : ℕ → ℕ) (q : R2) :
    Nonempty (CylindricalBubbleAllSiteGeometry u σ (fun _ ↦ 0) (K.family.data c)
      q Bret (Lret (stripParameter q.1)) Uret) := by
  let Hd := originalHeightData hRef upper hUpper a (∅,false)
  let Lo := lowerBrane G φ edge Hd (contDiff_cylindricalTestProfile (WB).H ((WB).C+1))
  let Hi := upperBrane edge hR s
  let _ : Lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Hi.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold Lo.model ∞ Lo.carrier := lowerBrane_isManifold G φ edge Hd _
  let _ : IsManifold Hi.model ∞ Hi.carrier := upperBrane_isManifold edge hR s
  have hLo : (hω).IsLagrangianEmbedding Lo.model Lo.embedding := lowerBrane_isLagrangian G φ edge Hd _
  have hHi : (hω).IsLagrangianEmbedding Hi.model Hi.embedding := upperBrane_isLagrangian edge hR s
  have hCL : IsClosed (range Lo.embedding) :=
    (lowerBrane_isProperMap G φ edge Hd (contDiff_cylindricalTestProfile (WB).H ((WB).C+1))).isClosedMap.isClosed_range
  have hCH : IsClosed (range Hi.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRL : range Lo.embedding = Lout := by
    rw [show range Lo.embedding = Lo.support from rfl,lowerBrane_support]
    erw [← originalMovedLower_eq_finalLower G hRef upper hUpper a (∅,false)]
    rfl
  have hRH : range Hi.embedding = Uret := rfl
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf := retained_cylindrical_neck_confined hQ W s p b K c u σ (fun _ ↦ 0)
  have hGraph := retained_cylindrical_central_bubble_graph_input hQ W s p b K c u σ (isCompact_closedBall q 1)
  refine ⟨{ gauge := Gmove
            first := physicalGraphGauge_first WB forward
            horizontal := gaugedGraphACS_horizontal WB forward hω (K.family.data c)
            vertical := gaugedGraphACS_vertical_tame WB forward hω (K.family.data c)
            compact := hK
            confined := hConf
            graph := hGraph.1
            read := physicalAmbientReadback (F := RD) WB forward
            smoothRead := (physicalAmbientReadback_smooth (F := RD) WB forward).of_le (by simp)
            physicalRead := Eventually.of_forall fun n z hz ↦
              retained_cylindrical_central_graph_ambient_readback hQ W s p b K c u σ n hz.1
            lowerBrane := Lo
            upperBrane := Hi
            lowerLag := hLo
            upperLag := hHi
            lowerClosed := hCL
            upperClosed := hCH
            trace := ?_
            finish := ?_
            frozen := ?_ }⟩
  · exact Eventually.of_forall fun n z _ ↦
      ⟨fun hz ↦ hRL.symm ▸ hGraph.2.1 n z hz,fun hz ↦ hRH.symm ▸ hGraph.2.2 n z hz⟩
  · intro top Γ
    rw [ContinuousLinearEquiv.apply_symm_apply,hRL,hRH]
    exact retained_cylindrical_central_selected_disc_closure hQ W s p b K c q top (Γ := Γ)
  · intro top hq x hx
    have H := congrArg Prod.snd ((Gmove).apply_symm_apply (q,x))
    change (Gmove (q,((Gmove).symm (q,x)).2)).2 = x at H
    cases top
    · simp only [Bool.false_eq_true,ite_false,hRL]
      apply (physicalGraphGauge_lower_membership WB forward
        (compactSupport edge (originalMovedLower G hRef upper hUpper a)) hq _).1
      rwa [H]
    · simp only [ite_true,hRH]
      rw [physicalGraphGauge_upper_value WB forward hq] at H
      rwa [H]

/-- At each signed escaping site the untapered identity graph gives
the literal autonomous collar, not the central moving traces. -/
theorem retained_cylindrical_signed_all_site_geometry
    (K : CylFamily) (c : HilbertParameters)
    {i : HamiltonianChord Aret (Lret chordFinish) Uret}
    {o : HamiltonianChord Aret (Lret chordStart) Uret}
    (u : ℕ → ContinuationStrip (K.family.data c) Lret (fun _ ↦ Uret) i.val o.val)
    {σ : ℕ → ℕ} {shift : ℕ → ℝ} {positive : Bool} {δ B χ : ℝ} {Z : Finset R2} {v : ℂ → Target}
    {Qw : Set R2} {Rw : ℝ}
    (hProfile : NativeEscapingProfile Aret (Lret (if positive then chordFinish else chordStart))
      Uret Bret u σ shift positive δ B χ Z v Qw Rw)
    (q : R2) :
    Nonempty (CylindricalBubbleAllSiteGeometry u σ shift (ContinuationData.ofStripData Aret)
      q Bret (Lret (if positive then chordFinish else chordStart)) Uret) := by
  let t := if positive then chordFinish else chordStart
  let Hd := originalHeightData hRef upper hUpper a (∅,false)
  let Lo := lowerBrane G φ edge Hd (K.lower_slice_smooth t)
  let Hi := upperBrane edge hR s
  let _ : Lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Hi.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold Lo.model ∞ Lo.carrier := lowerBrane_isManifold G φ edge Hd _
  let _ : IsManifold Hi.model ∞ Hi.carrier := upperBrane_isManifold edge hR s
  have hLo : (hω).IsLagrangianEmbedding Lo.model Lo.embedding := lowerBrane_isLagrangian G φ edge Hd _
  have hHi : (hω).IsLagrangianEmbedding Hi.model Hi.embedding := upperBrane_isLagrangian edge hR s
  have hCL : IsClosed (range Lo.embedding) :=
    (lowerBrane_isProperMap G φ edge Hd (K.lower_slice_smooth t)).isClosedMap.isClosed_range
  have hCH : IsClosed (range Hi.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRL : range Lo.embedding = Lret t := (K.lower_slice_support t).symm
  have hRH : range Hi.embedding = Uret := rfl
  have hK := NativeCylindricalSelectedComparison.isCompact_cylindricalCompactPerturbationRegion edge WB
  have hConf := retained_cylindrical_neck_confined hQ W s p b K c u σ shift
  have hGraph := retained_cylindrical_escaping_bubble_graph_input hQ W s p b K c u hProfile (isCompact_closedBall q 1)
  refine ⟨{ gauge := Gfixed
            first := fun _ ↦ rfl
            horizontal := by simpa only [SmoothAlmostComplexStructure.pullback_refl] using
              physicalGraph_horizontal hω (ContinuationData.ofStripData Aret)
            vertical := by simpa only [SmoothAlmostComplexStructure.pullback_refl] using
              physicalGraph_vertical_tame hω (ContinuationData.ofStripData Aret)
            compact := hK
            confined := hConf
            graph := hGraph.1
            read := Prod.snd
            smoothRead := contDiff_snd
            physicalRead := Eventually.of_forall fun _ _ _ ↦ rfl
            lowerBrane := Lo
            upperBrane := Hi
            lowerLag := hLo
            upperLag := hHi
            lowerClosed := hCL
            upperClosed := hCH
            trace := ?_
            finish := ?_
            frozen := ?_ }⟩
  · filter_upwards [hGraph.2] with n hn z hz
    rw [hRL,hRH]
    exact hn z hz
  · intro top Γ
    rw [ContinuousLinearEquiv.apply_symm_apply,hRL,hRH]
    exact retained_cylindrical_signed_selected_disc_closure hQ W s p b K positive q top (Γ := Γ)
  · intro top _ x hx
    rw [hRL,hRH]
    exact hx

end RetainedCylinder

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_all_site_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_central_all_site_geometry

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_signed_all_site_geometry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.retained_cylindrical_signed_all_site_geometry
