module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryDiscFinish
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryMovingLabels
public import JainFirst.Pairwise.CobordismFixedBoundaryActualChart

/-! A boundary bubble of a selected moving cylindrical comparison belongs
to the actual physical brane frozen at the attaching point. In the lower
case the outgoing label is only the straightened graph coordinate; it
is carried back by the original tapered gauge. -/

@[expose] public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise NativeCylindricalGraph
  NativeCylindricalOriginalEnds NativeCylindricalReindex NativeCylindricalSelectedComparison
  CylindricalGraphBraneAttachment JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  ContinuationCentralSmallEnergy ContinuationRemovable

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9800000
set_option synthInstance.maxHeartbeats 600000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "I" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ,ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel RD))
local notation "R2" => (ℝ × ℝ)
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "Ig" => (ModelWithCorners.prod 𝓘(ℝ,R2) I)
local notation "form" => (NativeCylindricalEdgeFirst.edgeForm RD)
local notation "hω" => (cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD))

include φ in
/-- The exact confined rescaled graph at either physical edge of either
selected cylindrical comparison direction yields a disc for the actual
frozen structure and original native boundary at its attaching point. -/
theorem selected_moving_boundary_disc_of_graph
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)
    (s : Finset E) (axes : Dart E → Vec3) (D : ContinuationData form) (forward top : Bool)
    {K : Set M} (hK : IsCompact K) {p : R2} (hp : p.2 = if top then 1 else 0)
    {Γ : ℂ → R2 × M} (hΓ : ContMDiffOn Ic Ig ∞ Γ boundaryHalfPlane)
    (hSource : ∀ z ∈ boundaryHalfPlane, (physicalGraphGauge W forward (Γ z)).1 = p)
    (hCR : ∀ z ∈ boundaryHalfPlane,
      mfderivWithin Ic Ig Γ boundaryHalfPlane z Complex.I =
        continuationGaugedGraphACS W forward (hω).isNondegenerate D
          (Γ z) (mfderivWithin Ic Ig Γ boundaryHalfPlane z (1 : ℂ)))
    (hTrace : ∀ z, z.im = 0 → (Γ z).2 ∈ if top then (upperBrane edge hR s).support else
      cobordismFixedBoundaryLower W.outgoingProfile
        (compactSupport edge (originalMovedLower G hRef upper hUpper axes)))
    (hConf : MapsTo (fun z ↦ (physicalGraphGauge W forward (Γ z)).2) boundaryHalfPlane K)
    (hArea : IntegrableOn
      (boundaryAreaDensity form (fun z ↦ (physicalGraphGauge W forward (Γ z)).2) boundaryHalfPlane)
      boundaryHalfPlane)
    (hNC : ∃ x ∈ boundaryHalfPlane, ∃ y ∈ boundaryHalfPlane, Γ x ≠ Γ y) :
    let L := if top then (upperBrane edge hR s).support else
      movingLowerTrack G edge hRef upper hUpper W axes forward (stripParameter p.1)
    let v := fun z ↦ (physicalGraphGauge W forward (Γ z)).2
    ∃ d : HolomorphicDisc I L (D.complexStructure.freezeSmooth p),
      d.val.Nonconstant ∧ 0 < d.val.area form ∧
      (∀ z ∈ boundaryHalfPlane, d.val ((z - Complex.I) / (z + Complex.I)) = v z) ∧
      d.val.area form = ∫ z in boundaryHalfPlane, boundaryAreaDensity form v boundaryHalfPlane z ∧
      d.val 1 ∈ L ∧ MapsTo d.val (closedBall 0 1) K := by
  let g := physicalGraphGauge (F := RD) W forward
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  let P := originalHeightData hRef upper hUpper axes (∅,false)
  let Q := compactSupport edge (originalMovedLower G hRef upper hUpper axes)
  have hProj : ∀ z ∈ boundaryHalfPlane, (Γ z).1 = p := by
    intro z hz
    exact hSource z hz
  cases top
  · have hp0 : p.2 = 0 := hp
    let L := movingLowerTrack G edge hRef upper hUpper W axes forward (stripParameter p.1)
    have hSmooth : ContDiff ℝ ∞ (movingProfile W forward (stripParameter p.1)) := by
      have h₀ : ContDiff ℝ ∞ W.outgoingProfile :=
        contDiff_cylindricalTestProfile W.H (W.C + 1)
      have h₁ : ContDiff ℝ ∞ W.incomingProfile :=
        contDiff_cylindricalTestProfile W.H (-W.C - 2)
      change ContDiff ℝ ∞ (fun x ↦ W.outgoingProfile x +
        movingBoundaryClock forward (stripParameter p.1) * (W.incomingProfile x - W.outgoingProfile x))
      exact h₀.add (contDiff_const.mul (h₁.sub h₀))
    let Lo := lowerBrane G φ edge P hSmooth
    let _ : Lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
    let _ : IsManifold Lo.model ∞ Lo.carrier := lowerBrane_isManifold G φ edge P _
    have hLo : (hω).isNondegenerate.IsLagrangianEmbedding Lo.model Lo.embedding :=
      lowerBrane_isLagrangian G φ edge P _
    have hcLo : IsClosed (range Lo.embedding) :=
      (lowerBrane_isProperMap G φ edge P hSmooth).isClosedMap.isClosed_range
    have hRange : L = range Lo.embedding := by
      rw [show range Lo.embedding = Lo.support from rfl,lowerBrane_support]
      erw [← originalMovedLower_eq_finalLower G hRef upper hUpper axes (∅,false)]
      rfl
    have hTr (z : ℂ) (hz : z.im = 0) : (g (Γ z)).2 ∈ L := by
      have hZ : (Γ z).1 = p := hProj z hz.ge
      have hPair : Γ z = (p,(Γ z).2) := Prod.ext hZ rfl
      rw [show (g (Γ z)).2 = (g (p,(Γ z).2)).2 from congrArg (fun a ↦ (g a).2) hPair]
      change (physicalGraphGauge W forward (p,(Γ z).2)).2 ∈
        cobordismFixedBoundaryLower (movingProfile W forward (stripParameter p.1)) Q
      exact (physicalGraphGauge_lower_membership W forward Q hp0 (Γ z).2).2 (hTrace z hz)
    exact finite_area_boundary_bubble_of_frozen_graph g (hω).isNondegenerate (hω).isClosed
      D e.isSmoothEmbedding_toFun hLo hcLo hRange hK hΓ hSource hCR hTr hConf hArea hNC
  · have hp1 : p.2 = 1 := hp
    let Hi := upperBrane edge hR s
    let _ : Hi.model.Boundaryless := inferInstanceAs
      ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
    let _ : IsManifold Hi.model ∞ Hi.carrier := upperBrane_isManifold edge hR s
    have hHi : (hω).isNondegenerate.IsLagrangianEmbedding Hi.model Hi.embedding :=
      upperBrane_isLagrangian edge hR s
    have hcHi : IsClosed (range Hi.embedding) := (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
    have hRange : Hi.support = range Hi.embedding := rfl
    have hTr (z : ℂ) (hz : z.im = 0) : (g (Γ z)).2 ∈ Hi.support := by
      have hZ : (Γ z).1 = p := hProj z hz.ge
      have hPair : Γ z = (p,(Γ z).2) := Prod.ext hZ rfl
      rw [show (g (Γ z)).2 = (g (p,(Γ z).2)).2 from congrArg (fun a ↦ (g a).2) hPair,
        show (g (p,(Γ z).2)).2 = (Γ z).2 from physicalGraphGauge_upper_value W forward hp1 _]
      exact hTrace z hz
    exact finite_area_boundary_bubble_of_frozen_graph g (hω).isNondegenerate (hω).isClosed
      D e.isSmoothEmbedding_toFun hHi hcHi hRange hK hΓ hSource hCR hTr hConf hArea hNC

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.selected_moving_boundary_disc_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.selected_moving_boundary_disc_of_graph
