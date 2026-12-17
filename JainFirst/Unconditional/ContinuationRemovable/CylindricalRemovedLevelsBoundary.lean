module

public import JainFirst.Unconditional.ContinuationRemovable.CylindricalLimitInput
public import JainFirst.Unconditional.ContinuationRemovable.RemovalOutcome
public import JainFirst.Unconditional.ContinuationRemovable.CompactLimitInputWindow
public import JainFirst.Unconditional.ContinuationRemovable.BoundaryFixed

/-! Local removal at either physical boundary of the exact retained
cylindrical autonomous end. Both fixed trace labels are the actual
selected branes, not reference-only or substitute endpoints. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationRemovable

open Floer Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 10000000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 700000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

section BoundaryUpdate

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ContinuationData form}

/-- The original boundary label and compact target value give the
corresponding certified germ for the smooth one-point update. -/
private theorem native_cylindrical_boundary_update_germ
    {lo hi : ℝ → Set M} {K : Set M} {v : R2 → M} {z : R2} (top : Bool)
    (hz : z.2 = if top then 1 else 0) {r : ℝ} (hr : 0 < r)
    {x : M} (hx : x ∈ if top then hi z.1 else lo z.1) (hxK : x ∈ K)
    (hSmooth : ContMDiffOn IR I ∞ (Function.update v z x) (Floer.closedStrip ∩ ball z r)) :
    NativePunctureRemovalGerm D lo hi K v z := by
  classical
  refine ⟨ball z r,Function.update v z x,isOpen_ball,mem_ball_self hr,hSmooth,?_,?_,?_,?_,?_⟩
  · intro q hq
    exact Function.update_of_ne (fun h ↦ hq.2 (mem_singleton_iff.2 h)) x v
  · intro h
    exfalso
    cases top with
    | false => exact h.1.ne' hz
    | true => exact h.2.ne hz
  · intro h
    cases top with
    | false => simpa only [Function.update_self,Bool.false_eq_true,ite_false] using hx
    | true =>
      have hz1 : z.2 = 1 := hz
      exact (zero_ne_one (h.symm.trans hz1)).elim
  · intro h
    cases top with
    | false =>
      have hz0 : z.2 = 0 := hz
      exact (zero_ne_one (hz0.symm.trans h)).elim
    | true => simpa only [Function.update_self,ite_true] using hx
  · simpa only [Function.update_self] using hxK

end BoundaryUpdate

section RetainedCylinder

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E) ) (Dart E → UnitSphere)}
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

/-- A puncture at either real edge of either signed autonomous level
has a certified removal germ for that exact selected data and labels. -/
theorem retained_cylindrical_autonomous_boundary_germ
    (K : CylFamily) (positive top : Bool) {Z : Finset R2} {v : R2 → Target}
    (hInput : NativePunctureRemovalInput (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret)
      Bret Z v)
    {z : R2} (hz : z.2 = if top then 1 else 0) :
    NativePunctureRemovalGerm (ContinuationData.ofStripData Aret)
      (fun _ ↦ Lret (if positive then chordFinish else chordStart)) (fun _ ↦ Uret)
      Bret v z := by
  let c : ChordInterval := if positive then chordFinish else chordStart
  let Hd := originalHeightData hRef upper hUpper a (∅,false)
  let Lo := lowerBrane G φ edge Hd (K.lower_slice_smooth c)
  let Hi := upperBrane edge hR s
  let hω : (NativeCylindricalEdgeFirst.edgeForm RD).IsSymplectic :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  let _ : Lo.model.Boundaryless := inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Hi.model.Boundaryless := inferInstanceAs
    ((𝓘(ℝ, (ℝ × ℝ) × ℝ)).prod (nativeStageModel (remainingActive edge s))).Boundaryless
  let _ : IsManifold Lo.model ∞ Lo.carrier := lowerBrane_isManifold G φ edge Hd _
  let _ : IsManifold Hi.model ∞ Hi.carrier := upperBrane_isManifold edge hR s
  have hLo : hω.isNondegenerate.IsLagrangianEmbedding Lo.model Lo.embedding :=
    lowerBrane_isLagrangian G φ edge Hd _
  have hHi : hω.isNondegenerate.IsLagrangianEmbedding Hi.model Hi.embedding :=
    upperBrane_isLagrangian edge hR s
  have hClosedLo : IsClosed (range Lo.embedding) :=
    (lowerBrane_isProperMap G φ edge Hd (K.lower_slice_smooth c)).isClosedMap.isClosed_range
  have hClosedHi : IsClosed (range Hi.embedding) :=
    (upperBrane_isProperMap edge hR s).isClosedMap.isClosed_range
  have hRangeLo : range Lo.embedding = Lret c := (K.lower_slice_support c).symm
  have hRangeHi : range Hi.embedding = Uret := rfl
  let e := cobordismFixedBoundary_fullAmbientInclusion RD
  obtain ⟨ρ,hW⟩ := hInput.exists_fixed_boundary_window top hz
  cases top with
  | false =>
    have hTrace q (hq : q ∈ ball z ρ \ {z}) (hqt : q.2 = z.2) : v q ∈ range Lo.embedding := by
      rw [hRangeLo]
      exact hW.true_trace_off q hq hqt
    obtain ⟨x,hx,hxK,r,hr,hSmooth⟩ :=
      fixed_boundary_remove_native_puncture hω.isNondegenerate hω.1
        (ContinuationData.ofStripData Aret) e.isSmoothEmbedding_toFun
        hLo hClosedLo hInput.target_compact false hz hW.radius_pos hW.radius_le_one
        hW.smooth_off hW.equation_inside hW.energy_inside hW.confined_off hTrace
    exact native_cylindrical_boundary_update_germ false hz hr.1 (hRangeLo ▸ hx) hxK hSmooth
  | true =>
    have hTrace q (hq : q ∈ ball z ρ \ {z}) (hqt : q.2 = z.2) : v q ∈ range Hi.embedding := by
      rw [hRangeHi]
      exact hW.true_trace_off q hq hqt
    obtain ⟨x,hx,hxK,r,hr,hSmooth⟩ :=
      fixed_boundary_remove_native_puncture hω.isNondegenerate hω.1
        (ContinuationData.ofStripData Aret) e.isSmoothEmbedding_toFun
        hHi hClosedHi hInput.target_compact true hz hW.radius_pos hW.radius_le_one
        hW.smooth_off hW.equation_inside hW.energy_inside hW.confined_off hTrace
    exact native_cylindrical_boundary_update_germ true hz hr.1 (hRangeHi ▸ hx) hxK hSmooth

end RetainedCylinder

end JainFirst.Unconditional.ContinuationRemovable

/-- info: 'JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_autonomous_boundary_germ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationRemovable.retained_cylindrical_autonomous_boundary_germ
