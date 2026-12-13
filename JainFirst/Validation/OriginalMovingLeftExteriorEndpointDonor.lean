module

public import JainFirst.Unconditional.MovingHomotopyLevels.Escape
public import JainFirst.Unconditional.ContinuationEndWindowPassage.SelectedTargets
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
import Mathlib.Tactic.Linarith

/-!
# The actual left exterior supplies the heterogeneous endpoint donor

PRIVATE SOURCE ONLY; compiler and three literal Std3 guards are UNRUN.
Public source pin: 557c6f5fc494642d39a54537dd11316f742d1754.

Only public imports. Original retained Aret, both selected families,
bfirst/bsecond, c and the literal translated full-H source are retained.
The endpoint donor has the actual lower label Lret chordStart, unchanged
Uret and Bret. Its positive energy threshold eta is not a path-distance
epsilon. The source Hamiltonian is NOT replaced by zero globally.

The first result derives left escape directly from the actual left-band
inequality and distance from every retained centre, including -T.
No auxiliary sign selection or main-sequence refinement is introduced.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeRelativeContinuation
  JainFirst.Pairwise.NativeRelativeContinuationMoving
  JainFirst.Unconditional.CylindricalEndData
  JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.ContinuationCentralSmallEnergy
  JainFirst.Unconditional.ContinuationHomotopySmallEnergy
  JainFirst.Unconditional.MovingHomotopyLevels
  JainFirst.Unconditional.ContinuationEndWindowPassage
  JainFirst.Unconditional.Extraction.SmallEnergy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
set_option synthInstance.maxHeartbeats 500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ j, (sphereProductForm (Dart E)).Compatible (upper j)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {axes : Dart E → Vec3} {Uref : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper axes Uref}
  (hQ : EndMembers G φ edge hRef upper hUpper hR axes Uref Q)
  (W : NativeCylindricalTestWindow hR) (stage : Finset E) (p b : HilbertParameters)
  {direction : Bool}

local notation "R2" => ℝ × ℝ
local notation "RD" => RemainingDart edge
local notation "M" => CobordismFixedBoundaryAmbient (RD → UnitSphere)
local notation "form" => NativeCylindricalEdgeFirst.edgeForm RD
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Aret" => retainedData hQ W p stage b
local notation "Lret" => movingLowerTrack G edge hRef upper hUpper WB axes direction
local notation "Uret" =>
  (_root_.JainFirst.NativeInterface.V2.BraneData.support (upperBrane edge hR stage))
local notation "Bret" => cylindricalCompactPerturbationRegion edge WB



variable
  (Kfirst : Family G φ edge hRef upper hUpper hR WB stage axes Aret direction)
  (Ksecond : Family G φ edge hRef upper hUpper hR WB stage axes Aret (!direction))
  (bfirst bsecond : HilbertParameters) (c : HilbertParameters × HilbertParameters)

local notation "datum" => (fun t ↦ translatedData Kfirst.family Ksecond.family bfirst bsecond t c)
local notation "track" => lowerTrack G edge hRef upper hUpper WB axes direction


/-- Being in the literal left band, and escaping EVERY retained centre,
forces escape to the left of the original -T wall. -/
theorem left_exterior_escape_of_all_retained_centres
    {T : ℕ → ℝ} {Pred : (ℕ → ℕ) → (ℕ → ℝ) → Prop} {N : ℕ}
    (F : Extra (transition T) Pred N)
    {ν : ℕ → ℕ} {a : ℕ → ℝ}
    (ha : ∀ i, Tendsto (fun k ↦ |a k - F.all i (ν k)|) atTop atTop)
    (hLeft : ∀ k, a k ≤ -T (F.seq (ν k))) :
    Tendsto (fun k ↦ a k + T (F.seq (ν k))) atTop atBot := by
  have h := ha (Sum.inl false)
  change Tendsto (fun k ↦ |a k - -T (F.seq (ν k))|) atTop atTop at h
  have hp : Tendsto (fun k ↦ -(a k + T (F.seq (ν k)))) atTop atTop := by
    refine h.congr fun k ↦ ?_
    rw [sub_neg_eq_add,abs_of_nonpos (by linarith [hLeft k])]
  exact (tendsto_neg_atTop_atBot.comp hp).congr (fun k ↦ neg_neg _)

/-- On every genuine fixed compact window left of the -T wall, both
full-time coefficients and both original labels are exactly the actual
retained endpoint data. There is no attenuation approximation. -/
theorem actual_left_exterior_fulltime_exact_endpoint_windows
    {T a : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n)
    (hLeft : Tendsto (fun n ↦ a n + T n) atTop atBot) :
    ∀ Q : Set R2, IsCompact Q → Q ⊆ JainFirst.Floer.closedStrip →
      ∀ᶠ n in atTop, ∀ z ∈ Q,
        z.1 + a n ∈ exactEndpointLocus (datum (T n)) Aret
          (track (T n)) (fun _ ↦ Uret) (Lret chordStart) Uret := by
  intro A hA _hAS
  obtain ⟨C,hC⟩ := (hA.image continuous_fst).bddAbove
  have hBound : ∀ᶠ n in atTop, a n + T n ≤ -C :=
    hLeft.eventually (eventually_le_atBot (-C))
  refine hBound.mono ?_
  intro n hn z hz
  have hzC : z.1 ≤ C := hC (mem_image_of_mem Prod.fst hz)
  have hs : z.1 + a n ≤ -(T n) := by linarith
  have hE : (datum (T n)).ExactOnStripData Aret
      (Iic (-(T n)) ∪ Ici (T n + 1)) :=
    translatedData_exact_tails (A := Aret)
      (O := cylindricalOpenPerturbationRegion edge WB) (K := Bret)
      Kfirst.family Ksecond.family bfirst bsecond (hT n) c
  exact ⟨fun t x ↦ hE.hamiltonian _ (.inl hs) t x,
    fun t x ↦ hE.complexStructure _ (.inl hs) t x,
    translatedTrack_negative_tail G edge hRef upper hUpper WB axes direction (hT n) hs,
    rfl⟩

include Kfirst in
/-- A positive threshold for the actual original left endpoint, with
both closed Lagrangian labels and compact confinement derived on the
same Aret. Only this endpoint datum has zero Hamiltonian. -/
theorem actual_left_exterior_heterogeneous_endpoint_passage :
    ∃ eta > 0, EscapingEndpointPassageAt Aret
      (Lret chordStart) Uret Bret eta := by
  let Hd := originalHeightData hRef upper hUpper axes (∅,false)
  have hSmooth : ContDiff ℝ ∞ (JainFirst.Pairwise.NativeCylindricalSelectedComparison.movingProfile
      WB direction chordStart) :=
    Kfirst.lower_slice_smooth chordStart
  let Lo := lowerBrane G φ edge Hd hSmooth
  let Hi := upperBrane edge hR stage
  let hω : (form).IsSymplectic :=
    cylindricalTraceAmbientForm_isSymplectic.prod (sphereProductForm_isSymplectic RD)
  let _ : Lo.model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ)).prod (nativeVertexModel V)).Boundaryless
  let _ : Hi.model.Boundaryless :=
    inferInstanceAs ((𝓘(ℝ,(ℝ × ℝ) × ℝ)).prod
      (nativeStageModel (remainingActive edge stage))).Boundaryless
  let _ : IsManifold Lo.model ∞ Lo.carrier := lowerBrane_isManifold G φ edge Hd hSmooth
  let _ : IsManifold Hi.model ∞ Hi.carrier := upperBrane_isManifold edge hR stage
  have hLo : hω.isNondegenerate.IsLagrangianEmbedding Lo.model Lo.embedding :=
    lowerBrane_isLagrangian G φ edge Hd hSmooth
  have hHi : hω.isNondegenerate.IsLagrangianEmbedding Hi.model Hi.embedding :=
    upperBrane_isLagrangian edge hR stage
  have hcLo : IsClosed (range Lo.embedding) :=
    (lowerBrane_isProperMap G φ edge Hd hSmooth).isClosedMap.isClosed_range
  have hcHi : IsClosed (range Hi.embedding) :=
    (upperBrane_isProperMap edge hR stage).isClosedMap.isClosed_range
  have hRangeLo : range Lo.embedding = Lret chordStart :=
    (Kfirst.lower_slice_support chordStart).symm
  have hRangeHi : range Hi.embedding = Uret := rfl
  have hK : IsCompact Bret := isCompact_cylindricalCompactPerturbationRegion edge WB
  obtain ⟨eta,hEta,hPassage⟩ := zeroH_endpoint_window_passage
    (P := Aret) (hform := hω.isNondegenerate)
    (j₀ := Lo.embedding) (j₁ := Hi.embedding)
    (JainFirst.Unconditional.CrossBlock.Confined.cobordismFixedBoundary_fullAmbientInclusion_isometry RD)
    (cobordismFixedBoundary_fullAmbientInclusion RD).isImmersion
    hLo hHi hcLo hcHi (retainedData_hamiltonian_zero hQ W stage p b) hK
  refine ⟨eta,hEta,?_⟩
  rw [hRangeLo,hRangeHi] at hPassage
  exact hPassage

end JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor

/-- info: 'JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.left_exterior_escape_of_all_retained_centres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.left_exterior_escape_of_all_retained_centres

/-- info: 'JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_fulltime_exact_endpoint_windows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_fulltime_exact_endpoint_windows

/-- info: 'JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_heterogeneous_endpoint_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Private.OriginalMovingLeftExteriorEndpointDonor.actual_left_exterior_heterogeneous_endpoint_passage
