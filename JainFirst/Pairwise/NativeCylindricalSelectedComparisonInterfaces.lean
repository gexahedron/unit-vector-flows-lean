module

public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonGeometry

/-!
# The exact selected-member comparison contract

Unlike the earlier baseline record, this family keeps an arbitrary supplied
cylindrical datum `A`.  Its planar splitting obligation is exterior only.
The internal `AdmissibleContinuationFamily` fixes both collars to `A`, retains
its entire complex structure, and supplies compactly supported Hamiltonian
directions and a curvature bound.  The geometric clauses apply to the full
carrier of moving-boundary solutions, with their original complete end paths.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.NativeCylindricalSelectedComparison

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

/-- The selected datum is planar-split only outside the tight common window. -/
def ExteriorSplit {E : Type} [Fintype E] [DecidableEq E] {edge : E}
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge))) : Prop :=
  ∀ (t : ℝ) (x : CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)),
    x.1.1 ∉ window (W.C + 2) W.H →
    ∀ v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel (RemainingDart edge))) x,
    mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge)) x
      (A.complexStructure.tangentEndomorphism (t, x) v) =
      Complex.I * mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge)) x v

/-- Both directions of the exact moving-boundary comparison over the supplied datum. -/
structure Family
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a_cyl : Dart E → Vec3)
    (A : StripData (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)))
    (forward : Bool) where
  /-- The underlying Hilbert-parameterized admissible family over `ContinuationData.ofStripData A`. -/
  family : AdmissibleContinuationFamily
    (ContinuationData.ofStripData
      A)
    A
    A
    (cylindricalOpenPerturbationRegion edge W)
    (cylindricalCompactPerturbationRegion edge W)
  /-- Exact negative-collar boundary track (`s ≤ 0` and `chordStart`). -/
  lower_negative_collar : ∀ c : ChordInterval,
    (c = chordStart ∨ ∃ r : ℝ, r ≤ 0 ∧ c = stripParameter r) →
    movingLowerTrack G edge hRef upper hUpper W a_cyl forward c =
      if forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
  /-- Exact positive-collar boundary track (`1 ≤ s` and `chordFinish`). -/
  lower_positive_collar : ∀ c : ChordInterval,
    (c = chordFinish ∨ ∃ r : ℝ, 1 ≤ r ∧ c = stripParameter r) →
    movingLowerTrack G edge hRef upper hUpper W a_cyl forward c =
      if forward then
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
          (contDiff_cylindricalTestProfile W.H (-W.C - 2))).support
      else
        (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
          (contDiff_cylindricalTestProfile W.H (W.C + 1))).support
  /-- Every slice `c` of the moving lower track is the exact support of a smooth proper Lagrangian
  embedding (`lowerEmbedding` for `movingProfile W forward c`). -/
  lower_slice_smooth : ∀ c : ChordInterval, ContDiff ℝ ∞ (movingProfile W forward c)
  lower_slice_support : ∀ c : ChordInterval,
    movingLowerTrack G edge hRef upper hUpper W a_cyl forward c =
      (lowerBrane G φ edge (originalHeightData hRef upper hUpper a_cyl (∅, false))
        (lower_slice_smooth c)).support
  /-- The fixed upper track is literally `(upperBrane edge hR s).support`. -/
  upper_support :
    (upperBrane edge hR s).support = cobordismFixedBoundaryUpper hR (remainingStage edge s)
  /-- Every member retains the original planar split outside the fixed tight rectangle.
  No splitting is required in the central perturbation region. -/
  planar_split_J : ∀ (b : Λ) (z : ℝ × ℝ)
    (p : CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))
    (v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel (RemainingDart edge))) p),
    p.1.1 ∉ window (W.C + 2) W.H →
    mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge)) p
      ((family.data b).complexStructure.tangentEndomorphism (z, p) v) =
      Complex.I * mvfderiv _ (NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge)) p v
  /-- Outside the fixed confinement window, the Hamiltonian vector field vanishes identically. -/
  exterior_zero_X : ∀ (b : Λ) (z : ℝ × ℝ)
    (p : CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)),
    NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge) p ∉
        cylindricalConfinementWindow W →
      (NativeCylindricalEdgeFirst.edgeForm (RemainingDart edge)).hamiltonianVectorField
        (fun y ↦ (family.data b).hamiltonian (z, y)) p = 0
  /-- Uniform planar confinement for every parameter `b` and every moving-boundary continuation
  strip with asymptotic chords at the respective outgoing and incoming end pairs. -/
  uniform_confinement : ∀ (b : Λ)
    {input : HamiltonianChord
      A
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      A
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (family.data b)
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
    ∀ p : ChordInterval × ChordInterval,
      NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge) (u.map p) ∈
        cylindricalConfinementWindow W
  /-- Guaranteed nonempty open free-region visit inside `sourceCore` for every parameter `b` and
  every moving-boundary continuation strip `u`, supplying the window `W_u` required by
  `family.dense_directions` and universal surjectivity. -/
  free_region_visit : ∀ (b : Λ)
    {input : HamiltonianChord
      A
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      A
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (family.data b)
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
    ∃ W_u : Set ℂ, IsOpen W_u ∧ W_u.Nonempty ∧ W_u ⊆ sourceCore ∧
      ∀ z ∈ W_u, stripMap u.map (ρ z) ∈ cylindricalOpenPerturbationRegion edge W


end JainFirst.Pairwise.NativeCylindricalSelectedComparison
