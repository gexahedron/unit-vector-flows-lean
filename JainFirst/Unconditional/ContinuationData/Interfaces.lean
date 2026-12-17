module

public import JainFirst.Unconditional.ContinuationData.PerturbationCore
public import JainFirst.Unconditional.OrdinaryStage.Interfaces
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.HamiltonianImageContinuationData
public import JainFirst.Pairwise.NativeContinuationConfinement
public import JainFirst.Floer.PlanarGraphContinuation
public import JainFirst.Floer.StripParameterInverse
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Admissible continuation families: statements and interfaces (no proofs)

Blueprint action `continuation-data` ("Construct the admissible continuation family"): construct one
admissible family `K_b` of native continuation data joining every required ordered pair of the
retained endpoint data.

Inputs (all `proved`):

* `ordinary-stage-data` (`OrdinaryStageFamily G φ a F aL`, its fixed round boundary structures at
  `t = 0, 1` and its final-time transported boundary structures);
* `cylindrical-test-curves--actual-brane-attachment` (`CylindricalGraphBraneAttachment`, the actual
  noncompact `lowerBrane`, `upperBrane`, `lowerEmbedding`, `upperEmbedding`, `actualSharedData`,
  `originalHeightData` and `originalFinalData`);
* `transverse-test-image--independent-data-interpolation` (`cylindricalContinuationBetween`, exact
  `ExactOnStripData` negative/positive collars on `Iic 0` and `Ici 1`).

Every required ordered pair falls into one of two families, both realized over the same complete
separable Hilbert parameter space `HilbertParameters`:

1. **Compact fixed-boundary pairs on `Dart E → UnitSphere`** (`CompactContinuationFamily`):
   * ordinary-stage pairs `(P₁.data s, P₂.data s)` of members of `OrdinaryStageFamily` (retaining
     the fixed round product structure `J₀` on both `t = 0` and `t = 1` for every `b` and `s`);
   * ordinary-to-cylindrical physical end pairs `(P.data s, originalHeightData hRef upper hUpper a_cyl i)`
     and their reverse (retaining `J₀` on both boundaries whenever `Jref = J₀` and `upper i = J₀`);
   * final-time frame pairs `(chordFinalFrameData (P.data s) hσ, originalFinalData hRef upper hUpper a_cyl i)`
     and their reverse.
2. **Moving-boundary cylindrical comparison pairs on `CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)`**
   (`CylindricalContinuationFamily`):
   * both directions (`forward = true` for outgoing output → incoming input, and `forward = false`
     for incoming output → outgoing input) for every selected edge `edge : E`, stage `s : Finset E`,
     `R ∈ (0, 1/8)`, window `W : NativeCylindricalTestWindow hR`, compatible `(Jref, upper)` and
     retained height `a_cyl : Dart E → Vec3`, over the exact `actualSharedData` and constructed
     `lowerBrane` / `upperBrane` embeddings;
   * uniform planar confinement of every solution to `window (W.C + 3) (W.H + 1)` and guaranteed
     nonempty open free-region visit inside `sourceCore`, discharging the dense-direction premise
     of `surjective_continuationWeightedUniversal_of_hamiltonianDirections` without altering any
     endpoint, boundary track, collar or lower/end complex structure.

No regularity selection, Fredholm proof, compactness, gluing or homotopy family is claimed here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationData

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.NativeCylindricalGraph
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeFloerConfinement JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Λ" => HilbertParameters
local notation "ρ" => Complex.equivRealProdCLM

/-! ## Compact fixed-boundary continuation families -/

section Compact

variable {E : Type} [Fintype E]

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σₛ" => sphereProductForm (Dart E)

/-- An admissible separable-Hilbert-parameterized continuation family between two fixed-boundary
strip data `P_minus` (negative end / output) and `P_plus` (positive end / input) on the dart sphere
product `Dart E → UnitSphere`, built over `cylindricalContinuationBetween P_minus P_plus`. -/
structure CompactContinuationFamily (P_minus P_plus : StripData σₛ) where
  family : AdmissibleContinuationFamily (cylindricalContinuationBetween P_minus P_plus)
    P_minus P_plus univ univ
  /-- Whenever both endpoints share a lower boundary structure `J_L` at `t = 0`, every parameter
  member retains `J_L` at `t = 0` for all `s : ℝ`. -/
  lower_boundary_preserved : ∀ (J_L : SmoothAlmostComplexStructure Iₛ Mₛ),
    (∀ x, P_minus.complexStructure.tangentEndomorphism (0, x) = J_L.toEndomorphism x) →
    (∀ x, P_plus.complexStructure.tangentEndomorphism (0, x) = J_L.toEndomorphism x) →
    ∀ (b : Λ) (s : ℝ) (x : Mₛ),
      (family.data b).complexStructure.tangentEndomorphism ((s, 0), x) = J_L.toEndomorphism x
  /-- Whenever both endpoints share an upper boundary structure `J_U` at `t = 1`, every parameter
  member retains `J_U` at `t = 1` for all `s : ℝ`. -/
  upper_boundary_preserved : ∀ (J_U : SmoothAlmostComplexStructure Iₛ Mₛ),
    (∀ x, P_minus.complexStructure.tangentEndomorphism (1, x) = J_U.toEndomorphism x) →
    (∀ x, P_plus.complexStructure.tangentEndomorphism (1, x) = J_U.toEndomorphism x) →
    ∀ (b : Λ) (s : ℝ) (x : Mₛ),
      (family.data b).complexStructure.tangentEndomorphism ((s, 1), x) = J_U.toEndomorphism x

end Compact

/-! ## Moving-boundary cylindrical continuation families -/

section Cylindrical

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)

/-- Smooth moving-boundary interpolation clock extended to the compactified strip coordinate
`ChordInterval`: equal to `0` on `s ≤ 0` (including `chordStart`) and `1` on `s ≥ 1` (including
`chordFinish`) when `forward = true`, and `1 - r` when `forward = false`. -/
def movingBoundaryClock (forward : Bool) (c : ChordInterval) : ℝ :=
  if (c : ℝ) ∈ Ioo (0 : ℝ) 1 then
    let r := Real.smoothTransition (V4.finiteStripParameter (c : ℝ))
    if forward then r else 1 - r
  else if (c : ℝ) ≤ 0 then
    if forward then 0 else 1
  else
    if forward then 1 else 0

/-- The interpolating planar test profile at compactified coordinate `c : ChordInterval`. -/
def movingProfile {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (forward : Bool) (c : ChordInterval) : ℝ → ℝ :=
  PlanarGraphContinuation.height W.outgoingProfile W.incomingProfile
    (movingBoundaryClock forward c)

/-- The compactified moving lower boundary track on `CobordismFixedBoundaryAmbient`. -/
def movingLowerTrack {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
    (Dart E → UnitSphere)} (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR)
    (a_cyl : Dart E → Vec3) (forward : Bool) (c : ChordInterval) :
    Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) :=
  cobordismFixedBoundaryLower (movingProfile W forward c)
    (compactSupport edge (originalMovedLower G hRef upper hUpper a_cyl))

/-- The fixed planar confinement window strictly containing the unperturbed tight window
`window (W.C + 2) W.H` in its interior. -/
def cylindricalConfinementWindow {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) :
    Set ℂ :=
  window (W.C + 3) (W.H + 1)

/-- Open interior of the cylindrical confinement window, serving as the target perturbation
support region. -/
def cylindricalOpenPerturbationRegion {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) :
    Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) :=
  NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge) ⁻¹'
    interior (cylindricalConfinementWindow W)

/-- Closed target perturbation support region `π ⁻¹' window (W.C + 3) (W.H + 1)` (compact in the
cylindrical ambient because the fibre `(S² × S²) × (RD → S²)` is compact). -/
def cylindricalCompactPerturbationRegion {R : ℝ} {hR : 0 < R} (W : NativeCylindricalTestWindow hR) :
    Set (CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere)) :=
  NativeCylindricalEdgeFirst.planarProjection (RemainingDart edge) ⁻¹'
    cylindricalConfinementWindow W

/-- An admissible separable-Hilbert-parameterized moving-boundary continuation family on the actual
edge-first cylindrical ambient, joining the constructed outgoing and incoming analytic branes in
direction `forward` (`true`: outgoing output → incoming input; `false`: incoming output → outgoing
input) over the exact retained `actualSharedData`. -/
structure CylindricalContinuationFamily
    {Jref : SmoothAlmostComplexStructure (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
    (hRef : (sphereProductForm (Dart E)).Compatible Jref)
    (upper : Finset E × Bool → SmoothAlmostComplexStructure (sphereProductModel (Dart E))
      (Dart E → UnitSphere))
    (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
    {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    (W : NativeCylindricalTestWindow hR) (s : Finset E) (a_cyl : Dart E → Vec3)
    (forward : Bool) where
  /-- The underlying Hilbert-parameterized admissible family over `ContinuationData.ofStripData A`. -/
  family : AdmissibleContinuationFamily
    (ContinuationData.ofStripData
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im)))
    (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
    (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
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
  /-- Every parameter member retains the exact planar split `dπ ∘ J = i ∘ dπ` everywhere. -/
  planar_split_J : ∀ (b : Λ) (z : ℝ × ℝ)
    (p : CobordismFixedBoundaryAmbient (RemainingDart edge → UnitSphere))
    (v : TangentSpace
      (((𝓘(ℝ, ℂ)).prod ((𝓡 2).prod (𝓡 2))).prod (sphereProductModel (RemainingDart edge))) p),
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
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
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
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordFinish)
      (upperBrane edge hR s).support}
    {output : HamiltonianChord
      (actualSharedData edge hRef upper hUpper s a_cyl (R * GraphTrace.horizontalTraceRotation.im))
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward chordStart)
      (upperBrane edge hR s).support}
    (u : ContinuationStrip (family.data b)
      (movingLowerTrack G edge hRef upper hUpper W a_cyl forward)
      (fun _ ↦ (upperBrane edge hR s).support) input.val output.val),
    ∃ W_u : Set ℂ, IsOpen W_u ∧ W_u.Nonempty ∧ W_u ⊆ sourceCore ∧
      ∀ z ∈ W_u, stripMap u.map (ρ z) ∈ cylindricalOpenPerturbationRegion edge W

end Cylindrical

/-! ## Acceptance statement of action `continuation-data` -/

section Action

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Mₛ" => (Dart E → UnitSphere)
local notation "Iₛ" => sphereProductModel (Dart E)
local notation "σₛ" => sphereProductForm (Dart E)
local notation "hσₛ" => sphereProductForm_isSymplectic (Dart E)
local notation "J₀" => potentialProductStructure (Dart E)

/-- **Action `continuation-data`.** One admissible Hilbert-parameterized continuation family
joining every required ordered pair of retained endpoint data:
1. any two members of `OrdinaryStageFamily` at any stage `s` (retaining fixed round `J₀` at both
   boundary times `t = 0, 1`);
2. any ordinary-stage member `P.data s` and any retained cylindrical physical end datum
   `originalHeightData hRef upper hUpper a_cyl i` in both directions, and their exact final-time
   frame pair `(chordFinalFrameData (P.data s) hσₛ, originalFinalData hRef upper hUpper a_cyl i)`
   in both directions;
3. every moving-boundary cylindrical comparison between the constructed `lowerBrane` (outgoing and
   incoming test curves) and fixed `upperBrane` in both directions over `actualSharedData`, with
   uniform confinement and guaranteed free-region visit. -/
def AdmissibleContinuationFamilies : Prop :=
  -- (0) Every ordered pair of compact fixed-boundary strip data on `Dart E → UnitSphere`
  (∀ (P_minus P_plus : StripData σₛ), Nonempty (CompactContinuationFamily P_minus P_plus)) ∧
  -- (1) Any ordered pair of ordinary-stage data (across any parameters and stages, preserving `J₀`)
  (∀ {a₁ a₂ : Dart E → Vec3} {ε₁ ε₂ : ℝ}
      {F₁ : TrineAmbient.TrineKleinHilbertHeightFamily ε₁}
      {F₂ : TrineAmbient.TrineKleinHilbertHeightFamily ε₂}
      {aL₁ aL₂ : HilbertParameters}
      (P₁ : OrdinaryStageFamily G φ a₁ F₁ aL₁) (P₂ : OrdinaryStageFamily G φ a₂ F₂ aL₂)
      (s₁ s₂ : Finset E),
      ∃ K : CompactContinuationFamily (P₁.data s₁) (P₂.data s₂),
        ∀ (b : Λ) (r : ℝ) (t : ℝ), (t = 0 ∨ t = 1) → ∀ x : Mₛ,
          (K.family.data b).complexStructure.tangentEndomorphism ((r, t), x) =
            (J₀).toEndomorphism x) ∧
  -- (2) Any ordered pair between an ordinary-stage member and a retained cylindrical physical/final end
  (∀ {a : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) (s : Finset E)
      {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
      (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
      (hUpper : ∀ i, (σₛ).Compatible (upper i))
      (a_cyl : Dart E → Vec3) (i : Finset E × Bool),
      Nonempty (CompactContinuationFamily (P.data s)
        (originalHeightData hRef upper hUpper a_cyl i)) ∧
      Nonempty (CompactContinuationFamily (originalHeightData hRef upper hUpper a_cyl i)
        (P.data s)) ∧
      Nonempty (CompactContinuationFamily (chordFinalFrameData (P.data s) hσₛ)
        (originalFinalData hRef upper hUpper a_cyl i)) ∧
      Nonempty (CompactContinuationFamily (originalFinalData hRef upper hUpper a_cyl i)
        (chordFinalFrameData (P.data s) hσₛ))) ∧
  -- (3) Both moving-boundary cylindrical comparison directions over the actual constructed branes
  (∀ (edge : E) {Jref : SmoothAlmostComplexStructure Iₛ Mₛ} (hRef : (σₛ).Compatible Jref)
      (upper : Finset E × Bool → SmoothAlmostComplexStructure Iₛ Mₛ)
      (hUpper : ∀ i, (σₛ).Compatible (upper i))
      {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
      (W : NativeCylindricalTestWindow hR) (s : Finset E) (a_cyl : Dart E → Vec3)
      (forward : Bool),
      Nonempty (CylindricalContinuationFamily G φ edge hRef upper hUpper hR W s a_cyl forward))

end Action

end JainFirst.Unconditional.ContinuationData
