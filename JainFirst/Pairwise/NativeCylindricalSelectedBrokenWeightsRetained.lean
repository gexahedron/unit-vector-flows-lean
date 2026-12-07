module

public import JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeightsCore
public import JainFirst.Pairwise.NativeCylindricalBrokenCharactersRetained
public import JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
import all JainFirst.Floer.StripTopologyCore

/-!
# Original cylindrical classes and weights at prescribed geometric breakings

The two limiting strips are the pair supplied in `StripBrokenConverges`.
That predicate asks for compact-open physical convergence and energy convergence;
it supplies no integral-class identity. The core theorem derives the original
relative class from physical cuts and the actual selected profile extraction.

This file attaches every geometric and energy-index input to the literal retained
incoming cylindrical member, including the empty ordinary stage. Only its actual
all-strip regularity is retained here; the selected-member consumer discharges that
premise from the same original selection. No profile, center, small-complement-mass,
class-conservation or weight-multiplication premise is added.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Manifold Set TauCeti Topology
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Analysis
  JainFirst.Pairwise.NativeCylindricalBroken
  JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Unconditional.Gluing
  JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  JainFirst.Unconditional.CrossBlock JainFirst.Unconditional.CrossBlock.Confined

set_option autoImplicit false
set_option Elab.async false
set_option maxErrors 100
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 195000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hRef : (sphereProductForm (Dart E)).Compatible Jref}
  {upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  {hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i)}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily hRef upper hUpper a U}
  (hQ : EndMembers G φ edge hRef upper hUpper hR a U Q)
  (W : NativeCylindricalTestWindow hR) (s : Finset E) (p b : HilbertParameters)

local notation "RD" => RemainingDart edge
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "P" => originalHeightData hRef upper hUpper a (∅, false)
local notation "A" => retainedData hQ W p s b
local notation "L₀" => cobordismFixedBoundaryLower (NativeCylindricalTestWindow.incomingProfile WB)
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "hprofile" => contDiff_cylindricalTestProfile
  (NativeCylindricalTestWindow.H WB) (-(NativeCylindricalTestWindow.C WB) - 2)
local notation "j₀" => lowerEmbedding G φ edge P hprofile
local notation "j₁" => upperEmbedding edge hR s
local notation "hRange₀" => lowerEmbedding_range G φ edge P hprofile
local notation "hRange₁" => upperEmbedding_range edge hR s
local notation "ambient" => cobordismFixedBoundary_fullAmbientInclusion RD
local notation "moved" => chordTimeOneHomeomorph P (sphereProductForm_isSymplectic (Dart E))
local notation "movedHomotopy" => chordTimeOneHomotopic P (sphereProductForm_isSymplectic (Dart E))
local notation "originalExponent" => Characters.movingExponent G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)
local notation "originalWeight" => Characters.movingWeight G φ edge moved movedHomotopy hR
  (Fact.out (p := R < 1 / 8)) s (NativeCylindricalTestWindow.incomingProfile WB)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

local instance prescribedBrokenWeightExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {r η : ℝ}
  (selection : MixedStageCobordismRelativeUniformFamilySelection (RemainingDart edge)
    (lowerEmbedding G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (-(NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W)) - 2)))
    (upperEmbedding edge hR s)
    (lowerEmbedding_range G φ edge (originalHeightData hRef upper hUpper a (∅, false))
      (contDiff_cylindricalTestProfile
        (NativeCylindricalTestWindow.H (NativeCylindricalAdmissible.bufferedWindow W))
        (-(NativeCylindricalTestWindow.C (NativeCylindricalAdmissible.bufferedWindow W)) - 2)))
    (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)

/-- The same prescribed geometric broken pair conserves the original integral
class on the entire sufficiently late original sequence. All confinement,
transversality, physical mass and energy-index inputs come from this member. -/
theorem retained_crossIncoming_polygonClass_of_stripBrokenConverges
    {δ : ℝ} (he : edge ∉ s)
    (hReg : AllStripsRegular RD j₀ j₁ hRange₀ hRange₁ selection δ)
    {input middle output : HamiltonianChord A L₀ L₁}
    (hCross : CrossIncomingEnds WB input output)
    (w : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (w n) = 2)
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hBroken : StripBrokenConverges A w u v) :
    ∀ᶠ n in atTop, (w n).polygonClass = u.polygonClass + v.polygonClass := by
  have hC₀ : IsClosed L₀ :=
    Eq.mp (congrArg IsClosed hRange₀)
      (lowerEmbedding_isProperMap G φ edge P hprofile).isClosedMap.isClosed_range
  have hC₁ : IsClosed L₁ :=
    Eq.mp (congrArg IsClosed hRange₁)
      (upperEmbedding_isProperMap edge hR s).isClosedMap.isClosed_range
  exact eventually_polygonClass_eq_add_of_stripBrokenConverges RD j₀ j₁ hRange₀ hRange₁
    selection
    (RetainedMember.retainedData_incoming_relativeChainEnergyIndex
      hQ W s p b he selection)
    (NativeCylindricalProfileMassUnconditional.retainedData_incoming_profileBubbleMass
      hQ W s p b selection he)
    hReg (isCompact_nativeCompactWindow RD WB)
    (fun z ↦ retained_incoming_range_subset hQ W s p b z)
    (retainedData_hamiltonian_zero hQ W s p b)
    (lowerEmbedding_isLagrangian G φ edge P hprofile)
    (upperEmbedding_isLagrangian edge hR s) hC₀ hC₁
    (retainedData_incoming_chords_finite hQ W s p b he)
    (fun _ x y hx hy ↦ retained_incoming_tangent_isCompl G φ edge hR WB
      hRef upper hUpper a (retained_seed_endpoints hQ) s he x y (hx.trans hy.symm))
    hCross.ne w hTwo u v hu hv hBroken

/-- The literal original inverse-circulation edge exponent adds at every
prescribed geometric cross-incoming breaking. The common labelled evaluation
is fixed before the original sequence or its limit. -/
theorem retained_crossIncoming_original_exponents_of_stripBrokenConverges
    {δ : ℝ} (he : edge ∉ s)
    (hReg : AllStripsRegular RD j₀ j₁ hRange₀ hRange₁ selection δ)
    {input middle output : HamiltonianChord A L₀ L₁}
    (hCross : CrossIncomingEnds WB input output)
    (w : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (w n) = 2)
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hBroken : StripBrokenConverges A w u v) :
    ∀ᶠ n in atTop, originalExponent (w n).polygonClass =
      originalExponent u.polygonClass + originalExponent v.polygonClass := by
  filter_upwards [retained_crossIncoming_polygonClass_of_stripBrokenConverges
    hQ W s p b selection he hReg hCross w hTwo u v hu hv hBroken] with n hn
  rw [hn, map_add]

/-- The original quotient weight of every sufficiently late strip is the
product of the weights of the SAME prescribed two quotient points. The signs,
full original chords and original circulation are unchanged. -/
theorem retained_crossIncoming_original_weights_of_stripBrokenConverges
    {δ : ℝ} (he : edge ∉ s)
    (hReg : AllStripsRegular RD j₀ j₁ hRange₀ hRange₁ selection δ)
    {input middle output : HamiltonianChord A L₀ L₁}
    (hCross : CrossIncomingEnds WB input output)
    (w : ℕ → Strip A input output)
    (hTwo : ∀ n, levelIndex RD j₀ j₁ hRange₀ hRange₁ selection (w n) = 2)
    (u : Strip A middle output) (v : Strip A input middle)
    (hu : u.Nonstationary) (hv : v.Nonstationary)
    (hBroken : StripBrokenConverges A w u v)
    {K : Type} [Field K] (f : E → Kˣ) :
    ∃ hn : ∀ n, (w n).Nonstationary, ∀ᶠ n in atTop,
      originalWeight f (NativeInterface.V2.stripPoint A input output ⟨w n, hn n⟩).polygonClass =
        originalWeight f (NativeInterface.V2.stripPoint A middle output ⟨u, hu⟩).polygonClass *
        originalWeight f (NativeInterface.V2.stripPoint A input middle ⟨v, hv⟩).polygonClass := by
  have hn (n : ℕ) : (w n).Nonstationary :=
    NativeInterface.V2.nonstationary_of_distinct_chords (w n) hCross.ne
  refine ⟨hn, ?_⟩
  filter_upwards [retained_crossIncoming_polygonClass_of_stripBrokenConverges
    hQ W s p b selection he hReg hCross w hTwo u v hu hv hBroken] with n hc
  simp only [NativeInterface.V2.stripPoint, StripModuli.polygonClass_mk]
  unfold Characters.movingWeight
  rw [hc, map_add, ofAdd_add, map_mul]

end JainFirst.Pairwise.NativeCylindricalSelectedBrokenWeights
