module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Pairwise.CylindricalGraphBraneAttachment
public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex

/-!
# Uniform ordinary-strip windows for both retained parameters

The definitions here keep the literal data `retainedData hQ W p s b`, the
original retained height, and the same graph embeddings. A single window
precedes both parameters and every strip in the complete ordinary carrier.
The endpoint hypotheses needed by the native Fredholm construction are
read from the supplied `EndMembers`; no second height is chosen.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalAlignedMembers

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Unconditional.CylindricalEndData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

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

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "P" => originalHeightData hRef upper hUpper a
local notation "L₀" profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

include hQ in
/-- Nondegeneracy is already part of the retained end-family contract.
Reading it at parameter zero gives the original seed at the same height. -/
theorem retained_seed_endpoints (i : Finset E × Bool) :
    NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (P i) (vertexBraneParam G φ)
      (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i) := by
  have h := (hQ 0 i).2.2.2.2.2.1
  rw [(hQ 0 i).2.2.2.2.1] at h
  exact h

include hQ in
/-- The finite seed carrier is the complete original carrier, obtained
from the same supplied family rather than from a new height selector. -/
theorem retained_seed_chords_finite (i : Finset E × Bool) :
    Finite (HamiltonianChord (P i) G.vertexConstraint
      (range (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))) := by
  have h := (hQ 0 i).2.2.2.2.2.2.1
  rw [(hQ 0 i).2.2.2.2.1] at h
  exact h

variable (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W

/-- One native Fredholm window for every end parameter, cylindrical
parameter, and strip in the full ordinary carrier with the given profile. -/
def JointCountWindow {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (s : Finset E) (r η : ℝ) : Prop :=
  let j₀ := lowerEmbedding G φ edge (P (∅, false)) hprofile
  let j₁ := upperEmbedding edge hR s
  ∀ (p b : HilbertParameters)
    {input output : HamiltonianChord (retainedData hQ W p s b) (L₀ profile) (L₁ s)}
    (u : Strip (retainedData hQ W p s b) input output),
    let h₀ : ∀ t, u.map (t, chordStart) ∈ range j₀ := fun t ↦
      mixedStageCobordismRelative_mem_range_of_eq j₀
        (lowerEmbedding_range G φ edge (P (∅, false)) hprofile) (u.atLower t)
    let h₁ : ∀ t, u.map (t, chordFinish) ∈ range j₁ := fun t ↦
      mixedStageCobordismRelative_mem_range_of_eq j₁
        (upperEmbedding_range edge hR s) (u.atUpper t)
    Nonempty (MixedStageCobordismRelativeUniformStripFamily RD j₀ j₁ u h₀ h₁ r η)

/-- A positive cap chosen before either parameter and before the weight.
It can be combined with other retained caps without changing these data. -/
def JointCountCap : Prop :=
  ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
    (∀ s : Finset E, ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H ((WB).C + 1)) s r η) ∧
    (∀ s : Finset E, edge ∉ s → ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), δ < η ∧ η ≤ r ∧
      JointCountWindow hQ W
        (contDiff_cylindricalTestProfile (WB).H (-(WB).C - 2)) s r η)

/-- The exact native section selection on each retained member, with the
same two window bounds for both parameter axes. -/
def JointFamilySelection {profile : ℝ → ℝ} (hprofile : ContDiff ℝ ∞ profile)
    (s : Finset E) (r η : ℝ) : Prop :=
  ∀ p b : HilbertParameters,
    Nonempty (MixedStageCobordismRelativeUniformFamilySelection RD
      (lowerEmbedding G φ edge (P (∅, false)) hprofile) (upperEmbedding edge hR s)
      (lowerEmbedding_range G φ edge (P (∅, false)) hprofile)
      (upperEmbedding_range edge hR s) (retainedData hQ W p s b) r η)

end JainFirst.Unconditional.CylindricalAlignedMembers
