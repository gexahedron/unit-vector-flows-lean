module

public import JainFirst.Pairwise.CylindricalGraphFredholmTransversality
public import JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections

/-!
# Genuine whole-strip sections on the retained cylindrical graph data

For every original outgoing or incoming strip, the native analytic theorem
now constructs its actual frame, compact tube, nonlinear section, zero-weight
Fredholm derivative and weighted family.  Its hypotheses are discharged by
the retained compact endpoint nondegeneracy and finite full chord carriers,
the actual constructed branes and the proved three crossing tangents.

The height, reference family, full input/output chords, actual strip map and
the original completed section are retained.  The analytic window is chosen
before the strip.  These theorems do not identify that window with a previously
selected compact-end spectral weight.  They also do not construct the
continuation/homotopy perturbation family or prove its frozen-end coverage;
those are additional requirements of the broader all-strip Fredholm action.
-/

@[expose] public noncomputable section

open Function Manifold Module Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Pairwise.CylindricalGraphFredholm

open Floer Floer.V4 GraphTrace NativeInterface.V2 NativeCylindricalGraph
  NativeCylindricalReindex NativeCylindricalOriginalEnds
  GraphCoefficients.NativeVertexSupport CylindricalGraphBraneAttachment

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E)
  {Jref : SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere)}
  (hRef : (sphereProductForm (Dart E)).Compatible Jref)
  (upper : Finset E × Bool → SmoothAlmostComplexStructure
    (sphereProductModel (Dart E)) (Dart E → UnitSphere))
  (hUpper : ∀ i, (sphereProductForm (Dart E)).Compatible (upper i))
  {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)] (W : NativeCylindricalTestWindow hR)

local notation "RD" => RemainingDart edge
local notation "IV" => nativeVertexModel V
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)
local notation "IA" =>
  (ModelWithCorners.prod
    (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel RD))
local notation "P" a:max => originalHeightData hRef upper hUpper a (∅,false)
local notation "A" s:max a:max => actualSharedData edge hRef upper hUpper s a
  (R * horizontalTraceRotation.im)
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

variable (a : Dart E → Vec3)

/-- Every original outgoing strip has a genuine native nonlinear section and
Fredholm derivative, on its own actual tube and boundary tangent planes.
The common analytic interval precedes the choice of the strip. -/
theorem outgoing_uniform_sections
  (hEnd : ∀ i : Finset E × Bool,
    NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef upper hUpper a i)
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
  (hFinite : ∀ i : Finset E × Bool,
    Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
      G.vertexConstraint (range (nativeTraceEndStageParam hR
        (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) :
    let hprofile : ContDiff ℝ ∞ W.outgoingProfile :=
      contDiff_cylindricalTestProfile W.H (W.C + 1)
    let j₀ := lowerEmbedding G φ edge (P a) hprofile
    let j₁ := upperEmbedding edge hR s
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ {input output : HamiltonianChord (A s a) (L₀ a W.outgoingProfile) (L₁ s)}
        (u : Strip (A s a) input output),
        let h₀ : ∀ t, u.map (t,chordStart) ∈ range j₀ := fun t ↦
          mixedStageCobordismRelative_mem_range_of_eq j₀
            (lowerEmbedding_range G φ edge (P a) hprofile) (u.atLower t)
        let h₁ : ∀ t, u.map (t,chordFinish) ∈ range j₁ := fun t ↦
          mixedStageCobordismRelative_mem_range_of_eq j₁
            (upperEmbedding_range edge hR s) (u.atUpper t)
        Nonempty (MixedStageCobordismRelativeUniformStripFamily RD j₀ j₁ u h₀ h₁ r η) := by
  intro hprofile j₀ j₁
  apply exists_mixedStageCobordismRelativeUniformLabelSections RD j₀ j₁
    (lowerEmbedding_range G φ edge (P a) hprofile) (upperEmbedding_range edge hR s)
    (lowerEmbedding_isLagrangian G φ edge (P a) hprofile)
    (upperEmbedding_isLagrangian edge hR s)
    (actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
    (selectedHeight_outgoing_finite G hRef upper hUpper edge W
      (Fact.out (p := R < 1 / 8)) a hFinite s)
  intro g p q hp hq
  exact retained_outgoing_tangent_isCompl G φ edge hR W hRef upper hUpper a hEnd s p q
    (hp.trans hq.symm)

/-- Every strip in the full original two-ended incoming carrier receives
the same genuine construction.  This includes strips between the two distinct
incoming components, not only strips confined to an individual end fibre. -/
theorem incoming_uniform_sections
  (hEnd : ∀ i : Finset E × Bool,
    NondegenerateChordEndpoints (I₀ := IV) (I₁ := nativeStageModel i.1)
      (originalHeightData hRef upper hUpper a i)
      (vertexBraneParam G φ) (nativeTraceEndStageParam hR (Fact.out (p := R < 1 / 8)) edge i))
  (hFinite : ∀ i : Finset E × Bool,
    Finite (HamiltonianChord (originalHeightData hRef upper hUpper a i)
      G.vertexConstraint (range (nativeTraceEndStageParam hR
        (Fact.out (p := R < 1 / 8)) edge i))))
    (s : Finset E) (he : edge ∉ s) :
    let hprofile : ContDiff ℝ ∞ W.incomingProfile :=
      contDiff_cylindricalTestProfile W.H (-W.C - 2)
    let j₀ := lowerEmbedding G φ edge (P a) hprofile
    let j₁ := upperEmbedding edge hR s
    ∃ r > (0 : ℝ), ∃ η > (0 : ℝ), η ≤ r ∧
      ∀ {input output : HamiltonianChord (A s a) (L₀ a W.incomingProfile) (L₁ s)}
        (u : Strip (A s a) input output),
        let h₀ : ∀ t, u.map (t,chordStart) ∈ range j₀ := fun t ↦
          mixedStageCobordismRelative_mem_range_of_eq j₀
            (lowerEmbedding_range G φ edge (P a) hprofile) (u.atLower t)
        let h₁ : ∀ t, u.map (t,chordFinish) ∈ range j₁ := fun t ↦
          mixedStageCobordismRelative_mem_range_of_eq j₁
            (upperEmbedding_range edge hR s) (u.atUpper t)
        Nonempty (MixedStageCobordismRelativeUniformStripFamily RD j₀ j₁ u h₀ h₁ r η) := by
  intro hprofile j₀ j₁
  apply exists_mixedStageCobordismRelativeUniformLabelSections RD j₀ j₁
    (lowerEmbedding_range G φ edge (P a) hprofile) (upperEmbedding_range edge hR s)
    (lowerEmbedding_isLagrangian G φ edge (P a) hprofile)
    (upperEmbedding_isLagrangian edge hR s)
    (actualSharedData_hamiltonian edge hRef upper hUpper s a (R * horizontalTraceRotation.im))
    (selectedHeight_incoming_finite G hRef upper hUpper edge W
      (Fact.out (p := R < 1 / 8)) a hFinite s he)
  intro g p q hp hq
  exact retained_incoming_tangent_isCompl G φ edge hR W hRef upper hUpper a hEnd s he p q
    (hp.trans hq.symm)

end JainFirst.Pairwise.CylindricalGraphFredholm
