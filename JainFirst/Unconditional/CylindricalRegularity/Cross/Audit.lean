module

public import JainFirst.Unconditional.CylindricalRegularity.Cross.Main
public import JainFirst.Unconditional.CylindricalRegularity.Assembly

/-!
# Audit of `CylindricalRegularity/Cross` (agent `crx`, 5 Dec 2026)

* Enforced three-axiom guards on the closing theorem `crossActualRegularity` and its main lemmas.
* `example`s: the frozen statement `CrossActualRegularity` is proved with no hypothesis; with the bridge
  `SelectionConjugacy` it gives the package `CrossRegularity` through the compiled `crossRegularity_of_actual`;
  and, applied to the retained height of the proved selector `exists_selectedHeight_all_finite` and actual
  admissible families from `exists_actualFamily` on the buffered window, it gives below the cap, at every proper
  stage, a parameter in any prescribed ball around `0` that is regular (realized native chart) for every cross strip
  of the incoming profile.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Cross

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Pairwise.GraphTrace JainFirst.NativeInterface.V2
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.CylindricalGraphBraneAttachment JainFirst.Pairwise.CylindricalGraphFredholm
  JainFirst.Pairwise.NativeCylindricalAdmissible JainFirst.Native.StripAnalysis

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

local notation "P" => originalHeightData hRef upper hUpper
local notation "L₀" a:max profile:max => cobordismFixedBoundaryLower profile
  (compactSupport edge (originalMovedLower G hRef upper hUpper a))
local notation "L₁" s:max => cobordismFixedBoundaryUpper hR (remainingStage edge s)
local notation "W'" => bufferedWindow W
local notation "IT" => 𝓘(ℝ, (ℝ × ℝ) × ℝ)

local instance : ChartedSpace ((ℝ × ℝ) × ℝ) (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas hR (Fact.out (p := R < 1 / 8))

local instance : IsManifold IT ∞ (cylindricalTrace hR) :=
  cylindricalTraceSmoothAtlas_isManifold hR (Fact.out (p := R < 1 / 8))

/-- The frozen statement, with no hypothesis. -/
example : CrossActualRegularity G φ edge hRef upper hUpper hR W :=
  crossActualRegularity G φ edge hRef upper hUpper hR W

/-- With the bridge `SelectionConjugacy` (agent `scj`), the compiled assembly gives the package
`CrossRegularity`. -/
example (hC : SelectionConjugacy G φ edge hRef upper hUpper hR W) :
    CrossRegularity G φ edge hRef upper hUpper hR W :=
  crossRegularity_of_actual G φ edge hRef upper hUpper hR W
    (crossActualRegularity G φ edge hRef upper hUpper hR W) hC

/-- **Content.** For the retained height of `exists_selectedHeight_all_finite` and actual admissible families of
`exists_actualFamily` on the buffered window: a cap; below it, at every proper stage and in every ball around
`0`, one parameter `b` whose member `(Fam s).data b` is regular (realized native chart) at every cross strip of
the incoming profile. -/
example : ∃ (a : Dart E → Vec3) (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ s : Finset E, edge ∉ s → ∀ ε > (0 : ℝ),
      ∃ b : HilbertParameters, ‖b‖ < ε ∧
        ∀ {input output : HamiltonianChord ((Fam s).data b)
            (L₀ a (cylindricalTestProfile (W').H (-(W').C - 2))) (L₁ s)}
          (u : Strip ((Fam s).data b) input output), StripClass.cross.mem u →
          ActualStripStateRegular
            (cobordismFixedBoundary_embeddingBrane
              (lowerEmbedding G φ edge (P a (∅,false))
                (contDiff_cylindricalTestProfile (W').H (-(W').C - 2))))
            (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  obtain ⟨a, hEnd, hFinite, -, -⟩ :=
    exists_selectedHeight_all_finite G hRef upper hUpper edge W' φ (Fact.out (p := R < 1 / 8))
  let Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a := fun s ↦
    Classical.choice (exists_actualFamily W' edge hRef upper hUpper s a)
  obtain ⟨β, hβ, h⟩ := crossActualRegularity G φ edge hRef upper hUpper hR W a hEnd hFinite Fam
  refine ⟨a, Fam, β, hβ, fun δ hδ hδβ s hs ε hε ↦ ?_⟩
  obtain ⟨b, hb, hball⟩ := (dense_of_mem_residual ((h δ hδ hδβ).2 s hs)).exists_mem_open isOpen_ball
    ⟨0, mem_ball_self hε⟩
  refine ⟨b, by simpa only [mem_ball_iff_norm, sub_zero] using hball, fun {input output} u hu ↦ ?_⟩
  exact hb u hu

end JainFirst.Unconditional.CylindricalRegularity.Cross

/-! ## Enforced axiom guards -/

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.crossActualRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.crossActualRegularity

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_cross_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_cross_residual

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.family_jointSection_of_fredholm' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.family_jointSection_of_fredholm

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_physicalSections' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_physicalSections

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_chord_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_chord_start

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_cross_heights' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.incoming_cross_heights

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.outgoing_samePlanarEnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.outgoing_samePlanarEnd

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.residual_cross_of_atlas' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.residual_cross_of_atlas

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.family_incoming_chord_protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.family_incoming_chord_protected

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Cross.samePlanarEnd_of_outgoing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Cross.samePlanarEnd_of_outgoing
