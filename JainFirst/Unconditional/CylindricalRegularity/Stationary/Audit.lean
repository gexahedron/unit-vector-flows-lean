module

public import JainFirst.Unconditional.CylindricalRegularity.Stationary.Main
public import JainFirst.Unconditional.CylindricalRegularity.Assembly

/-!
# Audit of `CylindricalRegularity/Stationary` (agent `sta`, 5 Dec 2026)

* Enforced three-axiom guards on the closing theorem `stationaryActualRegularity` and on every public theorem of
  the package.
* `example`s: the frozen statement `StationaryActualRegularity` is proved with no hypothesis; with the bridge
  `SelectionConjugacy` it gives the package `StationaryRegularity` through the compiled
  `stationaryRegularity_of_actual`; and, applied to the retained height of the proved selector
  `exists_selectedHeight_all_finite` and actual admissible families from `exists_actualFamily` on the buffered
  window, it gives below one cap, at every stage, regularity of every stationary strip of the outgoing profile of
  **every** member, in particular of the baseline member `(Fam s).data 0`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CylindricalRegularity.Stationary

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
example : StationaryActualRegularity G φ edge hRef upper hUpper hR W :=
  stationaryActualRegularity G φ edge hRef upper hUpper hR W

/-- With the bridge `SelectionConjugacy` (agent `scj`), the compiled assembly gives the package
`StationaryRegularity`. -/
example (hC : SelectionConjugacy G φ edge hRef upper hUpper hR W) :
    StationaryRegularity G φ edge hRef upper hUpper hR W :=
  stationaryRegularity_of_actual G φ edge hRef upper hUpper hR W
    (stationaryActualRegularity G φ edge hRef upper hUpper hR W) hC

/-- **Content.** For the retained height of `exists_selectedHeight_all_finite` and actual admissible families of
`exists_actualFamily` on the buffered window: one cap; below it, at every stage and for **every** Hilbert parameter
(in particular `b = 0`, the baseline `actualSharedData`), every stationary strip of the outgoing profile is regular
in a realized native chart with the two literal embedding branes. -/
example : ∃ (a : Dart E → Vec3) (Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a),
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β → ∀ (s : Finset E) (b : HilbertParameters)
      {input output : HamiltonianChord ((Fam s).data b)
        (L₀ a (cylindricalTestProfile (W').H ((W').C + 1))) (L₁ s)}
      (u : Strip ((Fam s).data b) input output), ¬ u.Nonstationary →
      ActualStripStateRegular
        (cobordismFixedBoundary_embeddingBrane
          (lowerEmbedding G φ edge (P a (∅,false))
            (contDiff_cylindricalTestProfile (W').H ((W').C + 1))))
        (cobordismFixedBoundary_embeddingBrane (upperEmbedding edge hR s)) δ u := by
  classical
  obtain ⟨a, hEnd, hFinite, -, -⟩ :=
    exists_selectedHeight_all_finite G hRef upper hUpper edge W' φ (Fact.out (p := R < 1 / 8))
  let Fam : ∀ s : Finset E, ActualFamily W' edge hRef upper hUpper s a := fun s ↦
    Classical.choice (exists_actualFamily W' edge hRef upper hUpper s a)
  choose β hβ h using fun s : Finset E ↦
    outgoing_stationary_cap G φ edge hRef upper hUpper hR W a hEnd hFinite s (Fam s)
  let β₀ := Finset.univ.inf' (Finset.univ_nonempty (α := Finset E)) β
  refine ⟨a, Fam, β₀, (Finset.lt_inf'_iff _).2 fun s _ ↦ hβ s, fun δ hδ hδβ s b ↦ ?_⟩
  intro input output u hu
  exact h s δ hδ (hδβ.trans_le (Finset.inf'_le β (Finset.mem_univ s))) b u hu

end JainFirst.Unconditional.CylindricalRegularity.Stationary

/-! ## Enforced axiom guards -/

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.stationaryActualRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.stationaryActualRegularity

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.outgoing_stationary_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.outgoing_stationary_cap

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.incoming_stationary_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.incoming_stationary_cap

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.family_stationary_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.family_stationary_cap

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.exists_stationaryRegular_cap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.exists_stationaryRegular_cap

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.surjective_stripJetOperator_of_planes_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.surjective_stripJetOperator_of_planes_eq

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.actualStripStateRegular_of_surjective_linearization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  JainFirst.Unconditional.CylindricalRegularity.Stationary.actualStripStateRegular_of_surjective_linearization

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.centreSymbol_ae_of_constant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.centreSymbol_ae_of_constant

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.readout_line_vanish' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.readout_line_vanish

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.tracePlanes_constantFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.tracePlanes_constantFrame

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.constantFrame_common' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.constantFrame_common

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.constantFrame_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.constantFrame_profile

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.map_eq_of_not_nonstationary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.map_eq_of_not_nonstationary

/--
info: 'JainFirst.Unconditional.CylindricalRegularity.Stationary.denseRange_stripParameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CylindricalRegularity.Stationary.denseRange_stripParameter
