module

public import JainFirst.Unconditional.AutonomousContinuationWeights.CompactPhysical

/-!
# The compact evaluator on the three cylindrical ends

The generator units are the ones already obtained by restriction of the
cylindrical character. They work for every retained cylindrical parameter
and every autonomous representative on the physical compact target.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.AutonomousContinuationWeights.Compact

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.Pairwise JainFirst.Pairwise.GraphTrace JainFirst.Pairwise.GraphCoefficients
  JainFirst.Pairwise.NativeCylindricalGraph JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeCylindricalOriginalEnds
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalAlignedMembers
  CylindricalEndBlocks ContinuationBoundaryWeights

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 120000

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
  (W : NativeCylindricalTestWindow hR)

local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "EndSup" i:max => nativeTraceEndUpperSupport hR (Fact.out (p := R < 1 / 8)) edge i
local notation "hSmall" => Fact.out (p := R < 1 / 8)

/-- The outgoing restriction uses the actual transported upper support. -/
theorem cylindrical_outgoing {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (b : HilbertParameters) (f : E → Kˣ)
    {x y : HamiltonianChord (Q.data p (endIndex edge s 0)) G.vertexConstraint
      (EndSup (endIndex edge s 0))}
    (u : Strip (Q.data p (endIndex edge s 0)) x y) (hu : u.Nonstationary) :
    let q : StripModuli x y := Quotient.mk (stripTranslation x y) ⟨u,hu⟩
    retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).outgoingProfile f
        (outgoingFullModuliHomeomorph hQ W p s b q).polygonClass =
      stripWeight f (outgoingNativeTraceEndGauge hQ W p s y) *
        compactPhysicalClassWeight G φ hR hSmall edge (endIndex edge s 0) f rfl
          u.toContinuation.polygonClass *
        (stripWeight f (outgoingNativeTraceEndGauge hQ W p s x))⁻¹ := by
  intro q
  rw [physical_orbit G φ hR hSmall edge f (endIndex edge s 0) _ u hu]
  exact outgoingFullModuli_weight_eq_nativeTraceEnd hQ W p s b f q

/-- Both incoming restrictions use the original two indexed generators. -/
theorem cylindrical_incoming {K : Type} [Field K]
    (p : HilbertParameters) (s : Finset E) (he : edge ∉ s) (b : HilbertParameters) (i : Fin 2) (f : E → Kˣ)
    {x y : HamiltonianChord (Q.data p (endIndex edge s i.succ)) G.vertexConstraint
      (EndSup (endIndex edge s i.succ))}
    (u : Strip (Q.data p (endIndex edge s i.succ)) x y) (hu : u.Nonstationary) :
    let q : StripModuli x y := Quotient.mk (stripTranslation x y) ⟨u,hu⟩
    retainedMovingWeight (G := G) (φ := φ) (edge := edge) (hRef := hRef)
        (upper := upper) (hUpper := hUpper) (hR := hR) (a := a) s (WB).incomingProfile f
        (incomingFullModuliHomeomorph hQ W p s he b i q).polygonClass =
      stripWeight f (incomingNativeTraceEndGauge hQ W p s he i y) *
        compactPhysicalClassWeight G φ hR hSmall edge (endIndex edge s i.succ) f rfl
          u.toContinuation.polygonClass *
        (stripWeight f (incomingNativeTraceEndGauge hQ W p s he i x))⁻¹ := by
  intro q
  rw [physical_orbit G φ hR hSmall edge f (endIndex edge s i.succ) _ u hu]
  exact incomingFullModuli_weight_eq_nativeTraceEnd hQ W p s he b i f q

end JainFirst.Unconditional.AutonomousContinuationWeights.Compact
