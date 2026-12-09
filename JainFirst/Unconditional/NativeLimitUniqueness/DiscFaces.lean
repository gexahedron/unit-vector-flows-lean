module

public import JainFirst.Unconditional.DiscNativeConvergence.Main
public import JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.Unconditional.DiscFaceBuildings.Face
import all JainFirst.Floer.GeometricCounts
import all JainFirst.Floer.V2.Bubbling
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass

/-!
# Identifying the original marked disc face from an affine comparison

This is the geometric quotient step of designated native-limit uniqueness.
It uses the original normalized representative of each face and the actual
positive affine change of half-plane coordinate. Both the integral relative
class and the marked disc quotient are recovered from that comparison.

The comparison and equality of sides are hypotheses of this intermediate
lemma. Constructing them from two native limit readings remains the analytic
part of the uniqueness action; this file does not assume uniqueness of the
ambient `FullBuilding` carrier.
-/

@[expose] public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open JainFirst.Floer JainFirst.NativeInterface.V2
  JainFirst.Unconditional.DiscFaceBuildings
  JainFirst.Unconditional.DiscNativeConvergence
  JainFirst.NativeDiscFacePreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The published positive affine disc gauge has precisely the intended
half-plane formula, including finite boundary points. -/
theorem affineGauge_standardCayley (f : BoundaryAffine) {z : ℂ} (hz : 0 ≤ z.im) :
    f.gauge.toFun (standardCayley z) =
      standardCayley ((f.scale : ℂ) * z + f.offset) := by
  exact f.gauge_cayley hz

section Fibre

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M} {J : SmoothAlmostComplexStructure I M}
  {μ : DiscClass L → ℤ} {p : L}

/-- Comparing the normalized half-plane maps by an actual positive affine
change identifies the complete original evaluation-fibre elements. There is
no supplied equality of relative classes or marked quotient points. -/
theorem fibre_eq_of_affine_read
    {a b : MaslovTwoEvaluationFiber J μ p}
    (v : NormalizedRep a) (w : NormalizedRep b) (f : BoundaryAffine)
    (hread : ∀ z : ℂ, 0 ≤ z.im →
      v.val.map.val (standardCayley z) =
        w.val.map.val (standardCayley ((f.scale : ℂ) * z + f.offset))) :
    a = b := by
  have heq : EqOn v.val.map.val (w.val.map.val ∘ f.gauge.toFun) closedDisc := by
    intro z hz
    by_cases h1 : z = 1
    · subst z
      change v.val.map.val 1 = w.val.map.val (f.gauge.toFun 1)
      rw [f.gauge_one, normalizedRep_apply_one v, normalizedRep_apply_one w]
    · obtain ⟨ζ, hζ, hζz⟩ := exists_cayleyMap_eq hz h1
      change standardCayley ζ = z at hζz
      rw [← hζz]
      change v.val.map.val (standardCayley ζ) =
        w.val.map.val (f.gauge.toFun (standardCayley ζ))
      rw [affineGauge_standardCayley f hζ]
      exact hread ζ hζ
  obtain ⟨⟨B, hB⟩, q⟩ := a
  obtain ⟨⟨B', hB'⟩, q'⟩ := b
  have hBB : B = B' := by
    have hcl : v.val.map.val.relClass = (w.val.map.val.reparametrize f.gauge).relClass :=
      V4.disc_relClass_eq_of_eqOn heq
    rw [Disc.relClass_reparametrize] at hcl
    exact v.val.class_eq.symm.trans (hcl.trans w.val.class_eq)
  subst hBB
  have hq : q.val = q'.val := by
    rw [← v.property.1, ← w.property.1]
    refine Quotient.sound ⟨f.gauge, heq, fun i ↦ ?_⟩
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change f.gauge.toFun (v.val.mark 0 : ℂ) = (w.val.mark 0 : ℂ)
    rw [v.property.2, w.property.2, f.gauge_one]
  obtain rfl : q = q' := Subtype.ext hq
  rfl

end Fibre

section Face

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : NativeInterface.Geometry (form := form) L}
  {J : O → SmoothAlmostComplexStructure I M}
  {μ : ∀ a, DiscClass (L a) → ℤ}

/-- The same side and an affine comparison of the actual retained disc
readings determine the original native stationary-bubble face itself. -/
theorem face_eq_of_affine_read {a b : O} {input z : D.Generators a b}
    (f g : Floer.V2.StationaryBubbleAt D J μ a b input z)
    (hside : faceUpper f = faceUpper g) (A : BoundaryAffine)
    (hread : ∀ ζ : ℂ, 0 ≤ ζ.im →
      faceDiscRead f ζ = faceDiscRead g ((A.scale : ℂ) * ζ + A.offset)) :
    f = g := by
  rcases f with ⟨f | f, hf⟩ <;> rcases g with ⟨g | g, hg⟩
  · have hfg : f = g := fibre_eq_of_affine_read (normalizedOut f) (normalizedOut g) A hread
    subst hfg
    rfl
  · cases hside
  · cases hside
  · have hfg : f = g := fibre_eq_of_affine_read (normalizedOut f) (normalizedOut g) A hread
    subst hfg
    rfl

end Face

end JainFirst.Unconditional.NativeLimitUniqueness
