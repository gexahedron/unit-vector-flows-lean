module

public import JainFirst.Pairwise.TrineSpatialGluingParameterJets
public import JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Pairwise.TrineSpatialGluingParameterJets
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceWholeBackground
import all JainFirst.Analysis.BoundedOpenComposition

/-!
# Neck continuity of the complete actual coefficient background

Canonical transverse clipping makes the actual whole-strip first-jet
background continuous in neck length in the supremum norm. Its values
on the closed strip, and therefore every physical coefficient there,
are unchanged. Its closed range lies in the original closed range, so
the previously constructed coefficient domains and bounds still apply.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local notation "Point" => (ℝ × ℝ)

variable {X Y Z : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [ProperSpace Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

/-- Assembling bounded left, right and middle fields with the actual
fixed overlap weights is continuous in the supremum norm. -/
theorem continuous_spatialGluingParameterAssembly :
    Continuous (fun p : (Point →ᵇ X) × (Point →ᵇ Y) × (Point →ᵇ Z) ↦
      spatialSpliceWholeBackground p.1 p.2.1 p.2.2 0) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.mk_one
  intro p q
  apply (BoundedContinuousFunction.dist_le dist_nonneg).mpr
  intro z
  simp only [spatialSpliceWholeBackground_apply, Prod.mk_zero_zero, add_zero, sub_zero,
    Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
  exact max_le_max (BoundedContinuousFunction.dist_coe_le_dist z)
    (max_le_max (BoundedContinuousFunction.dist_coe_le_dist z)
      (BoundedContinuousFunction.dist_coe_le_dist z))

end JainFirst.Floer.V4

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512

local notation "Point" => (ℝ × ℝ)
local notation "Jets" => TrineSpatialJetFeatures
local notation "Whole" => TrineGluingWholeFeatures

local instance : ProperSpace Jets := FiniteDimensional.proper ℝ Jets
local instance : ProperSpace TrineGluingMiddleJetFeatures :=
  FiniteDimensional.proper ℝ TrineGluingMiddleJetFeatures
local instance : ProperSpace Whole := FiniteDimensional.proper ℝ Whole

variable {D : StripData trineProductForm}
  {input middle output : HamiltonianChord D globalTrine globalEquators}
  (u : Strip D middle output) (v : Strip D input middle)
  (T : StripProductTransport (trineSpatialIndexedMap u.map))
  (S : StripProductTransport (trineSpatialIndexedMap v.map))

/-- The complete actual background with the canonical extension outside
the physical closed strip. -/
@[expose] def trineSpatialGluingParameterWholeBackground
    (left right : Point →ᵇ Jets) (ℓ : ℝ) : Point →ᵇ Whole :=
  spatialGluingParameterClosedTranslate
    (trineSpatialGluingWholeBackground u v T S left right ℓ) 0

/-- Canonical clipping changes no physical coefficient value. -/
theorem trineSpatialGluingParameterWholeBackground_eq_on
    (left right : Point →ᵇ Jets) (ℓ : ℝ) {z : Point} (hz : z ∈ Floer.closedStrip) :
    trineSpatialGluingParameterWholeBackground u v T S left right ℓ z =
      trineSpatialGluingWholeBackground u v T S left right ℓ z := by
  simpa only [trineSpatialGluingParameterWholeBackground, Prod.mk_zero_zero, add_zero] using
    spatialGluingParameterClosedTranslate_eq_on
      (trineSpatialGluingWholeBackground u v T S left right ℓ) 0 hz

/-- Every closed-range domain and compact coefficient estimate for the
stored background also applies to the canonical parameter background. -/
theorem trineSpatialGluingParameterWholeBackground_closure_range
    (left right : Point →ᵇ Jets) (ℓ : ℝ) :
    closure (range (trineSpatialGluingParameterWholeBackground u v T S left right ℓ)) ⊆
      closure (range (trineSpatialGluingWholeBackground u v T S left right ℓ)) := by
  apply closure_mono
  rintro _ ⟨z, rfl⟩
  exact ⟨(z.1 + 0, (chordParameter z.2 : ℝ)), rfl⟩

private theorem trineSpatialGluingParameterWholeBackground_assembly
    (left right : Point →ᵇ Jets) (ℓ : ℝ) :
    trineSpatialGluingParameterWholeBackground u v T S left right ℓ =
      spatialSpliceWholeBackground
        (spatialGluingParameterClosedTranslate left ℓ)
        (spatialGluingParameterClosedTranslate right (-ℓ))
        (spatialSpliceMiddleBackground
          (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S) ℓ
          (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
          (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)) 0 := by
  apply BoundedContinuousFunction.ext
  intro z
  have hClamp : chordParameter (chordParameter z.2 : ℝ) = chordParameter z.2 :=
    projIcc_of_mem zero_le_one (chordParameter z.2).property
  have hClip : spatialSpliceMiddleClip (z.1, (chordParameter z.2 : ℝ)) =
      spatialSpliceMiddleClip z := by
    apply Prod.ext
    · rfl
    · change (chordParameter (chordParameter z.2 : ℝ) : ℝ) = (chordParameter z.2 : ℝ)
      rw [hClamp]
  change trineSpatialGluingWholeBackground u v T S left right ℓ
    (z.1 + 0, (chordParameter z.2 : ℝ)) = _
  simp only [trineSpatialGluingWholeBackground_apply, spatialSpliceWholeBackground_apply,
    spatialGluingParameterClosedTranslate_apply, Prod.mk_zero_zero, add_zero, sub_zero,
    Prod.mk_add_mk, Prod.mk_sub_mk,
    spatialSpliceMiddleBackground_read, hClip]
  simp only [sub_eq_add_neg]

/-- Native first-jet decay of the original two strips proves continuity
of the complete actual background with respect to neck length. -/
theorem continuous_trineSpatialGluingParameterWholeBackground
    (hCertT : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap u.map) i) (T.coords i).matrix)
    (hCertS : ∀ i, SphereStripCertifiedTails
      (stripSphereCoordinate (trineSpatialIndexedMap v.map) i) (S.coords i).matrix)
    {γ : ℝ} (hγ : 0 < γ)
    (hDecayU : ExponentialChordAsymptotics D u γ)
    (hDecayV : ExponentialChordAsymptotics D v γ)
    (aU aV : Bool → TrineProduct)
    (haU : ∀ (out : Bool) t, (if out then output else middle).val t = aU out)
    (haV : ∀ (out : Bool) t, (if out then middle else input).val t = aV out)
    (left right : Point →ᵇ Jets)
    (hLeft : ∀ z ∈ Floer.closedStrip, left z = trineSpatialResidualJetAt u.map T z)
    (hRight : ∀ z ∈ Floer.closedStrip, right z = trineSpatialResidualJetAt v.map S z) :
    Continuous (trineSpatialGluingParameterWholeBackground u v T S left right) := by
  have hL := continuous_trineSpatialGluingParameterJetBackground u T hCertT hγ hDecayU aU haU left hLeft
  have hR := (continuous_trineSpatialGluingParameterJetBackground v S hCertS hγ hDecayV aV haV right hRight).comp
    continuous_neg
  have hM := continuous_spatialGluingParameterMiddleBackground
    (trineSpatialResidualFeatureMap u.map T) (trineSpatialResidualFeatureMap v.map S)
    (contDiffOn_trineSpatialResidualFeatureMap u.map T u.smooth)
    (contDiffOn_trineSpatialResidualFeatureMap v.map S v.smooth)
  have h := continuous_spatialGluingParameterAssembly.comp (hL.prodMk (hR.prodMk hM))
  apply h.congr
  intro ℓ
  exact (trineSpatialGluingParameterWholeBackground_assembly u v T S left right ℓ).symm

end JainFirst.Pairwise.TrineAmbient
