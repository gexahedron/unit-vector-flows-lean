module

public import JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients
import all JainFirst.Pairwise.MixedStageCompatibleCoreSpatialCoefficients

/-! Pointwise finite coefficients for the literal measured ordinary row.
Both derivative slots are already scaled; the same scalar multiplies the
original Hamiltonian vector field without introducing an inverse scale. -/

@[expose] public noncomputable section

open Manifold TauCeti
open scoped ContDiff Manifold Matrix.Norms.Operator
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise

namespace JainFirst.Unconditional.DiscNonlinear

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- All finite ordinary coefficient data: the literal background and two
scaled connection derivatives, physical scale and fibre displacement. -/
abbrev NativeDiscScaledSpatialInput (E : Type) :=
  (RoundGraphSpatialJetFeatures E × ℝ) × (Dart E → EuclideanSpace ℝ (Fin 2))

variable {E : Type}

/-- The original ambient coefficient domain reads only these slots. -/
def nativeDiscScaledSpatialPrimary (q : NativeDiscScaledSpatialInput E) :
    RoundGraphSpatialFeature E × (Dart E → EuclideanSpace ℝ (Fin 2)) :=
  (q.1.1.1,q.2)

variable {V : Type} [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (axes : Dart E → Vec3)
  {s : Finset E} (u : MixedStageCompatibleCoreMap G s)
  (J : ContMDiffAlmostComplexStructureFamily (sphereProductModel (Dart E))
    (Dart E → UnitSphere) 𝓘(ℝ) ℝ ⊤)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

/-- The principal linear map reads the same physical primary point. -/
def nativeDiscScaledSpatialPrincipal (q : NativeDiscScaledSpatialInput E) :=
  JainFirst.Pairwise.mixedStageCompatibleCoreSpatialPrincipal G φ axes u J
    (show RoundGraphSpatialJetFeatures E × (Dart E → EuclideanSpace ℝ (Fin 2)) from (q.1.1,q.2))

/-- The original drift in the measured source frame. At scale zero this
is still a finite well-defined expression, not an inverse scale limit. -/
def nativeDiscScaledSpatialZeroth (q : NativeDiscScaledSpatialInput E) :
    Dart E → EuclideanSpace ℝ (Fin 2) :=
  let j : RoundGraphSpatialJetFeatures E := q.1.1
  let a : ℝ := q.1.2
  let x : RoundGraphSpatialFeature E × (Dart E → EuclideanSpace ℝ (Fin 2)) :=
    nativeDiscScaledSpatialPrimary (E := E) q
  let Dₕ : RoundGraphSpatialFeature E →L[ℝ] (Dart E → Vec3) :=
    JainFirst.Pairwise.mixedStageCompatibleCoreSpatialHorizontal G φ axes u x
  let Jₐ : (Dart E → Vec3) →L[ℝ] (Dart E → Vec3) :=
    JainFirst.Pairwise.mixedStageCompatibleCoreSpatialComplex G φ axes u J x
  let H₀ : Dart E → Vec3 :=
    JainFirst.Floer.V4.spatialAmbientHeightField (Dart E) axes
      (JainFirst.Pairwise.mixedStageCompatibleCoreSpatialAmbient G φ axes u x)
  JainFirst.Pairwise.mixedStageCompatibleCoreSpatialRead G φ axes u x
    (Dₕ j.2.1 + Jₐ (Dₕ j.2.2 - a • H₀))

/-- The principal formula does not use the derivative slots. -/
theorem nativeDiscScaledSpatialPrincipal_eq (a : ℝ) (j : RoundGraphSpatialJetFeatures E)
    (v : Fibre) :
    nativeDiscScaledSpatialPrincipal G φ axes u J
      (show NativeDiscScaledSpatialInput E from (((j.1, (a • j.2.1,a • j.2.2)),a),v)) =
      mixedStageCompatibleCoreSpatialPrincipal G φ axes u J (j,v) := by
  rfl

/-- Exact multiplication of the original physical drift, including H. -/
theorem nativeDiscScaledSpatialZeroth_eq (a : ℝ) (j : RoundGraphSpatialJetFeatures E)
    (v : Fibre) :
    nativeDiscScaledSpatialZeroth G φ axes u J
      (show NativeDiscScaledSpatialInput E from (((j.1, (a • j.2.1,a • j.2.2)),a),v)) =
      a • mixedStageCompatibleCoreSpatialZerothResidual G φ axes u J (j,v) := by
  unfold nativeDiscScaledSpatialZeroth mixedStageCompatibleCoreSpatialZerothResidual
    nativeDiscScaledSpatialPrimary roundGraphSpatialPrimary
  simp only [map_smul, ← smul_sub, ← smul_add]

/-- info: 'JainFirst.Unconditional.DiscNonlinear.nativeDiscScaledSpatialPrincipal_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeDiscScaledSpatialPrincipal_eq

/-- info: 'JainFirst.Unconditional.DiscNonlinear.nativeDiscScaledSpatialZeroth_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nativeDiscScaledSpatialZeroth_eq

end JainFirst.Unconditional.DiscNonlinear
