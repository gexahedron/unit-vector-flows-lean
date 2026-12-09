module

public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphStageNativeStableArea
import all JainFirst.Pairwise.NativeStageActualArea
import all JainFirst.Pairwise.NativeGraphVertexActualArea

/-!
# Physical energy of the original graph vertex stable tree

The original sphere component has the same ambient integral class before
its two literal relative projections. The graph degree normalization
identifies their physical integration pairings. Thus the original native
vertex tree's energy is computed by its own total full relative class.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise.GraphCoefficients

open Floer Floer.V4 NativeVertexArea NativeStageArea

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

local notation "Zₘ" => ModuleCat.of ℤ ℤ

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The two original relative integration pairings read the same
physical area of the same original full ambient integral class. -/
theorem graphVertexNativeArea_absolute_eq_stageArea (s : Finset E)
    (A : IntegralSecondHomology (Dart E → UnitSphere)) :
    nativeVertexSupportArea G φ ((vertexPair G).singularHomologyπ Zₘ 2 A) =
      nativeStageSupportArea s ((stagePair s).singularHomologyπ Zₘ 2 A) := by
  rw [nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees,
    nativeStageSupportArea_eq_two_pi_mul_sum_stageDegrees]
  have hv := ConcreteCategory.congr_hom (vertexDegrees_absolute G φ) A
  have hs := ConcreteCategory.congr_hom (stageDegrees_absolute s) A
  change vertexDegrees G φ ((vertexPair G).singularHomologyπ Zₘ 2 A) = ambientDegrees A at hv
  change stageDegrees s ((stagePair s).singularHomologyπ Zₘ 2 A) = ambientDegrees A at hs
  rw [hv, hs]

variable {J : SmoothAlmostComplexStructure (sphereProductModel (Dart E))
  (Dart E → UnitSphere)}

/-- The physical area of the original sphere equals its existing
stable-component full relative class pairing, with the original oriented
sphere fundamental class and no replacement representative. -/
theorem graphVertexNativeSphere_area_eq_relativeArea (u : HolomorphicSphere J) :
    u.area (sphereProductForm (Dart E)) =
      nativeVertexSupportArea G φ (StableDiscComponent.sphere (L := G.vertexConstraint) u).relClass := by
  rw [NativeGraphStage.sphere_area_eq_relativeArea (∅ : Finset E)]
  exact (graphVertexNativeArea_absolute_eq_stageArea G φ ∅ _).symm

/-- Both original component types have their physical area computed by
the actual vertex support pairing of their unchanged full relative class. -/
theorem graphVertexNativeComponent_area_eq_relativeArea
    (c : StableDiscComponent G.vertexConstraint J) :
    c.area (sphereProductForm (Dart E)) = nativeVertexSupportArea G φ c.relClass := by
  cases c with
  | disc d =>
    change d.val.area (sphereProductForm (Dart E)) = nativeVertexSupportArea G φ d.val.relClass
    rw [graphVertexDisc_area G φ, nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees]
  | sphere u => exact graphVertexNativeSphere_area_eq_relativeArea G φ u

/-- The actual original component sum equals physical integration of
the same original total relative class, without a conservation premise. -/
theorem graphVertexNativeTree_energy_eq_relativeArea
    (T : MarkedDiscTree G.vertexConstraint J) :
    T.energy (sphereProductForm (Dart E)) = nativeVertexSupportArea G φ T.relClass := by
  rw [MarkedDiscTree.energy, MarkedDiscTree.relClass, map_sum]
  exact Finset.sum_congr rfl fun v _ ↦
    graphVertexNativeComponent_area_eq_relativeArea G φ (T.component v)

/-- The original vertex tree has physical energy `π` times its actual
squared tangent determinant winding on its original total class. -/
theorem graphVertexNativeTree_energy_eq_pi_maslov
    (T : MarkedDiscTree G.vertexConstraint J) :
    T.energy (sphereProductForm (Dart E)) =
      Real.pi * (mixedStageDiscMaslov G φ none T.relClass : ℝ) := by
  rw [graphVertexNativeTree_energy_eq_relativeArea G φ,
    nativeVertexSupportArea_eq_two_pi_mul_sum_vertexDegrees,
    mixedStageDiscMaslov_none_eq_two_sum_vertexDegrees]
  push_cast
  ring

/-- Actual native total Maslov two is equivalent to physical total
energy `2π` for the original graph vertex stable-tree carrier. -/
theorem graphVertexNativeTree_maslov_two_iff_energy_two_pi
    (T : MarkedDiscTree G.vertexConstraint J) :
    mixedStageDiscMaslov G φ none T.relClass = 2 ↔
      T.energy (sphereProductForm (Dart E)) = 2 * Real.pi := by
  rw [graphVertexNativeTree_energy_eq_pi_maslov G φ]
  constructor
  · intro h
    rw [h]
    push_cast
    ring
  · intro h
    have hR : (mixedStageDiscMaslov G φ none T.relClass : ℝ) = 2 := by
      nlinarith [Real.pi_pos]
    exact_mod_cast hR

end JainFirst.Pairwise.GraphCoefficients
