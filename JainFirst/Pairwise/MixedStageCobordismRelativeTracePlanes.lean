module

public import JainFirst.Pairwise.MixedStageCobordismRelativeComplexFrame
public import JainFirst.Pairwise.MixedStageCobordismRelativeLabelledMaslovCore
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Pairwise.MixedStageCobordismRelativeDeterminantCore

/-!
# Exact physical trace-plane readout on the determinant core

Push the literal pulled-back weighted trace spaces through the fixed
complex model and the native centre frame. The result is the actual
embedded tangent used for the corresponding determinant ray. No
boundary-plane equality with a substitute atlas is needed.
-/

public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 135000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "edge" d:max => (ite (d = true) chordFinish chordStart)

local instance mixedStageCobordismRelativeTracePlanesChartedSpaceInst : ChartedSpace (Fₘ D) ((ℂ × RiemannSphereProduct) × (D → OnePoint ℂ)) :=
  prodChartedSpace (ℂ × (ℂ × ℂ)) (ℂ × RiemannSphereProduct) (D → ℂ) (D → OnePoint ℂ)

variable {u : C(Square, (Xₘ D))}
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
  (e : (Rₘ D) ≃L[ℝ] (Fₘ D)) (he : mixedStageCobordismRelativeRoundReadout D F e)

local notation "Φ" => mixedStageCobordismRelativeComplexFrame D F e he

section Geometry

variable {E H N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace N] [ChartedSpace H N]

/-- At the original carrier point the exact real trace-plane pullback and the
forward complex chart pushforward recover the same physical tangent. -/
theorem mixedStageCobordismRelativeComplexFrame_map_embedding
    (j : SmoothEmbedding I (Iₘ D) ∞ N (Xₘ D)) (p : N) (q : Square) (hp : j p = u q) :
    ((((mfderiv I (Iₘ D) j p).range.comap
       (show (Rₘ D) →ₗ[ℝ] (Rₘ D) from (F.frame q).toLinearMap)).map e.toLinearMap).map
       (((Φ) q).toLinearMap.restrictScalars ℝ)) =
      mixedStageCobordismRelativeEmbeddedTangent D j p := by
  let C := mixedStageCobordismRelativeComplexCoordinates D
  have hm : (((Φ) q).toLinearMap.restrictScalars ℝ).comp e.toLinearMap =
      (show (Rₘ D) →ₗ[ℝ] (Fₘ D) from ((F.frame q).trans
        (C.mfderivToContinuousLinearEquiv (by simp) (u q))).toLinearMap) := by
    apply LinearMap.ext
    intro x
    change (Φ) q (e x) = C.mfderivToContinuousLinearEquiv (by simp) (u q) (F.frame q x)
    rw [mixedStageCobordismRelativeComplexFrame_apply, e.symm_apply_apply]
    rfl
  rw [← Submodule.map_comp, hm]
  unfold mixedStageCobordismRelativeEmbeddedTangent
  exact mixedStageCobordismRelativeFrame_map_actualTangent j C p hp (F.frame q)

end Geometry

section Trace

variable {E₀ H₀ N₀ E₁ H₁ N₁ : Type}
  [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ E₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))
  {L₀ L₁ : Set (Xₘ D)}
  (C : MixedStageCobordismRelativeSections D (stripLabels L₀ L₁))
  (hC₀ : ∀ x (hx : j₀ x ∈ L₀), C.plane false ⟨j₀ x, hx⟩ =
    mixedStageCobordismRelativeEmbeddedTangent D j₀ x)
  (hC₁ : ∀ x (hx : j₁ x ∈ L₁), C.plane true ⟨j₁ x, hx⟩ =
    mixedStageCobordismRelativeEmbeddedTangent D j₁ x)

include hC₀ hC₁ in
/-- Both actual physical curved boundary trace planes supply exactly their
own labelled determinant rays, read via the original centre differential. -/
theorem mixedStageCobordismRelativeComplexFrame_map_tracePlane
    (hu₀ : ∀ s, u (s, chordStart) ∈ L₀) (hu₁ : ∀ s, u (s, chordFinish) ∈ L₁)
    (hu₀' : ∀ s, u (s, chordStart) ∈ range j₀) (hu₁' : ∀ s, u (s, chordFinish) ∈ range j₁)
    (b : Bool) (s : ℝ) :
    (((cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame hu₀' hu₁' b s).map
       e.toLinearMap).map (((Φ) (stripParameter s, edge b)).toLinearMap.restrictScalars ℝ)) =
      C.plane b ⟨u (stripParameter s, edge b), by cases b <;> first | exact hu₀ _ | exact hu₁ _⟩ := by
  cases b
  · let x := (hu₀' (stripParameter s)).choose
    have hx : j₀ x = u (stripParameter s, chordStart) := (hu₀' (stripParameter s)).choose_spec
    have hmem : j₀ x ∈ L₀ := hx.symm ▸ hu₀ _
    change ((((mfderiv I₀ (Iₘ D) j₀ x).range.comap
      (show (Rₘ D) →ₗ[ℝ] (Rₘ D) from (F.frame (stripParameter s, chordStart)).toLinearMap)).map
      e.toLinearMap).map (((Φ) (stripParameter s, chordStart)).toLinearMap.restrictScalars ℝ)) =
      C.plane false ⟨u (stripParameter s, chordStart), hu₀ _⟩
    rw [mixedStageCobordismRelativeComplexFrame_map_embedding D F e he j₀ x _ hx, ← hC₀ x hmem]
    congr 1
    exact Subtype.ext hx
  · let x := (hu₁' (stripParameter s)).choose
    have hx : j₁ x = u (stripParameter s, chordFinish) := (hu₁' (stripParameter s)).choose_spec
    have hmem : j₁ x ∈ L₁ := hx.symm ▸ hu₁ _
    change ((((mfderiv I₁ (Iₘ D) j₁ x).range.comap
      (show (Rₘ D) →ₗ[ℝ] (Rₘ D) from (F.frame (stripParameter s, chordFinish)).toLinearMap)).map
      e.toLinearMap).map (((Φ) (stripParameter s, chordFinish)).toLinearMap.restrictScalars ℝ)) =
      C.plane true ⟨u (stripParameter s, chordFinish), hu₁ _⟩
    rw [mixedStageCobordismRelativeComplexFrame_map_embedding D F e he j₁ x _ hx, ← hC₁ x hmem]
    congr 1
    exact Subtype.ext hx

include he hC₀ hC₁ in
/-- Each physical plane now has an actual complex basis readout. The
pointwise boundary-phase test is not a vacuous inference from possibly
non-real planes. -/
theorem exists_mixedStageCobordismRelativeTraceBasis
    (hu₀ : ∀ s, u (s, chordStart) ∈ L₀) (hu₁ : ∀ s, u (s, chordFinish) ∈ L₁)
    (hu₀' : ∀ s, u (s, chordStart) ∈ range j₀) (hu₁' : ∀ s, u (s, chordFinish) ∈ range j₁)
    (b : Bool) (s : ℝ) :
    ∃ A : (Fₘ D) ≃L[ℂ] (Fₘ D), (mixedStageCobordismRelativeReference D).map
        (A.toLinearMap.restrictScalars ℝ) =
      (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame hu₀' hu₁' b s).map e.toLinearMap := by
  let V := (Φ) (stripParameter s, edge b)
  let Q := (cobordismFixedBoundaryTracePlanes j₀ j₁ u F.frame hu₀' hu₁' b s).map e.toLinearMap
  have hQ : IsComplexRealForm Q := by
    apply ((V.toLinearEquiv.restrictScalars ℝ).isMaximalTotallyReal_map_iff ?_).mp
    · change IsComplexRealForm (Q.map (V.toLinearMap.restrictScalars ℝ))
      rw [show Q.map (V.toLinearMap.restrictScalars ℝ) = C.plane b
        ⟨u (stripParameter s, edge b), by cases b <;> first | exact hu₀ _ | exact hu₁ _⟩ from
        mixedStageCobordismRelativeComplexFrame_map_tracePlane D F e he j₀ j₁ C hC₀ hC₁ hu₀ hu₁ hu₀' hu₁' b s]
      exact C.realForm b _
    · apply LinearMap.ext
      intro z
      exact (V.map_smul Complex.I z).symm
  obtain ⟨A,hA⟩ := (mixedStageCobordismRelativeReference_isRealForm D).exists_linearEquiv_map_eq hQ
  exact ⟨A.toContinuousLinearEquiv, hA⟩

end Trace

end JainFirst.Pairwise
