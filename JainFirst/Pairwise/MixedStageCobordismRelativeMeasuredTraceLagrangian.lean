module

public import JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex
import all JainFirst.Pairwise.CobordismFixedBoundaryNativeTube
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualMeasuredIndex
import all TauCeti.Geometry.Symplectic.Lagrangian.Manifold

/-!
# Every finite actual measured trace plane is Lagrangian

In the orthonormal complex measurement of the same original physical frame,
the literal derivative range of the actual boundary embedding transports to
the exact native weighted trace plane. This supplies the geometric
Lagrangian field required by the measured relative index, independently
of how a smooth projector or analytic Fredholm comparison is obtained.
-/

public noncomputable section

open Bundle Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

variable {u : C(Square, (Xₘ D))}
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
  {n : ℕ} (e : (Rₘ D) ≃L[ℝ] H n) (Ω : SymplecticForm (H n))
  {σ : SmoothTwoForm (Iₘ D) (Xₘ D)} (hσ : σ.IsNondegenerate)
  (hΩ : ∀ x y, (inner ℂ x y).im = Ω x y)
  (hω : ∀ (q : Square) x y, (inner ℂ (e x) (e y)).im = σ.eval₂ (u q) (F.frame q x) (F.frame q y))

include hΩ hω in
/-- The measured form is the transport of the actual local form, at any
point of the original compactified strip. -/
theorem mixedStageCobordismRelativeMeasuredForm_eq_transport (q : Square) :
    (hσ.symplecticFormAt (u q)).transport ((F.frame q).symm.trans e).toLinearEquiv = Ω := by
  let E := ((F.frame q).symm.trans e).toLinearEquiv
  have hE (x : Rₘ D) : E.symm (e x) = F.frame q x := by
    change F.frame q (e.symm (e x)) = _
    rw [e.symm_apply_apply]
  apply SymplecticForm.toBilinForm_injective
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  change (hσ.symplecticFormAt (u q)).transport E x y = Ω x y
  obtain ⟨x, rfl⟩ := e.surjective x
  obtain ⟨y, rfl⟩ := e.surjective y
  rw [SymplecticForm.transport_apply, hE, hE]
  exact (SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply hσ _ _ _).trans
    ((hω q x y).symm.trans (hΩ _ _))

section Embedding

variable {B K N : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace K] {I : ModelWithCorners ℝ B K} [TopologicalSpace N] [ChartedSpace K N]
  (j : SmoothEmbedding I (Iₘ D) ∞ N (Xₘ D))

include hΩ hω in
/-- The actual Lagrangian embedding gives the Lagrangian trace after the
same native frame pullback and the fixed Euclidean readout. -/
theorem mixedStageCobordismRelativeMeasuredEmbeddingPlane_isLagrangian
    (hL : hσ.IsLagrangianEmbedding I j) {p : N} {q : Square} (hp : j p = u q) :
    Ω.IsLagrangian (((mfderiv I (Iₘ D) j p).range.comap
      (F.frame q).toLinearEquiv.toLinearMap).map e.toLinearMap) := by
  let E := ((F.frame q).symm.trans e).toLinearEquiv
  have hL₀ : (hσ.symplecticFormAt (u q)).IsLagrangian (mfderiv I (Iₘ D) j p).range := by
    rw [← hp]
    have h := hL.isLagrangianMap
    unfold SmoothTwoForm.IsNondegenerate.IsLagrangianMap at h
    exact h p
  have hQ : Ω.IsLagrangian ((mfderiv I (Iₘ D) j p).range.map E.toLinearMap) := by
    rw [← mixedStageCobordismRelativeMeasuredForm_eq_transport D F e Ω hσ hΩ hω q]
    exact hL₀.map_transport
  rw [Submodule.comap_equiv_eq_map_symm (F.frame q).toLinearEquiv, ← Submodule.map_comp]
  exact hQ

end Embedding

variable {B₀ B₁ H₀ H₁ N₀ N₁ : Type}
  [NormedAddCommGroup B₀] [NormedSpace ℝ B₀] [NormedAddCommGroup B₁] [NormedSpace ℝ B₁]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ B₀ H₀}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ B₁ H₁}
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  (j₀ : SmoothEmbedding I₀ (Iₘ D) ∞ N₀ (Xₘ D)) (j₁ : SmoothEmbedding I₁ (Iₘ D) ∞ N₁ (Xₘ D))

include hΩ hω in
/-- The exact measured plane field of the original physical strip is
Lagrangian at every interior longitudinal coordinate on both literal sides. -/
theorem mixedStageCobordismRelativeMeasuredTracePlanes_isLagrangian
    (hL₀ : hσ.IsLagrangianEmbedding I₀ j₀) (hL₁ : hσ.IsLagrangianEmbedding I₁ j₁)
    (hu₀ : ∀ s, u (s, chordStart) ∈ range j₀) (hu₁ : ∀ s, u (s, chordFinish) ∈ range j₁)
    (b : Bool) (s : ℝ) :
    Ω.IsLagrangian (mixedStageCobordismRelativeMeasuredTracePlanes D j₀ j₁ F e hu₀ hu₁ b s) := by
  unfold mixedStageCobordismRelativeMeasuredTracePlanes
  cases b
  · let pt := (hu₀ (stripParameter s)).choose
    have hp : j₀ pt = u (stripParameter s, chordStart) := (hu₀ (stripParameter s)).choose_spec
    change Ω.IsLagrangian (((mfderiv I₀ (Iₘ D) j₀ pt).range.comap
      (F.frame (stripParameter s, chordStart)).toLinearEquiv.toLinearMap).map e.toLinearMap)
    exact mixedStageCobordismRelativeMeasuredEmbeddingPlane_isLagrangian D F e Ω hσ hΩ hω j₀ hL₀ hp
  · let pt := (hu₁ (stripParameter s)).choose
    have hp : j₁ pt = u (stripParameter s, chordFinish) := (hu₁ (stripParameter s)).choose_spec
    change Ω.IsLagrangian (((mfderiv I₁ (Iₘ D) j₁ pt).range.comap
      (F.frame (stripParameter s, chordFinish)).toLinearEquiv.toLinearMap).map e.toLinearMap)
    exact mixedStageCobordismRelativeMeasuredEmbeddingPlane_isLagrangian D F e Ω hσ hΩ hω j₁ hL₁ hp

end JainFirst.Pairwise
