module

public import JainFirst.Pairwise.MixedStageCobordismRelativeComplexFrame
public import JainFirst.Native.StripAnalysis.StripUnitaryEndNormalization

/-!
# The same actual point gives one comparison for both native end planes

The two original physical centre frames are compared at the same target
point. In compatible symplectically normalized round coordinates the
comparison is an actual unitary, not a separately supplied match of the
two real planes. Its action reads any original tangent subspace, and
hence both literal carrier tangents at once.
-/

public noncomputable section

open Bundle Function Manifold Matrix Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 140000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "Iₘ" D:max => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2))) (sphereProductModel D))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

variable {u v : C(Square, (Xₘ D))}
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
  (G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) v)
  (q r : Square)

/-- Read the first actual tangent vector in the second physical frame.
The comparison is used geometrically when the two points coincide. -/
@[expose] def mixedStageCobordismRelativeRealComparison : (Rₘ D) ≃L[ℝ] (Rₘ D) :=
  (show (Rₘ D) ≃L[ℝ] (Rₘ D) from F.frame q).trans (show (Rₘ D) ≃L[ℝ] (Rₘ D) from (G.frame r).symm)

local notation "B" => mixedStageCobordismRelativeRealComparison D F G q r

theorem mixedStageCobordismRelativeRealComparison_apply (x : (Rₘ D)) :
    (G.frame r ((B) x) : (Rₘ D)) = F.frame q x := by
  change G.frame r ((G.frame r).symm (F.frame q x)) = _
  rw [(G.frame r).apply_symm_apply]

/-- Fixed complex model conversion, retaining the underlying real frame. -/
@[expose] def mixedStageCobordismRelativeEndpointRealReadout {n : ℕ}
    (a : H n ≃L[ℂ] (Fₘ D)) : H n ≃L[ℝ] (Fₘ D) where
  toLinearEquiv := a.toLinearEquiv.restrictScalars ℝ
  continuous_toFun := a.continuous
  continuous_invFun := a.symm.continuous

variable {n : ℕ} (e f : (Rₘ D) ≃L[ℝ] H n) (a b : H n ≃L[ℂ] (Fₘ D))
  (he : mixedStageCobordismRelativeRoundReadout D F (e.trans (mixedStageCobordismRelativeEndpointRealReadout D a)))
  (hf : mixedStageCobordismRelativeRoundReadout D G (f.trans (mixedStageCobordismRelativeEndpointRealReadout D b)))

local notation "Φ" => mixedStageCobordismRelativeComplexFrame D F (e.trans (mixedStageCobordismRelativeEndpointRealReadout D a)) he
local notation "Ψ" => mixedStageCobordismRelativeComplexFrame D G (f.trans (mixedStageCobordismRelativeEndpointRealReadout D b)) hf

include he hf in
/-- The measured comparison is genuinely complex-linear in the two round
models, with its point values read from the actual real centre frames. -/
theorem exists_mixedStageCobordismRelativeComplexComparison
    (hq : u q = v r) :
    ∃ U : H n ≃L[ℂ] H n, ∀ x : (Rₘ D), U (e x) = f ((B) x) := by
  let U := ((a.trans ((Φ) q)).trans ((Ψ) r).symm).trans b.symm
  refine ⟨U, fun x ↦ ?_⟩
  apply (b.trans ((Ψ) r)).injective
  change (Ψ) r (b (b.symm (((Ψ) r).symm ((Φ) q (a (e x)))))) =
    (Ψ) r (b (f ((B) x)))
  rw [b.apply_symm_apply, ((Ψ) r).apply_symm_apply,
    mixedStageCobordismRelativeComplexFrame_apply, mixedStageCobordismRelativeComplexFrame_apply]
  change mixedStageCobordismRelativeComplexCoordinateFrame D (u q)
      (F.frame q (e.symm (a.symm (a (e x))))) =
    mixedStageCobordismRelativeComplexCoordinateFrame D (v r)
      (G.frame r (f.symm (b.symm (b (f ((B) x))))))
  rw [a.symm_apply_apply, e.symm_apply_apply, b.symm_apply_apply, f.symm_apply_apply,
    mixedStageCobordismRelativeRealComparison_apply, hq]

include he hf in
/-- At the same native chord point the literal measured comparison is unitary.
The form is evaluated on the two genuine original frame images. -/
theorem exists_mixedStageCobordismRelativeUnitaryComparison
    (hq : u q = v r) (σ : SmoothTwoForm (Iₘ D) (Xₘ D))
    (hωe : ∀ x y, (inner ℂ (e x) (e y)).im = σ.eval₂ (u q) (F.frame q x) (F.frame q y))
    (hωf : ∀ x y, (inner ℂ (f x) (f y)).im = σ.eval₂ (v r) (G.frame r x) (G.frame r y)) :
    ∃ U : Matrix.unitaryGroup (Fin n) ℂ,
      ∀ x : (Rₘ D), Matrix.UnitaryGroup.toLinearIsometryEquiv U (e x) = f ((B) x) := by
  obtain ⟨U,hU⟩ := exists_mixedStageCobordismRelativeComplexComparison D F G q r e f a b he hf hq
  have hArea (x y : H n) : (inner ℂ (U x) (U y)).im = (inner ℂ x y).im := by
    obtain ⟨x, rfl⟩ := e.surjective x
    obtain ⟨y, rfl⟩ := e.surjective y
    rw [hU, hU, hωf, hωe, mixedStageCobordismRelativeRealComparison_apply,
      mixedStageCobordismRelativeRealComparison_apply, hq]
  obtain ⟨V,hV⟩ := exists_stripUnitary_of_complex_symplectic_equiv (U.restrictScalars ℝ)
    (U.map_smul Complex.I) hArea
  exact ⟨V, fun x ↦ (hV (e x)).trans (hU x)⟩

/-- The one measured comparison maps the original plane in the first
frame to that same plane in the second frame. It is not limited to one
of the two labels. -/
theorem mixedStageCobordismRelativeComparison_map_plane
    (U : H n ≃L[ℂ] H n) (hU : ∀ x : (Rₘ D), U (e x) = f ((B) x)) (P : Submodule ℝ (Rₘ D)) :
    (((P.comap (show (Rₘ D) →ₗ[ℝ] (Rₘ D) from (F.frame q).toLinearMap)).map
      e.toLinearMap).map (U.toLinearMap.restrictScalars ℝ)) =
    (P.comap (show (Rₘ D) →ₗ[ℝ] (Rₘ D) from (G.frame r).toLinearMap)).map f.toLinearMap := by
  ext z
  constructor
  · rintro ⟨w, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨(B) x, ?_, (hU x).symm⟩
    change (G.frame r ((B) x) : (Rₘ D)) ∈ P
    rw [mixedStageCobordismRelativeRealComparison_apply]
    exact hx
  · rintro ⟨x, hx, rfl⟩
    let y := ((B)).symm x
    have hy : (B) y = x := ((B)).apply_symm_apply x
    refine ⟨e y, ⟨y, ?_, rfl⟩, (hU y).trans (congrArg f hy)⟩
    change (F.frame q y : (Rₘ D)) ∈ P
    rw [← mixedStageCobordismRelativeRealComparison_apply D F G q r y, hy]
    exact hx

end JainFirst.Pairwise
