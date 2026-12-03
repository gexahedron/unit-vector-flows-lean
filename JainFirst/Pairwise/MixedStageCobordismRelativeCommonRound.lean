module

public import JainFirst.Pairwise.MixedStageCobordismRelativeEuclideanNormalForm

/-!
# The one fixed compatible round pair in the original cobordism frame

Both the native constant round operator and the native curved-boundary
operator can use these same original coordinates. The constant form is
identified explicitly with the full pulled-back native form at every
point, while independent strip frames are normalized into one and the
same Euclidean space and standard form.
-/

public noncomputable section

open Bundle Manifold Module TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 150000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Xₘ" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "midpoint" => (stripTransportMidpoint, stripTransportMidpoint)
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

variable {u v : C(Square, (Xₘ D))}
  (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
  (G : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) v)

/-- The round complex principal in the original, fixed real state fibre. -/
@[expose] def mixedStageCobordismRelativeCommonRound : AlmostComplexStructure (Rₘ D) :=
  (mixedStageCobordismRelativeRoundAt D (u midpoint)).transport (F.frame midpoint).symm.toLinearEquiv

/-- The exact constant form in that same original fibre, using the actual
native product form and the literal frame at the midpoint. -/
@[expose] def mixedStageCobordismRelativeCommonForm : SymplecticForm (Rₘ D) :=
  (mixedStageCobordismRelativeProductFormAt D (u midpoint)).transport (F.frame midpoint).symm.toLinearEquiv

theorem mixedStageCobordismRelativeCommonForm_roundCompatible :
    (mixedStageCobordismRelativeCommonForm D F).Compatible (mixedStageCobordismRelativeCommonRound D F) :=
  (mixedStageCobordismRelativeProductFormAt_compatible D (u midpoint)).transport (F.frame midpoint).symm.toLinearEquiv

/-- The common form really computes area on every actual tangent frame.
This equality does not identify a perturbed actual J with the round model. -/
theorem mixedStageCobordismRelativeCommonForm_eval
    (hArea : ∀ (q : Square) (x y : Rₘ D), (nativeForm D).eval₂ (u q) (F.frame q x) (F.frame q y) =
      (nativeForm D).eval₂ (u midpoint) x y) (q : Square) (x y : Rₘ D) :
    mixedStageCobordismRelativeCommonForm D F x y = (nativeForm D).eval₂ (u q) (F.frame q x) (F.frame q y) := by
  calc
    _ = mixedStageCobordismRelativeProductFormAt D (u midpoint) (F.frame midpoint x) (F.frame midpoint y) :=
      SymplecticForm.transport_apply _ (F.frame midpoint).symm.toLinearEquiv x y
    _ = (nativeForm D).eval₂ (u midpoint) (F.frame midpoint x) (F.frame midpoint y) :=
      mixedStageCobordismRelativeProductFormAt_apply D (u midpoint) _ _
    _ = (nativeForm D).eval₂ (u midpoint) x y := hArea midpoint x y
    _ = _ := (hArea q x y).symm

/-- Each of the two literal physical strip frames has its own normalization,
with a shared Euclidean dimension and target form. The exact fixed round
principal is retained in both intertwining formulas. -/
theorem exists_mixedStageCobordismRelativePairedEuclideanNormalForm
    (e f : (Rₘ D) ≃L[ℝ] (Fₘ D))
    (he : mixedStageCobordismRelativeRoundReadout D F e)
    (hf : mixedStageCobordismRelativeRoundReadout D G f)
    (hAreaF : ∀ (q : Square) (x y : Rₘ D), (nativeForm D).eval₂ (u q) (F.frame q x) (F.frame q y) =
      (nativeForm D).eval₂ (u midpoint) x y)
    (hAreaG : ∀ (q : Square) (x y : Rₘ D), (nativeForm D).eval₂ (v q) (G.frame q x) (G.frame q y) =
      (nativeForm D).eval₂ (v midpoint) x y) :
    ∃ (n : ℕ) (g h : (Rₘ D) ≃L[ℝ] H (n + 1)) (a b : H (n + 1) ≃L[ℂ] (Fₘ D))
      (Ω : SymplecticForm (H (n + 1))),
      n + 1 = finrank ℂ (Fₘ D) ∧
      e = g.trans (mixedStageCobordismRelativeEndpointRealReadout D a) ∧
      f = h.trans (mixedStageCobordismRelativeEndpointRealReadout D b) ∧
      mixedStageCobordismRelativeRoundReadout D F (g.trans (mixedStageCobordismRelativeEndpointRealReadout D a)) ∧
      mixedStageCobordismRelativeRoundReadout D G (h.trans (mixedStageCobordismRelativeEndpointRealReadout D b)) ∧
      (∀ x y, (inner ℂ x y).im = Ω x y) ∧ Ω.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))) ∧
      (∀ x, g (mixedStageCobordismRelativeCommonRound D F x) = Complex.I • g x) ∧
      (∀ x, h (mixedStageCobordismRelativeCommonRound D G x) = Complex.I • h x) ∧
      (∀ (q : Square) (x y : Rₘ D), (inner ℂ (g x) (g y)).im =
        (nativeForm D).eval₂ (u q) (F.frame q x) (F.frame q y)) ∧
      ∀ (q : Square) (x y : Rₘ D), (inner ℂ (h x) (h y)).im =
        (nativeForm D).eval₂ (v q) (G.frame q x) (G.frame q y) := by
  obtain ⟨n, g, a, Ω, hn, hga, hFR, hΩ, hΩC, hJg, hgω⟩ :=
    exists_mixedStageCobordismRelativeEuclideanNormalForm D F e he hAreaF
  obtain ⟨m, h, b, _, hm, hhb, hGR, _, _, hJh, hhω⟩ :=
    exists_mixedStageCobordismRelativeEuclideanNormalForm D G f hf hAreaG
  have hmn : m = n := by omega
  subst m
  exact ⟨n, g, h, a, b, Ω, hn, hga, hhb, hFR, hGR, hΩ, hΩC, hJg, hJh, hgω, hhω⟩

end JainFirst.Pairwise
