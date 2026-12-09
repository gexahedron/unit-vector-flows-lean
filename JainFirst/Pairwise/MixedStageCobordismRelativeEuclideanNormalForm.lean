module

public import JainFirst.Pairwise.MixedStageCobordismRelativeRoundNormalForm
public import JainFirst.Pairwise.MixedStageCobordismRelativeEndpointComparison

/-!
# A fixed Euclidean round normalization of the same original physical frame

Compatibility of the actual product at the midpoint supplies an actual
Euclidean symplectic readout, not a chosen unitary identification of the
endpoint spaces. The normalized readout still gives the exact fixed round
complex frame on the entire original strip.
-/

public noncomputable section

open Bundle Function Manifold Module Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 GraphTrace Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 160000

variable (D : Type) [Fintype D]
local notation "Square" => ChordInterval × ChordInterval
local notation "mid" => stripTransportMidpoint
local notation "R²" => EuclideanSpace ℝ (Fin 2)
local notation "Rₘ" D:max => ((ℂ × (R² × R²)) × (D → R²))
local notation "Fₘ" D:max => ((ℂ × (ℂ × ℂ)) × (D → ℂ))
local notation "Target" D:max => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "nativeForm" D:max => (nativeLiftedCollarForm.prod (sphereProductForm D))
local notation "H" n:max => EuclideanSpace ℂ (Fin n)

/-- At the same chosen physical frame, a single fixed Euclidean readout
represents the entire actual native symplectic form by the imaginary
Hermitian pairing. It still gives the original native round complex
frame after a fixed complex model change. -/
theorem exists_mixedStageCobordismRelativeEuclideanNormalForm
    {u : C(Square, Target D)}
    (F : CobordismFixedBoundaryAmbientFrame (cobordismFixedBoundary_fullAmbientInclusion D) u)
    (e : (Rₘ D) ≃L[ℝ] (Fₘ D)) (he : mixedStageCobordismRelativeRoundReadout D F e)
    (hArea : ∀ (q : Square) (x y : Rₘ D), (nativeForm D).eval₂ (u q) (F.frame q x) (F.frame q y) =
      (nativeForm D).eval₂ (u (mid, mid)) x y) :
    ∃ (n : ℕ) (g : (Rₘ D) ≃L[ℝ] H (n + 1)) (a : H (n + 1) ≃L[ℂ] (Fₘ D))
      (Ω : SymplecticForm (H (n + 1))),
      n + 1 = finrank ℂ (Fₘ D) ∧ e = g.trans (mixedStageCobordismRelativeEndpointRealReadout D a) ∧
      mixedStageCobordismRelativeRoundReadout D F (g.trans (mixedStageCobordismRelativeEndpointRealReadout D a)) ∧
      (∀ x y, (inner ℂ x y).im = Ω x y) ∧ Ω.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))) ∧
      (∀ x, g (((mixedStageCobordismRelativeRoundAt D (u (mid, mid))).transport
        (F.frame (mid, mid)).symm.toLinearEquiv) x) = Complex.I • g x) ∧
      ∀ (q : Square) (x y : Rₘ D), (inner ℂ (g x) (g y)).im =
        (nativeForm D).eval₂ (u q) (F.frame q x) (F.frame q y) := by
  let q₀ : Square := (mid, mid)
  let p := u q₀
  let K : (Rₘ D) ≃L[ℝ] (Rₘ D) := F.frame q₀
  let form := (mixedStageCobordismRelativeProductFormAt D p).transport K.symm.toLinearEquiv
  let J := (mixedStageCobordismRelativeRoundAt D p).transport K.symm.toLinearEquiv
  have hComp : form.Compatible J :=
    (mixedStageCobordismRelativeProductFormAt_compatible D p).transport K.symm.toLinearEquiv
  let n := finrank ℂ (Fₘ D) - 1
  have hnpos : 0 < finrank ℂ (Fₘ D) := Module.finrank_pos
  have hn' : n + 1 = finrank ℂ (Fₘ D) := by dsimp only [n]; omega
  have hn : finrank ℝ (Rₘ D) = 2 * (n + 1) := by
    rw [hn']
    exact e.toLinearEquiv.finrank_eq.trans (show finrank ℝ (Fₘ D) = 2 * finrank ℂ (Fₘ D) from
      finrank_real_eq_two_mul_finrank_complex)
  obtain ⟨g,hg,hgΩ⟩ := exists_compatible_euclidean_complex_equiv hComp hn
  have hk (x : Rₘ D) : K (J x) = mixedStageCobordismRelativeRoundAt D p (K x) := by
    change K (K.symm (mixedStageCobordismRelativeRoundAt D p (K x))) = _
    rw [K.apply_symm_apply]
  have hJe (x : Rₘ D) : e (J x) = Complex.I • e x := by
    have hAt := he q₀ (e x)
    change mixedStageCobordismRelativeComplexCoordinateFrame D p (K (e.symm (Complex.I • e x))) =
      Complex.I • mixedStageCobordismRelativeComplexCoordinateFrame D p (K (e.symm (e x))) at hAt
    rw [e.symm_apply_apply] at hAt
    have hK' : K (e.symm (Complex.I • e x)) = mixedStageCobordismRelativeRoundAt D p (K x) :=
      (mixedStageCobordismRelativeComplexCoordinateFrame D p).injective
        (hAt.trans (mixedStageCobordismRelativeRoundAt_readout D p (K x)).symm)
    apply e.symm.injective
    rw [e.symm_apply_apply]
    exact K.injective ((hk x).trans hK'.symm)
  let B : H (n + 1) ≃L[ℝ] (Fₘ D) := g.symm.trans e
  have hB (x : H (n + 1)) : B (Complex.I • x) = Complex.I • B x := by
    have hinv : g.symm (Complex.I • x) = J (g.symm x) := by
      apply g.injective
      rw [g.apply_symm_apply, hg, g.apply_symm_apply]
    change e (g.symm (Complex.I • x)) = Complex.I • e (g.symm x)
    rw [hinv, hJe]
  let L : H (n + 1) →ₗ[ℂ] (Fₘ D) := LinearMap.complexOfMapISmul B.toLinearMap hB
  have hL : Function.Bijective L := by
    dsimp only [L]
    rw [LinearMap.coe_complexOfMapISmul]
    change Function.Bijective (fun x ↦ B x)
    exact B.bijective
  let a := (LinearEquiv.ofBijective L hL).toContinuousLinearEquiv
  have ha (x : H (n + 1)) : a x = B x := by
    change L x = _
    dsimp only [L]
    rw [LinearMap.coe_complexOfMapISmul]
    rfl
  have hE : e = g.trans (mixedStageCobordismRelativeEndpointRealReadout D a) := by
    apply ContinuousLinearEquiv.ext
    funext x
    change e x = a (g x)
    rw [ha]
    change e x = e (g.symm (g x))
    rw [g.symm_apply_apply]
  let Ω := form.transport g.toLinearEquiv
  have hJC : J.transport g.toLinearEquiv = AlmostComplexStructure.ofComplexModule (H (n + 1)) := by
    apply AlmostComplexStructure.isEmbedding_toContinuousLinearMap.injective
    apply ContinuousLinearMap.ext
    intro z
    change (J.transport g.toLinearEquiv) z = (AlmostComplexStructure.ofComplexModule (H (n + 1))) z
    rw [AlmostComplexStructure.transport_apply, AlmostComplexStructure.ofComplexModule_apply]
    change g (J (g.symm z)) = Complex.I • z
    rw [hg, g.apply_symm_apply]
  have hΩComp : Ω.Compatible (AlmostComplexStructure.ofComplexModule (H (n + 1))) := by
    rw [← hJC]
    exact hComp.transport g.toLinearEquiv
  have hΩ (v w : H (n + 1)) : (inner ℂ v w).im = Ω v w := by
    obtain ⟨v, rfl⟩ := g.surjective v
    obtain ⟨w, rfl⟩ := g.surjective w
    exact (hgΩ v w).trans (SymplecticForm.transport_apply_apply form g.toLinearEquiv v w).symm
  refine ⟨n, g, a, Ω, hn', hE, by rw [← hE]; exact he, hΩ, hΩComp, hg, ?_⟩
  intro q x y
  calc
    _ = form x y := hgΩ x y
    _ = mixedStageCobordismRelativeProductFormAt D p (K x) (K y) :=
      SymplecticForm.transport_apply _ K.symm.toLinearEquiv x y
    _ = (nativeForm D).eval₂ (u q₀) (F.frame q₀ x) (F.frame q₀ y) :=
      mixedStageCobordismRelativeProductFormAt_apply D p (K x) (K y)
    _ = (nativeForm D).eval₂ (u (mid, mid)) x y := hArea q₀ x y
    _ = _ := (hArea q x y).symm

end JainFirst.Pairwise
