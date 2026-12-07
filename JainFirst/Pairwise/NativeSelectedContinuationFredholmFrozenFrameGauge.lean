module

public import JainFirst.Pairwise.NativeSelectedContinuationFredholmFrozenVariational
public import JainFirst.Pairwise.CobordismFixedBoundaryGlobalReadout

/-! The physical frozen tube and the actual Hamiltonian flow both map onto
the same ambient image of the chord tangent fibre. Their finite gauge is
therefore a genuine bounded equivalence, not a projected equality of
unrelated charts or displaced nonlinear points. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]

local notation "Width" => Icc (0 : ℝ) 1

/-- The finite linear ambient left inverse is exact on the true chord
tangent image. This has no assertion about inverting nonlinear points. -/
theorem apply_smoothLeftInverse_comp_of_range
    (F B : V →L[ℝ] A) (hF : Injective F) (hR : B.range ≤ F.range) :
    ∀ v, F (cobordismFixedBoundary_smoothLeftInverse F (B v)) = B v := by
  intro v
  obtain ⟨w, hw⟩ := hR (show B v ∈ B.range from ⟨v,rfl⟩)
  change F w = B v at hw
  rw [← hw, cobordismFixedBoundary_smoothLeftInverse_left F hF]

/-- End gauge between two frames of the same ambient tangent fibres. Its
inverse is smooth on the genuine closed width and preserves both linear
embeddings exactly. -/
theorem exists_exactFrozenFrameGauge
    (F B : ℝ → V →L[ℝ] A)
    (hF : ContDiffOn ℝ ∞ F Width) (hB : ContDiffOn ℝ ∞ B Width)
    (hfi : ∀ t ∈ Width, Injective (F t)) (hbi : ∀ t ∈ Width, Injective (B t))
    (hR : ∀ t ∈ Width, (F t).range = (B t).range) :
    ∃ T : ℝ → V ≃L[ℝ] V,
      ContDiffOn ℝ ∞ (fun t ↦ (T t).toContinuousLinearMap) Width ∧
      ContDiffOn ℝ ∞ (fun t ↦ (T t).symm.toContinuousLinearMap) Width ∧
      ∀ t ∈ Width, ∀ v, F t (T t v) = B t v ∧
        T t v = cobordismFixedBoundary_smoothLeftInverse (F t) (B t v) := by
  classical
  let G (t : ℝ) := (cobordismFixedBoundary_smoothLeftInverse (F t)).comp (B t)
  let H (t : ℝ) := (cobordismFixedBoundary_smoothLeftInverse (B t)).comp (F t)
  have hFG (t : ℝ) (ht : t ∈ Width) (v : V) : F t (G t v) = B t v :=
    apply_smoothLeftInverse_comp_of_range (F t) (B t) (hfi t ht) (hR t ht).symm.le v
  have hBH (t : ℝ) (ht : t ∈ Width) (v : V) : B t (H t v) = F t v :=
    apply_smoothLeftInverse_comp_of_range (B t) (F t) (hbi t ht) (hR t ht).le v
  have hHG (t : ℝ) (ht : t ∈ Width) (v : V) : H t (G t v) = v := by
    apply (hbi t ht)
    rw [hBH t ht, hFG t ht]
  have hGH (t : ℝ) (ht : t ∈ Width) (v : V) : G t (H t v) = v := by
    apply (hfi t ht)
    rw [hFG t ht, hBH t ht]
  let T (t : ℝ) : V ≃L[ℝ] V :=
    if ht : t ∈ Width then
      { toLinearEquiv :=
          { (G t).toLinearMap with
            invFun := H t
            left_inv := hHG t ht
            right_inv := hGH t ht }
        continuous_toFun := (G t).continuous
        continuous_invFun := (H t).continuous }
    else ContinuousLinearEquiv.refl ℝ V
  have hTG (t : ℝ) (ht : t ∈ Width) : (T t).toContinuousLinearMap = G t := by
    simp only [T, dite_eq_left ht]
    rfl
  have hTH (t : ℝ) (ht : t ∈ Width) : (T t).symm.toContinuousLinearMap = H t := by
    simp only [T, dite_eq_left ht]
    rfl
  have hG : ContDiffOn ℝ ∞ G Width :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hF hfi).clm_comp hB
  have hH : ContDiffOn ℝ ∞ H Width :=
    (contDiffOn_cobordismFixedBoundary_smoothLeftInverse.comp hB hbi).clm_comp hF
  refine ⟨T, hG.congr hTG, hH.congr hTH, ?_⟩
  intro t ht v
  change F t ((T t).toContinuousLinearMap v) = B t v ∧
    (T t).toContinuousLinearMap v = cobordismFixedBoundary_smoothLeftInverse (F t) (B t v)
  rw [hTG t ht]
  exact ⟨hFG t ht v, rfl⟩

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
