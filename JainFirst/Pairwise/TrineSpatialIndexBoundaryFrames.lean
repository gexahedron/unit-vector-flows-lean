module

public import JainFirst.Native.StripAnalysis.StripCanonicalRelativeIndex
public import JainFirst.Pairwise.TrineSpatialMaslovPlaneFrames
import all JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame

/-!
# Common-end analytic boundary frames with literal endpoint planes

The canonical Euclidean relative-index construction already produces full
continuous boundary frames on the compactification, but its shorter interface
forgets continuity and the plane identities at the ends. Retain those data
to transport the actual boundary frames through the round symplectic gauge.
-/

public noncomputable section

open Complex Matrix Matrix.UnitaryGroup TauCeti
open scoped ENNReal unitInterval Matrix.Norms.Elementwise

namespace JainFirst.Pairwise.TrineAmbient

open Floer Native.StripAnalysis
open Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "H" n:max => EuclideanSpace ℂ (Fin n)
local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
attribute [local instance] complexEuclideanRealInnerProduct

/-- The actual index loop has continuous, finite-trace frames and the exact
same prescribed trace plane at each compactified endpoint. -/
theorem exists_trineSpatial_indexBoundaryFrames {n : ℕ}
    (form : SymplecticForm (H (n + 1)))
    (hform : ∀ x y, (inner ℂ x y).im = form x y)
    {P₀ P₁ : Bool → ℝ → Submodule ℝ (H (n + 1))}
    {Q : Bool → Bool → Submodule ℝ (H (n + 1))} {δ κ : ℝ}
    (M₀ : StripEuclideanEndModel form δ P₀ Q) (M₁ : StripEuclideanEndModel form δ P₁ Q)
    (hQLag : ∀ d j, form.IsLagrangian (Q d j))
    (hTrans : ∀ d, Disjoint (Q d false) (Q d true))
    (hδ : 0 ≤ δ) (hδκ : δ < κ)
    (hInv : ∀ (d : Bool) (η : ℝ), |η| < κ →
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) η (fun j _ ↦ Q d j) 4).IsInvertible) :
    ∃ (E₀ E₁ : Bool → I → H (n + 1) ≃L[ℂ] H (n + 1)) (Γ : Path (1 : Circle) 1),
      (∀ j, Continuous fun t ↦ (E₀ j t : H (n + 1) →L[ℂ] H (n + 1))) ∧
      (∀ j, Continuous fun t ↦ (E₁ j t : H (n + 1) →L[ℂ] H (n + 1))) ∧
      (∀ j s, trineMaslovFramePlane (E₀ j (stripParameter s)) = P₀ j s) ∧
      (∀ j s, trineMaslovFramePlane (E₁ j (stripParameter s)) = P₁ j s) ∧
      (∀ (d j : Bool), trineMaslovFramePlane (E₀ j (if d then 1 else 0)) = Q d j) ∧
      (∀ (d j : Bool), trineMaslovFramePlane (E₁ j (if d then 1 else 0)) = Q d j) ∧
      (∀ t, Γ t = relativeComplexFramePhase E₀ E₁ t) ∧
      (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₀ 4).index -
        (stripConstantPrincipal (stripEuclideanPrincipal (n + 1)) δ P₁ 4).index = Circle.degree Γ := by
  let hCompat := trineMaslovStandard_compatible form hform
  have hIdentity (d j : Bool) : (Q d j).map
      ((UnitaryGroup.toLinearIsometryEquiv (1 : U (n + 1))).toLinearEquiv.restrictScalars ℝ).toLinearMap =
      Q d j := by
    have hOne :
        ((UnitaryGroup.toLinearIsometryEquiv (1 : U (n + 1))).toLinearEquiv.restrictScalars ℝ).toLinearMap =
          LinearMap.id := by
      apply LinearMap.ext
      intro x
      change UnitaryGroup.toLinearIsometryEquiv (1 : U (n + 1)) x = x
      simp
    rw [hOne, Submodule.map_id]
  obtain ⟨A₀, A₁, F₀, F₁, W₀, W₁, _, R, N₀, N₁, γ, _, _, _, hA₀, hA₁, hIA₀, hIA₁,
    hAJ₀, hAJ₁, hUniform₀, hUniform₁, _, _, hF₀, hF₁, hFP₀, hFP₁, hW₀, hW₁, hTail₀, hTail₁,
    _, _, hγ, hIndex⟩ :=
    exists_index_difference_stripEuclidean_of_unitary_endComparison form form hform hform hCompat hCompat
      P₀ P₁ Q Q M₀.lagrangian M₁.lagrangian hQLag hQLag M₀.smoothProjection M₁.smoothProjection
      hTrans M₀.rate_pos M₁.rate_pos M₀.decay M₁.decay (fun _ ↦ 1) hIdentity hδ hδκ hInv
      M₀.fredholm M₁.fredholm
  obtain ⟨E₀, E₁, Γ, hE₀c, hE₁c, hP₀, hP₁, hL₀, hR₀, hL₁, hR₁, hΓ, hDegree⟩ :=
    exists_unfrozen_stripRelativeLoop P₀ P₁ A₀ A₁ hA₀.continuous hA₁.continuous hIA₀ hIA₁
      hAJ₀ hAJ₁ M₀.rate_pos M₁.rate_pos hUniform₀ hUniform₁ F₀ F₁
      (fun j ↦ continuous_induced_rng.2 (hF₀ j).continuous)
      (fun j ↦ continuous_induced_rng.2 (hF₁ j).continuous) hFP₀ hFP₁ W₀ W₁ R hTail₀ hTail₁ γ hγ
  have hRead (W : U (n + 1)) :
      trineMaslovFramePlane (stripUnitaryComplexFrame W) = (W : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ).realImage :=
    realSubspace_map_stripUnitaryComplexFrame W
  refine ⟨E₀, E₁, Γ, hE₀c, hE₁c, hP₀, hP₁, ?_, ?_, hΓ, hIndex.trans hDegree⟩
  · intro d j
    cases d
    · exact (congrArg trineMaslovFramePlane (hL₀ j)).trans ((hRead _).trans (hW₀ j false))
    · exact (congrArg trineMaslovFramePlane (hR₀ j)).trans ((hRead _).trans (hW₀ j true))
  · intro d j
    cases d
    · exact (congrArg trineMaslovFramePlane (hL₁ j)).trans ((hRead _).trans (hW₁ j false))
    · exact (congrArg trineMaslovFramePlane (hR₁ j)).trans ((hRead _).trans (hW₁ j true))

end JainFirst.Pairwise.TrineAmbient
