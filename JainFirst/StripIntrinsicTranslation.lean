module

public import JainFirst.StripIntrinsicCoefficients
public import JainFirst.StripRegularPoints
public import TauCeti.Geometry.Symplectic.Floer.Rotation
import all JainFirst.StripRegularPoints

/-!
# Intrinsic translation coincidence for strip solutions

Unique continuation propagates coincidence with a longitudinal translate through
all target charts. At a nonzero period, the actual chord limits force every slice
value to be an asymptotic value. This is the global translation step of the FHS
argument for a manifold target, with coefficient regularity supplied by geometric data.
-/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M]

local notation "Q" => 𝓘(ℝ, V)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- Coincidence with a longitudinal translate on a nonempty open subset of a strip
propagates throughout its connected band for the actual intrinsic Floer equation. -/
theorem eqOn_comp_add_of_regular_intrinsic_floer_eq
    (σ : SmoothTwoForm Q M) (hσ : σ.IsNondegenerate)
    (J : ContMDiffAlmostComplexStructureFamily Q M P (ℝ × ℝ) 1)
    (Ks Kt : ℝ × ℝ → M → ℝ)
    (hKs : ContMDiff ((P).prod Q) 𝓘(ℝ) 2 (uncurry Ks))
    (hKt : ContMDiff ((P).prod Q) 𝓘(ℝ) 2 (uncurry Kt))
    {T : Set ℝ} (hT : IsOpen T) (hTc : IsPreconnected T) {c : ℝ}
    (hJc : ∀ z x, J.almostComplexStructureAt (z + (c, 0), x) =
      J.almostComplexStructureAt (z, x))
    (hKsc : ∀ z, Ks (z + (c, 0)) = Ks z) (hKtc : ∀ z, Kt (z + (c, 0)) = Kt z)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P Q 1 u (univ ×ˢ T))
    (hFu : ∀ z ∈ univ ×ˢ T, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (z, u z)) (σ.perturbedMFDeriv Ks Kt u z).toLinearMap)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUT : U ⊆ univ ×ˢ T)
    (h₀ : EqOn u (fun z ↦ u (z + (c, 0))) U) :
    EqOn u (fun z ↦ u (z + (c, 0))) (univ ×ˢ T) := by
  have hmap : MapsTo (fun z : ℝ × ℝ ↦ z + (c, 0)) (univ ×ˢ T) (univ ×ˢ T) :=
    fun z hz ↦ by simpa only [mem_prod, mem_univ, true_and, Prod.snd_add, add_zero] using hz.2
  have hshift : ContMDiff P P 1 (fun z : ℝ × ℝ ↦ z + (c, 0)) :=
    (contDiff_id.add contDiff_const).contMDiff
  have hv := hu.comp hshift.contMDiffOn hmap
  have hFv : ∀ z ∈ univ ×ˢ T, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (z, u (z + (c, 0))))
        (σ.perturbedMFDeriv Ks Kt (fun z ↦ u (z + (c, 0))) z).toLinearMap := by
    intro z hz
    have h := σ.isComplexLinearMap_perturbedMFDeriv_comp_add_right
      (hKsc z) (hKtc z) (hFu (z + (c, 0)) (hmap hz))
    rwa [hJc] at h
  exact eqOn_of_regular_intrinsic_floer_eq σ hσ J Ks Kt hKs hKt
    (isOpen_univ.prod hT) ((isPreconnected_univ (α := ℝ)).prod hTc)
    hu hv hFu hFv hU hUne hUT h₀

/-- For an actual intrinsic strip with chord limits, coincidence with a nontrivial
translate on any nonempty open subset forces every value to be an asymptotic value. -/
theorem eq_or_eq_of_regular_intrinsic_translation
    (σ : SmoothTwoForm Q M) (hσ : σ.IsNondegenerate)
    (J : ContMDiffAlmostComplexStructureFamily Q M P (ℝ × ℝ) 1)
    (Ks Kt : ℝ × ℝ → M → ℝ)
    (hKs : ContMDiff ((P).prod Q) 𝓘(ℝ) 2 (uncurry Ks))
    (hKt : ContMDiff ((P).prod Q) 𝓘(ℝ) 2 (uncurry Kt))
    {T : Set ℝ} (hT : IsOpen T) (hTc : IsPreconnected T) {c : ℝ} (hc : c ≠ 0)
    (hJc : ∀ z x, J.almostComplexStructureAt (z + (c, 0), x) =
      J.almostComplexStructureAt (z, x))
    (hKsc : ∀ z, Ks (z + (c, 0)) = Ks z) (hKtc : ∀ z, Kt (z + (c, 0)) = Kt z)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn P Q 1 u (univ ×ˢ T))
    (hFu : ∀ z ∈ univ ×ˢ T, IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J.almostComplexStructureAt (z, u z)) (σ.perturbedMFDeriv Ks Kt u z).toLinearMap)
    {xm xp : ℝ → M}
    (hm : ∀ t ∈ T, Tendsto (fun s ↦ u (s, t)) atBot (𝓝 (xm t)))
    (hp : ∀ t ∈ T, Tendsto (fun s ↦ u (s, t)) atTop (𝓝 (xp t)))
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUT : U ⊆ univ ×ˢ T)
    (h₀ : EqOn u (fun z ↦ u (z + (c, 0))) U) {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ T) :
    u z = xm z.2 ∨ u z = xp z.2 := by
  have heq := eqOn_comp_add_of_regular_intrinsic_floer_eq σ hσ J Ks Kt hKs hKt hT hTc
    hJc hKsc hKtc hu hFu hU hUne hUT h₀
  have hperiod : Periodic (fun s ↦ u (s, z.2)) c := fun s ↦ by
    simpa only [Prod.mk_add_mk, add_zero] using
      (heq (show (s, z.2) ∈ univ ×ˢ T from ⟨mem_univ s, hz.2⟩)).symm
  exact periodic_eq_or_eq_of_tendsto hperiod hc (hm _ hz.2) (hp _ hz.2) z.1

end JainFirst.UREG
