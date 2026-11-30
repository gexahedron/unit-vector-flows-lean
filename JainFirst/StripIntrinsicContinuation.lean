module

public import JainFirst.StripChartContinuation
public import TauCeti.Geometry.Symplectic.Floer.Chart
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Intrinsic Floer unique continuation

The intrinsic equation is transported through the pinned tangent trivializations into
the semilinear chart equation of `StripChartContinuation`. Local continuation then
propagates through the manifold. Joint `C¹` regularity of the actual chart coefficients
is explicit; it is not replaced by a global Euclidean target assumption.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.UREG

set_option backward.isDefEq.respectTransparency false

variable {V M : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] [TopologicalSpace M] [ChartedSpace V M]
  [IsManifold 𝓘(ℝ, V) ∞ M] [T2Space M]

local notation "Q" => 𝓘(ℝ, V)
local notation "P" => 𝓘(ℝ, ℝ × ℝ)

/-- Two intrinsic Floer solutions that agree on an open subset agree throughout a
connected domain. The chart coefficients are the actual pinned tangent-coordinate
expressions. Their three `C¹` hypotheses remain explicit application inputs. -/
theorem eqOn_of_intrinsic_floer_eq
    (σ : SmoothTwoForm Q M)
    (J : ℝ × ℝ → (x : M) → AlmostComplexStructure (TangentSpace Q x))
    (Ks Kt : ℝ × ℝ → M → ℝ)
    (hJ : ∀ a, ContDiffOn ℝ 1 (Floer.almostComplexInChartAt Q a J)
      (univ ×ˢ (chartAt V a).target))
    (hXs : ∀ a, ContDiffOn ℝ 1 (σ.hamiltonianVectorFieldInChartAt a Ks)
      (univ ×ˢ (chartAt V a).target))
    (hXt : ∀ a, ContDiffOn ℝ 1 (σ.hamiltonianVectorFieldInChartAt a Kt)
      (univ ×ˢ (chartAt V a).target))
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω)
    {u v : ℝ × ℝ → M} (hu : ContMDiffOn P Q 1 u Ω) (hv : ContMDiffOn P Q 1 v Ω)
    (hFu : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z))
      (σ.perturbedMFDeriv Ks Kt u z).toLinearMap)
    (hFv : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (v z))
      (σ.perturbedMFDeriv Ks Kt v z).toLinearMap)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ Ω)
    (h₀ : EqOn u v U) : EqOn u v Ω := by
  let jc := fun a ↦ Floer.almostComplexInChartAt Q a J
  let xs := fun a ↦ σ.hamiltonianVectorFieldInChartAt a Ks
  let xt := fun a ↦ σ.hamiltonianVectorFieldInChartAt a Kt
  let F := fun a p ↦ -(xs a p) - jc a p (xt a p)
  have hext (a : M) : (extChartAt Q a : M → V) = chartAt V a := by
    simp only [extChartAt_coe, modelWithCornersSelf_coe, id_comp]
  have htarget (a : M) : (extChartAt Q a).target = (chartAt V a).target := by
    simp
  have hJJ (a : M) (z : ℝ × ℝ) (y : V) (hy : y ∈ (chartAt V a).target) :
      jc a (z, y) ∘L jc a (z, y) = -ContinuousLinearMap.id ℝ V := by
    ext w
    exact Floer.almostComplexInChartAt_apply_apply (by rwa [htarget]) z w
  have hcoords {w : ℝ × ℝ → M} (hw : ContMDiffOn P Q 1 w Ω) (a : M) :
      ContDiffOn ℝ 1 (chartAt V a ∘ w) (Ω ∩ w ⁻¹' (chartAt V a).source) :=
    ((contMDiffOn_chart (I := Q)).comp (hw.mono inter_subset_left)
      (fun z hz ↦ hz.2)).contDiffOn
  have hsolve {w : ℝ × ℝ → M} (hw : ContMDiffOn P Q 1 w Ω)
      (hFw : ∀ z ∈ Ω, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (w z))
        (σ.perturbedMFDeriv Ks Kt w z).toLinearMap)
      (a : M) (z : ℝ × ℝ) (hz : z ∈ Ω) (hza : w z ∈ (chartAt V a).source) :
      fderiv ℝ (chartAt V a ∘ w) z stdComplexLineReal +
        jc a (z, chartAt V a (w z))
          (fderiv ℝ (chartAt V a ∘ w) z stdComplexLineImag) +
            F a (z, chartAt V a (w z)) = 0 := by
    have hd : MDifferentiableAt P Q w z :=
      (hw.contMDiffAt (hΩ.mem_nhds hz)).mdifferentiableAt one_ne_zero
    have h := σ.fderiv_extChartAt_comp_stdComplexLineImag_sub hd
      (by rwa [extChartAt_source]) (hFw z hz)
    rw [hext] at h
    have hh := congrArg (jc a (z, chartAt V a (w z))) h
    have hy : chartAt V a (w z) ∈ (extChartAt Q a).target := by
      rw [htarget]
      exact (chartAt V a).map_source hza
    rw [Floer.almostComplexInChartAt_apply_apply hy] at hh
    simp only [map_sub] at hh
    change _ + _ + (-xs a _ - jc a _ (xt a _)) = 0
    linear_combination (norm := module) hh
  exact eqOn_of_chartwise_semilinear_strip_eq (chartAt V) (fun a ↦ mem_chart_source V a)
    jc F hJ hJJ (fun a ↦ (hXs a).neg.sub ((hJ a).clm_apply (hXt a)))
    hΩ hΩc hu.continuousOn hv.continuousOn (hcoords hu) (hcoords hv)
    (hsolve hu hFu) (hsolve hv hFv) hU hUne hUΩ h₀

end JainFirst.UREG
