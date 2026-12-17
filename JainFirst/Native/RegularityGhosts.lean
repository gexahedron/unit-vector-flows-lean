module

public import JainFirst.Floer.V5.Native.RegularityHamiltonian
import all JainFirst.Floer.Polygon
import all JainFirst.Floer.V5.Native.RegularityHamiltonian

/-!
# The precise ghost condition for pure polygons

For a constant map at `p`, the polygon residual is `J X_real - X_imag`. Thus the
correct obstruction is its nonzero antiholomorphic part, rather than nonvanishing of
one Hamiltonian vector field without reference to the other coefficient.

These results concern the actual `Floer.Polygon` equation on a smooth symplectic target;
no Morse or pearl data occur. Compactness and monotonicity are unnecessary for these
local statements, so they apply in particular to compact symplectic sphere products.
`no_constant_polygon_on_interior` excludes maps constant only on the geometric interior,
regardless of their arbitrary extension outside the disc.

`remove_constant_polygon_locally` constructs a supported Hamiltonian variation killing
a specified constant solution while preserving all data outside the chosen free open
region. Simultaneously choosing such data over compactified domain moduli with Seidel
consistency is not proved here and remains part of the simultaneous-data obligation.
-/

public noncomputable section

open Complex Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Native.Regularity

open JainFirst.Floer
open JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false

variable {B H M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : PolygonDomain n} {σ : SmoothTwoForm I M}

/-- The constant-map residual is exactly the antiholomorphic Hamiltonian obstruction,
with the sign fixed by the project's actual polygon equation. -/
theorem constant_polygon_residual (Q : PolygonData d σ) (p : M) (z : ℂ) :
    polygonResidual Q (fun _ ↦ p) z =
      Q.complexStructure z p (σ.hamiltonianVectorField (Q.hamiltonianReal z) p) -
        σ.hamiltonianVectorField (Q.hamiltonianImag z) p := by
  simp only [polygonResidual, PolygonData.derivative, mfderiv_const, zero_apply,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_smul, one_smul,
    sub_zero, zero_sub, map_neg]
  abel

/-- Nonvanishing of the residual is exactly the corrected `(0,1)` ghost condition. -/
theorem constant_polygon_residual_ne_zero_iff (Q : PolygonData d σ) (p : M) (z : ℂ) :
    polygonResidual Q (fun _ ↦ p) z ≠ 0 ↔
      σ.hamiltonianVectorField (Q.hamiltonianImag z) p ≠
        Q.complexStructure z p (σ.hamiltonianVectorField (Q.hamiltonianReal z) p) := by
  rw [constant_polygon_residual, sub_ne_zero]
  exact ne_comm

/-- A nonzero `(0,1)` Hamiltonian residual at one interior point excludes an actual
polygon constant on its interior. No assumption about the map outside the disc is used. -/
theorem no_constant_polygon_on_interior (Q : PolygonData d σ)
    {L : Fin (n + 1) → Set M} {chord : Fin (n + 1) → C(ChordInterval, M)}
    (u : Polygon Q L chord) (p : M)
    (hghost : ∃ z ∈ openDisc,
      σ.hamiltonianVectorField (Q.hamiltonianImag z) p ≠
        Q.complexStructure z p (σ.hamiltonianVectorField (Q.hamiltonianReal z) p)) :
    ¬ EqOn u.toFun (fun _ ↦ p) openDisc := by
  intro hconst
  obtain ⟨z, hz, hne⟩ := hghost
  have heq : u.toFun =ᶠ[𝓝 z] fun _ ↦ p := by
    filter_upwards [(show IsOpen openDisc from Metric.isOpen_ball).mem_nhds hz]
      with w hw using hconst hw
  have hD : mfderiv 𝓘(ℝ, ℂ) I u.toFun z = 0 := by
    simpa only [mfderiv_const, ContinuousLinearMap.comp_zero] using heq.mfderiv_eq
  have h := u.equation z hz
  simp only [PolygonData.derivative, hD, zero_apply,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, zero_smul, one_smul,
    sub_zero, zero_sub, map_neg, neg_inj] at h
  rw [show u.toFun z = p from hconst hz] at h
  exact hne h

variable [FiniteDimensional ℝ B]

/-- A compactly supported interior variation removes a specified constant solution at
every nonzero scale, without changing J or any coefficient outside the free region.
The nonzero target tangent vector is explicit, including in the zero-dimensional case. -/
theorem remove_constant_polygon_locally (hσ : σ.IsNondegenerate)
    (Q : PolygonData d σ) (p : M) {z : ℂ} (hz : z ∈ d.surface)
    (hzero : polygonResidual Q (fun _ ↦ p) z = 0)
    (v : TangentSpace I p) (hv : v ≠ 0) {free : Set ℂ}
    (hfree : IsOpen free) (hzfree : z ∈ free) :
    ∃ δK : ℂ → M → ℝ,
      ∃ hδK : ContMDiff (𝓘(ℝ, ℂ).prod I) 𝓘(ℝ) ∞ (uncurry δK),
        HasCompactSupport (uncurry δK) ∧ tsupport (uncurry δK) ⊆ free ×ˢ univ ∧
        (∀ a : ℝ, a ≠ 0 →
          polygonResidual (imaginaryVariation Q δK hδK a) (fun _ ↦ p) z ≠ 0) ∧
        ∀ a : ℝ, ∀ w ∉ free,
          (imaginaryVariation Q δK hδK a).hamiltonianReal w = Q.hamiltonianReal w ∧
          (imaginaryVariation Q δK hδK a).hamiltonianImag w = Q.hamiltonianImag w ∧
          (imaginaryVariation Q δK hδK a).complexStructure w = Q.complexStructure w := by
  obtain ⟨δK, hδK, hc, hs, -, hres, -⟩ :=
    exists_localized_polygonResidual_variation hσ Q (fun _ ↦ p) hz v
      ((hfree.prod isOpen_univ).mem_nhds ⟨hzfree, mem_univ _⟩)
  refine ⟨δK, hδK, hc, hs, ?_, ?_⟩
  · intro a ha
    rw [hres a, hzero, zero_add]
    exact smul_ne_zero ha hv
  · intro a w hw
    exact imaginaryVariation_eq_on_frozen_region Q δK hδK hs hw a

end JainFirst.Native.Regularity
