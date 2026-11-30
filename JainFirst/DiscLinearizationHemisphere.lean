module

public import JainFirst.DiscLinearization
public import JainFirst.DiscFrameTransportHemisphere
import all JainFirst.DiscLinearization
import all JainFirst.DiscSobolev

/-!
# Hemisphere linearization, conditional on a normalized Sobolev boundary chart

For every parametrized hemisphere disc, the holomorphic target charts and actual tangent
planes supplied by `hemisphereTangentDbar_regular` are used without changing frames. In any
`C¹` Sobolev boundary chart with normalized derivative, the derivative of the nonlinear
Cauchy–Riemann map is exactly the operator with these actual tangent planes. It is surjective
and Fredholm of index `n + 2`; the coordinate solution set has a local `C¹` model in
`Fin (n + 2) → ℝ`. An ambient slice chart also identifies the actual solution set inside
the space of Sobolev maps with product-equator boundary.

The open input is a boundary-preserving Sobolev chart `e`, together with `h0`, `hC`, `hlin`,
and the representative equality `hbase` identifying its origin with the given disc.
Existence of this chart, and thus unconditional geometric transversality, is not proved.
-/

public noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped ENNReal NNReal ContDiff

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2000000

-- Match the real scalar structure used by the generic complex Sobolev operator.
private local instance {n : ℕ} : Module ℝ (Fin n → ℂ) :=
  Module.restrictScalars ℝ ℂ (Fin n → ℂ)

private local instance {n : ℕ} : NormedSpace ℝ (Fin n → ℂ) :=
  NormedSpace.restrictScalars ℝ ℂ (Fin n → ℂ)

/-- The product Clifford torus in the product of hemisphere coordinates. -/
def cliffordChartLagrangian (n : ℕ) : Set (Fin n → ℂ) := {x | ∀ j, ‖x j‖ = 1}

/-- The coordinate boundary condition is exactly the product of the sphere equators. -/
theorem mem_cliffordChartLagrangian {n : ℕ} (b : Fin n → Bool) (x : Fin n → ℂ) :
    x ∈ cliffordChartLagrangian n ↔
      ∀ j, (hemisphereChart (b j)).symm (x j) ∈ sphereEquator := by
  constructor
  · exact fun hx j ↦ hemisphereChart_symm_mem_equator _ (hx j)
  · intro hx j
    have h := norm_hemisphereChart_eq_one (b j) (hx j)
    rwa [hemisphereChart_apply_symm] at h

/-- The coordinate expression of a product disc in the selected hemisphere charts. -/
def hemisphereDiscChartCoordinates {n : ℕ} (u : EquatorTorusDisc n) (b : Fin n → Bool)
    (z : ℂ) : Fin n → ℂ := fun j ↦ hemisphereChart (b j) (u j z)

/-- On the open disc these coordinates are holomorphic when the charts cover the image. -/
theorem differentiableOn_hemisphereDiscChartCoordinates {n : ℕ} (u : EquatorTorusDisc n)
    (b : Fin n → Bool)
    (hsrc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, u j z ∈ (hemisphereChart (b j)).source) :
    DifferentiableOn ℂ (hemisphereDiscChartCoordinates u b) disc := by
  apply differentiableOn_pi.2
  intro j z hz
  exact ((u j).analyticAt_chart (b j) hz
    (hsrc j z (ball_subset_closedBall hz))).differentiableAt.differentiableWithinAt

variable {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- Matching the Morrey representative with an actual hemisphere disc suffices to identify
the base point as a zero of the weak Cauchy–Riemann map. -/
theorem dbarL_eq_zero_of_hemisphere_representative (hp : 2 < p) {n : ℕ}
    (u : EquatorTorusDisc n) (b : Fin n → Bool)
    (hsrc : ∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, u j z ∈ (hemisphereChart (b j)).source)
    {f : DiscW1p (Fin n → ℂ) p}
    (hf : ∀ z : closedBall (0 : ℂ) 1,
      representativeL hp f z = hemisphereDiscChartCoordinates u b z) :
    dbarL f = 0 := by
  apply dbarL_eq_zero_of_holomorphic
    (differentiableOn_hemisphereDiscChartCoordinates u b hsrc)
  filter_upwards [representativeL_ae hp f, ae_restrict_mem disc.isOpen.measurableSet]
    with z hz hmem
  exact (hz hmem).symm.trans (hf ⟨z, ball_subset_closedBall hmem⟩)

/-- The actual Cauchy–Riemann map in a product-equator Sobolev boundary chart. -/
def hemisphereDiscNonlinearDbar (hp : 2 < p) {n : ℕ} (c : Fin n → Circle → Circle)
    (e : OpenPartialHomeomorph (boundaryModel hp (hemisphereTangentPlanes c))
      (boundaryMapSet hp (cliffordChartLagrangian n))) :
    boundaryModel hp (hemisphereTangentPlanes c) → DiscLp (Fin n → ℂ) p :=
  chartDbar (hp := hp) (Λ := hemisphereTangentPlanes c) (fun ξ ↦ (e ξ).1)

/-- **Conditional geometric regularity and local dimension of every hemisphere disc.**
The target charts and tangent planes exist unconditionally. For a normalized `C¹` Sobolev
boundary chart at the disc, the actual Cauchy–Riemann map is `C¹` with the surjective
Fredholm derivative of index `n + 2`, and its local zero set has that real dimension.
The boundary-map chart, with the four displayed properties, remains an open input. -/
theorem hemisphereDisc_moduli_of_chart (hp : 2 < p) {n : ℕ}
    (u : EquatorTorusDisc n) (v : Fin n × Bool) (hu : u.relClass = hemisphereClass v) :
    ∃ (b : Fin n → Bool) (c : Fin n → Circle → Circle),
      (∀ j, ∀ z ∈ closedBall (0 : ℂ) 1, u j z ∈ (hemisphereChart (b j)).source) ∧
      (∀ j (w : Circle), hemisphereChart (b j) (u j (w : ℂ)) = (c j w : ℂ)) ∧
      ∀ (e : OpenPartialHomeomorph (boundaryModel hp (hemisphereTangentPlanes c))
          (boundaryMapSet hp (cliffordChartLagrangian n)))
        (_h0 : 0 ∈ e.source)
        (_hC : ContDiffOn ℝ 1 (fun ξ ↦ (e ξ).1) e.source)
        (_hlin : HasFDerivAt (fun ξ ↦ (e ξ).1)
          (boundaryModel hp (hemisphereTangentPlanes c)).subtypeL 0)
        (_hbase : ∀ z : closedBall (0 : ℂ) 1,
          representativeL hp (e 0).1 z = hemisphereDiscChartCoordinates u b z),
        let D := boundaryDbarL hp id (hemisphereTangentPlanes c)
        let F := hemisphereDiscNonlinearDbar hp c e
        ContDiffOn ℝ 1 F e.source ∧
        HasFDerivAt F D 0 ∧ Function.Surjective D ∧ D.IsFredholm ∧
        D.index = (n : ℤ) + 2 ∧
        (HasBoundaryModuliSlice (hp := hp) (Λ := hemisphereTangentPlanes c)
          (cliffordChartLagrangian n) (e 0) ∧ Module.finrank ℝ D.ker = n + 2) ∧
        HasDiscZeroChart (hp := hp) (Λ := hemisphereTangentPlanes c)
          (fun ξ ↦ (e ξ).1) (n + 2) := by
  obtain ⟨b, c, hsrc, hc, hs, hF, hi⟩ := hemisphereTangentDbar_regular (p := p) hp u v hu
  refine ⟨b, c, hsrc, hc, fun e h0 hC hlin hbase ↦ ?_⟩
  have hD : HasFDerivAt (hemisphereDiscNonlinearDbar hp c e)
      (boundaryDbarL hp id (hemisphereTangentPlanes c)) 0 :=
    hasFDerivAt_chartDbar (E := Fin n → ℂ) (p := p) (hp := hp)
      (Λ := hemisphereTangentPlanes c) hlin
  refine ⟨contDiffOn_chartDbar (E := Fin n → ℂ) (p := p) (hp := hp)
    (Λ := hemisphereTangentPlanes c) hC,
    hD, ?_, ?_, ?_, ?_, ?_⟩
  · exact hs
  · exact hF
  · exact hi
  · refine ⟨exists_boundaryMap_moduliSlice (E := Fin n → ℂ) (p := p) (hp := hp)
      (Λ := hemisphereTangentPlanes c) (cliffordChartLagrangian n) e h0 hC hlin hF hs,
      (ContinuousLinearMap.finrank_ker_eq_iff_index_eq
        (boundaryDbarL hp id (hemisphereTangentPlanes c)) hs).2 ?_⟩
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hi
  · have hz : hemisphereDiscNonlinearDbar hp c e 0 = 0 :=
      dbarL_eq_zero_of_hemisphere_representative (p := p) (n := n) hp u b hsrc
        (f := (e 0).1) hbase
    refine ⟨hz, exists_chartDbar_zeroChart (E := Fin n → ℂ) (p := p) (hp := hp)
      (Λ := hemisphereTangentPlanes c) (Φ := fun ξ ↦ (e ξ).1) (d := n + 2)
      e.open_source h0 hC hlin hz hF hs ?_⟩
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hi

end JainFirst.DiscSobolev
