module

public import JainFirst.J0HomogeneousRegularity
public import JainFirst.J0SobolevBoundaryChart
import all JainFirst.DiscSobolev
import all JainFirst.DiscLinearization

/-!
# Local moduli at a regular defining-map disc with holomorphic generators

This combines boundary generation, holomorphic-frame transport, construction of
the normalized Sobolev chart, and the Fredholm implicit function theorem. The
base disc is arbitrary in the fixed complex target chart. In particular, no
rotation or normal form of an explicit disc is required.

The holomorphic splitting frame and generating fields are explicit geometric
inputs. This theorem does not construct them along an arbitrary triangle disc,
nor does it construct the quotient by source automorphisms.
-/

public noncomputable section

open Complex MeasureTheory Metric Set TauCeti
open scoped BigOperators ContDiff ENNReal NNReal

namespace JainFirst.DiscSobolev

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]

/-- An arbitrary holomorphic disc in a fixed target chart has normalized local `C¹`
moduli of its expected dimension once a holomorphic splitting and real generating
fields are supplied. The nonlinear boundary chart is constructed, not assumed. -/
theorem regularDefiningMap_disc_moduli (hp : 2 < p) (m : E → G)
    (hm : ContDiff ℝ ∞ m) (b : ℂ → E) (hb : ContDiff ℝ ∞ b)
    (hhol : DifferentiableOn ℂ b disc)
    (a : boundaryMapSet hp {x | m x = 0})
    (ha : ∀ z : closedBall (0 : ℂ) 1, representativeL hp a.1 z = b z)
    (hsurj : ∀ w : Circle, Function.Surjective (fderiv ℝ m (b w)))
    {n r d : ℕ} (k : Fin n → ℤ)
    (Φ : HolomorphicDiscFrame (Fin n → ℂ) E)
    (hΛ : ∀ t : Circle, (splitRotatingPlanes k t).map
      ((Φ.frame.toFun t).toLinearMap.restrictScalars ℝ) = (fderiv ℝ m (b t)).ker)
    (S : HolomorphicDiscMultiplier (Fin r → ℂ) E)
    (hboundary : ∀ (t : Circle) (c : Fin r → ℝ),
      S.toFun t (fun j ↦ (c j : ℂ)) ∈ (fderiv ℝ m (b t)).ker) (w : Circle)
    (hspan : ∀ v ∈ (fderiv ℝ m (b w)).ker,
      ∃ c : Fin r → ℝ, S.toFun w (fun j ↦ (c j : ℂ)) = v)
    (hdim : (n : ℤ) + ∑ i, k i = d) :
    let Λ := fun t : Circle ↦ (fderiv ℝ m (b t)).ker
    let D := boundaryDbarL hp id Λ
    ∃ e : OpenPartialHomeomorph (boundaryModel hp Λ) (boundaryMapSet hp {x | m x = 0}),
      0 ∈ e.source ∧ e 0 = a ∧
      ContDiffOn ℝ 1 (chartDbar (fun ξ ↦ (e ξ).1)) e.source ∧
      HasFDerivAt (chartDbar (fun ξ ↦ (e ξ).1)) D 0 ∧
      Function.Surjective D ∧ D.IsFredholm ∧ D.index = d ∧
      HasBoundaryModuliSlice (hp := hp) (Λ := Λ) {x | m x = 0} a ∧
      HasDiscZeroChart (hp := hp) (Λ := Λ) (fun ξ ↦ (e ξ).1) d := by
  dsimp only
  let Λ := fun t : Circle ↦ (fderiv ℝ m (b t)).ker
  obtain ⟨_, hS, hF, hi⟩ := boundaryDbarL_regular_of_holomorphic_generators
    hp k Λ Φ hΛ S hboundary w hspan
  have hi' : (boundaryDbarL hp id Λ).index = d := hi.trans hdim
  obtain ⟨e, h0, hbase, hC, hlin⟩ :=
    exists_boundaryChart_of_regular_definingMap hp m hm b hb a ha hsurj
  have hae : valueL a.1 =ᵐ[discMeasure] b := by
    filter_upwards [representativeL_ae hp a.1, ae_restrict_mem disc.isOpen.measurableSet]
      with z hz hzD
    exact (hz hzD).symm.trans (ha ⟨z, ball_subset_closedBall hzD⟩)
  have hz : chartDbar (hp := hp) (Λ := Λ) (fun ξ ↦ (e ξ).1) 0 = 0 := by
    change dbarL (e 0).1 = 0
    rw [hbase]
    exact dbarL_eq_zero_of_holomorphic hhol hae
  have hslice := exists_boundaryMap_moduliSlice {x | m x = 0} e h0 hC hlin hF hS
  rw [hbase] at hslice
  obtain ⟨κ, hκ0, hκbase, hκtarget, hκC⟩ := exists_chartDbar_zeroChart
    e.open_source h0 hC hlin hz hF hS hi'
  exact ⟨e, h0, hbase, contDiffOn_chartDbar hC, hasFDerivAt_chartDbar hlin,
    hS, hF, hi', hslice, hz, κ, hκ0, hκbase, hκtarget, hκC⟩

end JainFirst.DiscSobolev
