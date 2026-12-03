module

public import JainFirst.Floer.MinimalDiscTrineFixedWeakChart
public import JainFirst.Floer.MinimalDiscTrineCompactChart
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.Floer.DiscAnalysis
import all JainFirst.DiscLinearization

/-!
# Every nearby minimal trine disc has an actual regular fixed-state chart

The only analytic convergence input is smooth convergence of the ambient
structures, with no supplied smooth parameter path. A fixed compact cutoff
around the limiting disc puts the actual nearby spatial coefficients in the
supported C¹ Banach parameter space. The regular derivative in that family
coincides with the derivative of the actual fixed physical weak equation.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => TrineComplexCoordinates
local notation "DiscClosedBall" => closedBall (0 : ℂ) 1

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- Actual regularity of a native physical disc in a constructed weak chart
up to a genuine source automorphism. The equation and derivative are those
of the fixed physical almost-complex structure, with no parameter hypothesis. -/
@[expose] def HasNativeTrineFixedRegularChart (hq : 2 < q)
    {J : SmoothAlmostComplexStructure triangleModel TrineProduct}
    (u : HolomorphicDisc triangleModel triangle J) : Prop :=
  ∃ (i : Fin 3) (g : TriangleRotationGroup) (ρ : DiscAutomorphism)
      (e : OpenPartialHomeomorph (NativeTrineDiscDomain hq i)
        (boundaryMapSet hq (triangleChartLagrangian i))) (ξ : NativeTrineDiscDomain hq i),
    0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧ ξ ∈ e.source ∧
    u.val.relClass = trineDiagonalBasis i ∧
    MapsTo (u.val ∘ ρ.toFun) closedDisc (trineRotatedAffineChart i g).source ∧
    (∀ z : DiscClosedBall, representativeL hq (e ξ).val z = trineRotatedAffineChart i g (u.val (ρ.toFun z))) ∧
    trineFixedWeakDbar hq J i g (e ξ).val = 0 ∧
    let D := trineFixedStateLinearization hq J i g e ξ
    D.IsFredholm ∧ Surjective D ∧ D.index = 5

/-- Along any smoothly convergent sequence of tame structures tending to
J₀, every sufficiently late actual Maslov-two trine disc has a genuine
regular Sobolev chart, up to source reparametrization. The state derivative
is that of the literal fixed physical equation and has index five. -/
theorem eventually_trine_hasNativeFixedRegularChart (hq : 2 < q)
    (J : ℕ → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hJ : ∀ n, trineProductForm.Tames (J n)) (hconv : StructuresConverge J triangleProductStructure) :
    ∀ᶠ n in atTop, ∀ u : HolomorphicDisc triangleModel triangle (J n),
      trineRelativeMaslov u.val.relClass = 2 → HasNativeTrineFixedRegularChart hq u := by
  classical
  by_contra H
  have hbad : ∃ᶠ n in atTop, ∃ u : HolomorphicDisc triangleModel triangle (J n),
      trineRelativeMaslov u.val.relClass = 2 ∧ ¬ HasNativeTrineFixedRegularChart hq u := by
    apply (not_eventually.1 H).mono
    intro t ht
    push Not at ht
    exact ht
  obtain ⟨s, hs, hdisc⟩ := extraction_of_frequently_atTop hbad
  choose u hu hbad' using hdisc
  have hconv' : StructuresConverge (J ∘ s) triangleProductStructure := by
    intro p S hS hT k
    exact (hconv p S hS hT k).seq_tendstoUniformlyOn s hs.tendsto_atTop
  obtain ⟨σ, i, g, ρ, hσ, hU, hj⟩ := trine_maslovTwo_rotatedAffine_limit (J ∘ s)
    (fun n ↦ hJ (s n)) hconv' u hu
  let J' := J ∘ s ∘ σ
  have hconv'' : StructuresConverge J' triangleProductStructure := by
    intro p S hS hT k
    exact (hconv' p S hS hT k).seq_tendstoUniformlyOn σ hσ.tendsto_atTop
  let w (n : ℕ) : HolomorphicDisc triangleModel triangle (J' n) :=
    ⟨(u (σ n)).val.reparametrize (ρ n), (u (σ n)).property.reparametrize (ρ n)⟩
  obtain ⟨x, hx, hrep⟩ := exists_strongTrineFixedCoordinates_of_rotatedAffineJets hq i g J' w
    (hU.mono fun _ hn ↦ hn.1) hj
  let r := ‖representativeL hq (triangleBoundaryDisc hq i).val‖ + 1
  have hr : 0 < r := by dsimp [r]; positivity
  have hBound : ∀ᶠ n in atTop, ∀ z : DiscClosedBall, representativeL hq (x n).val z ∈ ball (0 : V) r := by
    have hC : Continuous (fun v : boundaryMapSet hq (triangleChartLagrangian i) ↦
        ‖representativeL hq v.val‖) := ((representativeL hq).continuous.comp continuous_subtype_val).norm
    have hlt : ‖representativeL hq (triangleBoundaryDisc hq i).val‖ < r := by dsimp [r]; linarith
    filter_upwards [((hC.tendsto _).comp hx).eventually (gt_mem_nhds hlt)] with n hn z
    exact mem_ball_zero_iff.2 ((ContinuousMap.norm_lt_iff _ hr).1 hn z)
  obtain ⟨B, b, hb, hB⟩ := exists_trineSupportedCoefficientSequence J' hconv'' i g hr
  let A := discStructureCorrection (trineSupportedStructure (K := B))
  have hA : ContDiff ℝ 1 A := discStructureCorrection_contDiff _ (contDiff_trineSupportedStructure B)
  have hA₀ : ∀ y, A (0, y) = 0 :=
    discStructureCorrection_zero _ (trineSupportedStructure_zero B)
  obtain ⟨e, he₀, he, hreg⟩ := exists_trineWeakChart_regular_nearby hq i A hA hA₀
  have htgt : triangleBoundaryDisc hq i ∈ e.target := he ▸ e.map_source he₀
  have hξ₀ : e.symm (triangleBoundaryDisc hq i) = 0 := he ▸ e.left_inv he₀
  let ξ := fun n ↦ e.symm (x n)
  have hξ : Tendsto ξ atTop (𝓝 (0 : NativeTrineDiscDomain hq i)) := by
    have h := (e.continuousAt_symm htgt).tendsto.comp hx
    rw [hξ₀] at h
    exact h
  have hxtgt := hx.eventually (e.open_target.mem_nhds htgt)
  obtain ⟨n, hnF, hnT, hnB, hnE, hnU⟩ :=
    (((hb.prodMk_nhds hξ).eventually hreg).and (hxtgt.and (hBound.and (hrep.and hU)))).exists
  apply hbad' (σ n)
  have hE : e (ξ n) = x n := e.right_inv hnT
  have hξS : ξ n ∈ e.source := e.map_target hnT
  have hsupp := trineFixedStateLinearization_eq_supported hq (J' n) i g (b n) hr (hB n)
    e (ξ n) hξS (by simpa only [hE] using hnB) hnF.2.1
  refine ⟨i, g, ρ n, e, ξ n, he₀, he, hξS, hnU.2, hnU.1, ?_, ?_, ?_⟩
  · intro z
    rw [hE]
    exact hnE.1 z
  · rw [hE]
    exact hnE.2
  · change (trineFixedStateLinearization hq (J' n) i g e (ξ n)).IsFredholm ∧
      Surjective (trineFixedStateLinearization hq (J' n) i g e (ξ n)) ∧
      (trineFixedStateLinearization hq (J' n) i g e (ξ n)).index = 5
    rw [hsupp]
    exact hnF

end JainFirst.PaperFaithful.Pearl2
