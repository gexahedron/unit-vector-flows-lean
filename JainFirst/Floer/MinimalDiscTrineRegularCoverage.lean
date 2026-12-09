module

public import JainFirst.Floer.MinimalDiscTrineCompactChart
public import JainFirst.Floer.MinimalDiscTrineWeakCoverage
public import JainFirst.Floer.MinimalDiscTrineLocalRegularity
import all JainFirst.Floer.Cards.MinimalDiscCompactnessClass
import all JainFirst.DiscLinearization
import all JainFirst.Floer.MinimalDiscTrineWeakCoverage

/-!
# Actual regular weak-chart coverage of nearby minimal trine discs

Compactness chooses the rotated target chart and source automorphism, and
strong Sobolev convergence puts the extracted map inside the constructed
regular chart. This proves coverage of *every* genuine nearby Maslov-two
trine disc, after source reparametrization, for a smooth tame family through
the product structure. No global chart-coverage or perturbed regularity
hypothesis is used. Product branes and smooth quotients are separate.
-/

public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal

namespace JainFirst.PaperFaithful.Pearl2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => TrineComplexCoordinates
local notation "K" => closedBall (0 : ℂ) 1

private local instance : Module ℝ TrineComplexCoordinates :=
  Module.restrictScalars ℝ ℂ TrineComplexCoordinates

private local instance : NormedSpace ℝ TrineComplexCoordinates :=
  NormedSpace.restrictScalars ℝ ℂ TrineComplexCoordinates

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- A genuine physical disc lies in a regular weak chart after an actual
source automorphism. The equation, target and boundary carrier, chart,
relative class and state derivative are the literal geometric ones. -/
@[expose] def HasNativeTrineRegularChart (hq : 2 < q)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (hCJ : ∀ i g, ContDiff ℝ 1 (trineDiscStructureInChart J i g))
    (t : T) (u : HolomorphicDisc triangleModel triangle (J t)) : Prop :=
  ∃ (i : Fin 3) (g : TriangleRotationGroup) (ρ : DiscAutomorphism)
      (e : OpenPartialHomeomorph (NativeTrineDiscDomain hq i)
        (boundaryMapSet hq (triangleChartLagrangian i))) (ξ : NativeTrineDiscDomain hq i),
    0 ∈ e.source ∧ e 0 = triangleBoundaryDisc hq i ∧ ξ ∈ e.source ∧
    u.val.relClass = trineDiagonalBasis i ∧
    MapsTo (u.val ∘ ρ.toFun) closedDisc (trineRotatedAffineChart i g).source ∧
    (∀ z : K, representativeL hq (e ξ).val z = trineRotatedAffineChart i g (u.val (ρ.toFun z))) ∧
    let A := discStructureCorrection (trineDiscStructureInChart J i g)
    let hA := (discStructureCorrection_contDiff _ (hCJ i g)).continuous
    let D := trineWeakStateLinearization hq i e A hA (t, ξ)
    parametricDiscDbar hq A hA (t, (e ξ).val) = 0 ∧
    D.IsFredholm ∧ Surjective D ∧ D.index = 5

/-- All actual nearby Maslov-two trine discs in a smooth tame family through
J₀ are covered, up to source automorphism, by the genuine regular state
charts. The coordinate smoothness/convergence hypotheses concern only the
ambient almost-complex family, not the moduli space or any Fredholm operator. -/
theorem eventually_trine_hasNativeRegularChart (hq : 2 < q)
    (J : T → SmoothAlmostComplexStructure triangleModel TrineProduct)
    (h₀ : J 0 = triangleProductStructure) (hJ : ∀ t, trineProductForm.Tames (J t))
    (hconv : ∀ s : ℕ → T, Tendsto s atTop (𝓝 0) → StructuresConverge (J ∘ s) triangleProductStructure)
    (hCJ : ∀ i g, ContDiff ℝ 1 (trineDiscStructureInChart J i g)) :
    ∀ᶠ t in 𝓝 (0 : T), ∀ u : HolomorphicDisc triangleModel triangle (J t),
      trineRelativeMaslov u.val.relClass = 2 → HasNativeTrineRegularChart hq J hCJ t u := by
  classical
  by_contra H
  have hbad : ∃ᶠ t in 𝓝 (0 : T), ∃ u : HolomorphicDisc triangleModel triangle (J t),
      trineRelativeMaslov u.val.relClass = 2 ∧ ¬ HasNativeTrineRegularChart hq J hCJ t u := by
    apply (not_eventually.1 H).mono
    intro t ht
    push Not at ht
    exact ht
  obtain ⟨s, hs, hdisc⟩ := exists_seq_forall_of_frequently hbad
  choose u hu hbad' using hdisc
  obtain ⟨σ, i, g, ρ, hσ, hU, hj⟩ := trine_maslovTwo_rotatedAffine_limit (J ∘ s)
    (fun n ↦ hJ (s n)) (hconv s hs) u hu
  let r : ℕ → T := s ∘ σ
  have hr : Tendsto r atTop (𝓝 (0 : T)) := hs.comp hσ.tendsto_atTop
  let w (n : ℕ) : HolomorphicDisc triangleModel triangle (J (r n)) :=
    ⟨(u (σ n)).val.reparametrize (ρ n), (u (σ n)).property.reparametrize (ρ n)⟩
  let A := discStructureCorrection (trineDiscStructureInChart J i g)
  have hA : ContDiff ℝ 1 A := discStructureCorrection_contDiff _ (hCJ i g)
  have hA₀ : ∀ x, A (0, x) = 0 := by
    apply discStructureCorrection_zero
    intro x
    change (J 0).chartPushforward (trineRotatedAffineChart i g).toOpenPartialHomeomorph x = _
    rw [h₀, trineRotatedAffineChart_productCoefficient]
  obtain ⟨e, he₀, he, hreg⟩ := exists_trineWeakChart_regular_nearby hq i A hA hA₀
  obtain ⟨x, hx, hrep⟩ := exists_strongTrineCoordinates_of_rotatedAffineJets hq i g J r w
    (hU.mono fun _ hn ↦ hn.1) hj hA.continuous
  have htgt : triangleBoundaryDisc hq i ∈ e.target := he ▸ e.map_source he₀
  have hξ₀ : e.symm (triangleBoundaryDisc hq i) = 0 := he ▸ e.left_inv he₀
  let ξ := fun n ↦ e.symm (x n)
  have hξ : Tendsto ξ atTop (𝓝 (0 : NativeTrineDiscDomain hq i)) := by
    have h := (e.continuousAt_symm htgt).tendsto.comp hx
    rw [hξ₀] at h
    exact h
  have hxtgt := hx.eventually (e.open_target.mem_nhds htgt)
  obtain ⟨n, hn⟩ : ∃ n, (let D := trineWeakStateLinearization hq i e A hA.continuous (r n, ξ n)
      D.IsFredholm ∧ Surjective D ∧ D.index = 5) ∧
      x n ∈ e.target ∧
      ((∀ z : K, representativeL hq (x n).val z = trineRotatedAffineChart i g ((w n).val z)) ∧
        parametricDiscDbar hq A hA.continuous (r n, (x n).val) = 0) ∧
      MapsTo ((u (σ n)).val ∘ (ρ n).toFun) closedDisc (trineRotatedAffineChart i g).source ∧
      (u (σ n)).val.relClass = trineDiagonalBasis i :=
    (((hr.prodMk_nhds hξ).eventually hreg).and (hxtgt.and (hrep.and hU))).exists
  apply hbad' (σ n)
  have hE : e (ξ n) = x n := e.right_inv hn.2.1
  refine ⟨i, g, ρ n, e, ξ n, he₀, he, e.map_target hn.2.1, hn.2.2.2.2, hn.2.2.2.1, ?_, ?_,
    hn.1.1, hn.1.2.1, hn.1.2.2⟩
  · intro z
    rw [hE]
    exact hn.2.2.1.1 z
  · change parametricDiscDbar hq A hA.continuous (r n, (e (ξ n)).val) = 0
    rw [hE]
    exact hn.2.2.1.2

end JainFirst.PaperFaithful.Pearl2
