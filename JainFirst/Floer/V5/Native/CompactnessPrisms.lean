module

public import JainFirst.StripCompactnessClass
public import JainFirst.StripCompactnessDiscreteGap
import all JainFirst.RelativeEvaluation
import Mathlib.Topology.Algebra.Order.Field

/-!
# Curvature-corrected conservation under labelled prisms

An actual labelled prism conserves the relative class. With interior Hamiltonian
perturbations the conserved quantity is energy plus integrated curvature. Thus
convergence of the signed curvature integrals, together with the prism and the
component energy identities, proves energy conservation. Equality or convergence
of the uncorrected energies is not assumed.

The prism, the component energy/class comparisons, and convergence of curvature
are explicit open geometric inputs to `native_compactness`. The finite-family
gap lemma uses the previously proved affine-lattice gap, and applies to native
intersection-indexed families without introducing Hamiltonian chords.
-/

public noncomputable section

open AlgebraicTopology CategoryTheory Filter HomologicalComplex
open HomologicalComplex.homotopyCofiber
open scoped BigOperators Topology

namespace JainFirst.Floer.V5_1.NativeCompactness

local notation "Zₘ" => ModuleCat.of ℤ ℤ
local notation "Cₛ" X => SSet.chainComplex (TopCat.toSSet.obj X) Zₘ

variable {ι κ : Type} {X : TopCat.{0}} {L : κ → Set X}

/-- A labelled prism identifies the discrepancy in geometric energy exactly with
the opposite discrepancy in integrated curvature. No curvature is discarded. -/
theorem energy_error_eq_curvature_error_of_prism [Fintype ι]
    (area : PolygonClass X L →+ ℝ)
    {c : (Cₛ X).X 2} {l : (labelledChains X L).X 1}
    {a : ι → (Cₛ X).X 2} {b : ι → (labelledChains X L).X 1}
    {energy curvature : ℝ} {componentEnergy componentCurvature : ι → ℝ}
    (henergy : energy = area (PolygonClass.ofChains L c l) - curvature)
    (hcomponent : ∀ i, componentEnergy i =
      area (PolygonClass.ofChains L (a i) (b i)) - componentCurvature i)
    (W : (polygonComplex X L).X 3)
    (hprism :
      inrX (labelledInclusion X L) 2 c - inlX (labelledInclusion X L) 1 2 rfl l -
        ∑ i, (inrX (labelledInclusion X L) 2 (a i) -
          inlX (labelledInclusion X L) 1 2 rfl (b i)) =
        (polygonComplex X L).d 3 2 W) :
    energy - ∑ i, componentEnergy i = (∑ i, componentCurvature i) - curvature := by
  rw [henergy, StripCompactness.evaluation_eq_sum_of_prism area W hprism]
  simp_rw [hcomponent]
  rw [Finset.sum_sub_distrib]
  ring

/-- Stable labelled prisms and convergence of the signed curvature integrals give
class preservation and exact energy conservation in the limit. The curvature
convergence is a separate analytic obligation for the coherent native K-data. -/
theorem energy_conservation_of_curvature_prisms [Fintype ι]
    (area : PolygonClass X L →+ ℝ)
    {c : ℕ → (Cₛ X).X 2} {l : ℕ → (labelledChains X L).X 1}
    {a : ι → (Cₛ X).X 2} {b : ι → (labelledChains X L).X 1}
    {energy curvature : ℕ → ℝ} {componentEnergy componentCurvature : ι → ℝ}
    (henergy : ∀ n, energy n = area (PolygonClass.ofChains L (c n) (l n)) - curvature n)
    (hcomponent : ∀ i, componentEnergy i =
      area (PolygonClass.ofChains L (a i) (b i)) - componentCurvature i)
    (hprism : ∀ᶠ n in atTop, ∃ W : (polygonComplex X L).X 3,
      inrX (labelledInclusion X L) 2 (c n) - inlX (labelledInclusion X L) 1 2 rfl (l n) -
        ∑ i, (inrX (labelledInclusion X L) 2 (a i) -
          inlX (labelledInclusion X L) 1 2 rfl (b i)) =
        (polygonComplex X L).d 3 2 W)
    (hcurvature : Tendsto curvature atTop (𝓝 (∑ i, componentCurvature i))) :
    (∀ᶠ n in atTop, PolygonClass.ofChains L (c n) (l n) =
      ∑ i, PolygonClass.ofChains L (a i) (b i)) ∧
      Tendsto energy atTop (𝓝 (∑ i, componentEnergy i)) := by
  have hclass : ∀ᶠ n in atTop, PolygonClass.ofChains L (c n) (l n) =
      ∑ i, PolygonClass.ofChains L (a i) (b i) := by
    filter_upwards [hprism] with n hn
    obtain ⟨W, hW⟩ := hn
    exact StripCompactness.class_eq_sum_of_prism W hW
  have heq : ∀ᶠ n in atTop, energy n =
      (∑ i, componentEnergy i) + ((∑ i, componentCurvature i) - curvature n) := by
    filter_upwards [hprism] with n hn
    obtain ⟨W, hW⟩ := hn
    linarith [energy_error_eq_curvature_error_of_prism area (henergy n)
      hcomponent W hW]
  refine ⟨hclass, ?_⟩
  have hlim := (tendsto_const_nhds (x := ∑ i, componentEnergy i)).add
    ((tendsto_const_nhds (x := ∑ i, componentCurvature i)).sub hcurvature)
  simp only [sub_self, add_zero] at hlim
  exact hlim.congr' (heq.mono fun _ hn ↦ hn.symm)

/-- Discrete same-corner periods give a single positive gap for finitely many
intersection pairs. Positivity and the energy-period comparison are precise inputs;
no index-energy identity or compactification is assumed. -/
theorem exists_uniform_intersection_energy_gap {C : Type*} [Finite C]
    (S : C → C → Type*) (energy : ∀ i j, S i j → ℝ)
    (nonconstant : ∀ i j, S i j → Prop) {q : ℝ} (hq : 0 < q)
    (hpos : ∀ i j u, nonconstant i j u → 0 < energy i j u)
    (hperiod : ∀ i j u v, ∃ k : ℤ, energy i j u - energy i j v = q * k) :
    ∃ δ > 0, ∀ i j u, nonconstant i j u → δ ≤ energy i j u := by
  classical
  have hpair (p : C × C) : ∃ δ > 0,
      ∀ u : S p.1 p.2, nonconstant p.1 p.2 u → δ ≤ energy p.1 p.2 u := by
    by_cases h : Nonempty (S p.1 p.2)
    · let v := Classical.choice h
      obtain ⟨δ, hδ, hgap⟩ := StripCompactness.exists_pos_affine_lattice_gap
        (energy p.1 p.2 v) hq
      refine ⟨δ, hδ, fun u hu ↦ ?_⟩
      obtain ⟨k, hk⟩ := hperiod p.1 p.2 u v
      have heq : energy p.1 p.2 u = energy p.1 p.2 v + q * k := by linarith
      rw [heq]
      exact hgap k (heq ▸ hpos p.1 p.2 u hu)
    · exact ⟨1, one_pos, fun u _ ↦ (h ⟨u⟩).elim⟩
  choose d hd hgap using hpair
  have hnear : ∀ᶠ r : ℝ in 𝓝 0, ∀ p, r < d p :=
    eventually_all.2 fun p ↦ gt_mem_nhds (hd p)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnear
  refine ⟨δ / 2, half_pos hδ, fun i j u hu ↦ ?_⟩
  have hsmall : δ / 2 < d (i, j) := hball (by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
    exact half_lt_self hδ) (i, j)
  exact hsmall.le.trans (hgap (i, j) u hu)

end JainFirst.Floer.V5_1.NativeCompactness
