module

public import JainFirst.Floer.ConsecutiveBlockSeedFamilyV4
public import JainFirst.Floer.ConsecutiveBlockSeedCoherence
public import JainFirst.Floer.ConsecutiveBlockSeedFamilySewing
public import JainFirst.Floer.ConsecutiveBlockSeedFamilyParameters
import all JainFirst.Floer.ConsecutiveBlockSeedFamily
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.V3.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.NativeInterface.Coherence
import all JainFirst.NativeInterface.Data
import all JainFirst.Floer.Cards.BookkeepingPerturbation

/-! Joint actual all-arity Hamiltonian selection on the single realized harmonic atlas. -/

public noncomputable section

open Complex Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (η : ℕ → ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ r v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η r p.1 p.2 v))

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFamilyFloerGeometry η hη (Base)

theorem blockSeedFamilyFloerGeometry_matchesEnds : (D).MatchesEnds := by
  intro n X d i
  dsimp only
  intro q hq x
  have h := blockFloerGeometry_matchesEnds P J hJ degree n X d i q hq x
  by_cases hn : 2 ≤ n
  · dsimp only at h ⊢
    have hZ : blockSeedFamilyHamiltonian η d ((((Base).polygonData n X d).endChart i).toFun q) x = 0 := by
      rw [blockFloerGeometry_chart d hn P X J hJ degree i hq.2]
      have hZ (r : ℕ) : blockSeedHamiltonian r (η r) d (((harmonicAffineEndRadii d hn).chart i).toFun q) x = 0 :=
        blockSeedHamiltonian_zero_on_harmonicChart d hn r (η r) i hq x
      simp only [blockSeedFamilyHamiltonian,hZ,Finset.sum_const_zero]
    simpa only [FloerGeometry.stripDataAtEnd,blockSeedFamilyFloerGeometry_pairData,blockSeedFamilyFloerGeometry_chart,
      blockSeedFamilyFloerGeometry_structure,← PolygonData.hamiltonianForm_apply,
      blockSeedFamilyFloerGeometry_form η hη (Base),hZ,add_zero] using h
  · simpa only [FloerGeometry.stripDataAtEnd,blockSeedFamilyFloerGeometry_pairData,
      blockSeedFamilyFloerGeometry_small η hη (Base) (Nat.lt_of_not_ge hn)] using h

theorem blockSeedFamilyFloerGeometry_zeroBoundaryPerturbation : (D).ZeroBoundaryPerturbation := by
  intro n X d i z hz x
  have h := blockFloerGeometry_zeroBoundaryPerturbation P J hJ degree n X d i z hz x
  rcases n with _ | n
  · simpa only [blockSeedFamilyFloerGeometry_small η hη (Base) (by decide : 0 < 2)] using h
  · have hZ : blockSeedFamilyHamiltonian η d z x = 0 := by
      have hZ (r : ℕ) : blockSeedHamiltonian r (η r) d z x = 0 :=
        blockSeedHamiltonian_zero_on_side r (η r) d i hz x
      simp only [blockSeedFamilyHamiltonian,hZ,Finset.sum_const_zero]
    simpa only [← PolygonData.hamiltonianForm_apply,blockSeedFamilyFloerGeometry_form η hη (Base),hZ,add_zero] using h

theorem blockSeedFamilyFloerGeometry_boundaryStructures
    (hP : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J) :
    BoundaryStructures (D) (fun _ ↦ J) := by
  simpa only [BoundaryStructures,blockSeedFamilyFloerGeometry_pairData,blockSeedFamilyFloerGeometry_structure] using
    blockFloerGeometry_boundaryStructures P J hJ degree hP

set_option maxHeartbeats 2400000 in
theorem blockSeedFamilyFloerGeometry_positiveAutEquivariance :
    Floer.V2.PositiveAutEquivariance (D) := by
  intro n X d e f hf z hz x
  have h := blockFloerGeometry_positiveAutEquivariance P J hJ degree n X d e f hf z hz x
  rcases n with _ | n
  · simpa only [blockSeedFamilyFloerGeometry_small η hη (Base) (by decide : 1 < 2)] using h
  · dsimp only at h ⊢
    refine ⟨fun v ↦ ?_,?_⟩
    · have hB := h.1 v
      simp only [← PolygonData.hamiltonianForm_apply] at hB ⊢
      let hn : 2 ≤ n+1+1 := by omega
      rw [blockSeedFamilyFloerGeometry_form_sum_sub η hη (Base) hn le_rfl X e,
        blockSeedFamilyFloerGeometry_form_sum_sub η hη (Base) hn le_rfl X d]
      simp only [add_apply,sum_apply,sub_apply]
      rw [hB]
      congr 1
      apply Finset.sum_congr rfl
      intro r _
      have hS := (blockSeedFloerGeometry_positiveAutEquivariance P J hJ degree r (η r) (hη r)
        (n+1) X d e f hf z hz x).1 v
      simp only [← PolygonData.hamiltonianForm_apply] at hS
      rw [hS]
    · simpa only [blockSeedFamilyFloerGeometry_structure] using h.2

set_option maxHeartbeats 1900000 in
theorem blockSeedFamilyFloerGeometry_smoothDomainDependence :
    Floer.V3.SmoothDomainDependence (D) := by
  intro m n X d U hU hd
  let A := Fin m → ℝ
  have h := blockFloerGeometry_smoothDomainDependence P J hJ degree m n X d U hU hd
  rcases n with _ | n
  · simpa only [blockSeedFamilyFloerGeometry_small η hη (Base) (by decide : 1 < 2)] using h
  · let hn : 2 ≤ n+1+1 := by omega
    have hη' (r : ℕ) (w : ℂ) : ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
        (fun p : A × ℂ × M ↦ η r p.2.1 p.2.2 w) := (hη r w).comp contMDiff_snd
    have hK := blockSeedFamilyHamiltonian_moving_smooth (fun r (_ : A) ↦ η r) hη' hU hd
    refine ⟨?_,?_,?_,?_⟩
    · refine (h.1.add (hK 1)).congr ?_
      intro p _
      simp only [blockSeedFamilyFloerGeometry,ite_eq_left hn,blockSeedFamilyPolygonData,PolygonData.withHamiltonian,Pi.add_apply]
    · refine (h.2.1.add (hK Complex.I)).congr ?_
      intro p _
      simp only [blockSeedFamilyFloerGeometry,ite_eq_left hn,blockSeedFamilyPolygonData,PolygonData.withHamiltonian,Pi.add_apply]
    · simpa only [blockSeedFamilyFloerGeometry_structure] using h.2.2.1
    · simpa only [blockSeedFamilyFloerGeometry_chart] using h.2.2.2

theorem blockSeedFamilyFloerGeometry_seidelConsistency : Floer.V4.SeidelConsistency (D) := by
  refine ⟨?_,?_⟩
  · simpa only [Floer.V4.StripEndGermEquivariance,blockSeedFamilyFloerGeometry_chart] using
      blockFloerGeometry_stripEndGerm P J hJ degree
  intro n m hn hm X Y ds d φ π hφ
  have h := (Floer.V4.blockFloerGeometry_seidelConsistency P J hJ degree).2 n m hn hm X Y ds d φ π hφ
  refine ⟨?_,?_⟩
  · simpa only [Floer.V4.InheritedEndConsistency,blockSeedFamilyFloerGeometry_chart] using h.1
  intro x₀ K hK hKS r
  refine ⟨fun v _ ↦ componentHamiltonian_tendsto_of_blockSeedFamily P J hJ degree η hη hn hm hφ x₀ K hK hKS r v,?_⟩
  have hP (k : ℕ) : Floer.V4.componentStructure (D) X (ds k) (φ k) x₀ =
      Floer.V4.componentStructure (Base) X (ds k) (φ k) x₀ := by
    funext p
    simp only [Floer.V4.componentStructure,blockSeedFamilyFloerGeometry_structure]
  have hQ : Floer.V4.componentStructure (D) Y d DiscAutomorphism.refl x₀ =
      Floer.V4.componentStructure (Base) Y d DiscAutomorphism.refl x₀ := by
    funext p
    simp only [Floer.V4.componentStructure,blockSeedFamilyFloerGeometry_structure]
  simpa only [hP,hQ] using (h.2 x₀ K hK hKS r).2

end JainFirst.NativeInterface.V2
