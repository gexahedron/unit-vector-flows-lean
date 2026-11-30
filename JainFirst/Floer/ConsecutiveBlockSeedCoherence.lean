module

public import JainFirst.Floer.ConsecutiveBlockCoherentData
public import JainFirst.Floer.ConsecutiveBlockSeedPointLimits
public import JainFirst.Floer.ConsecutiveBlockSeedSmooth
import all JainFirst.Floer.ConsecutiveBlockSeedGeometry
import all JainFirst.Floer.Cards.BookkeepingPerturbation
import all JainFirst.Floer.V3.Coherence
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.V2.Perturbations
import all JainFirst.Floer.PerturbationConditions
import all JainFirst.NativeInterface.Data
import all JainFirst.NativeInterface.V2.ComponentLabels

/-! The arity seed preserves the actual marked geometry and the component conditions. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ a b, HamiltonianChord (P a b) (L a) (L b) → ZMod 2)
  (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ w, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 w))

local notation "Base" => blockFloerGeometry P J hJ degree
local notation "D" => blockSeedFloerGeometry seed η hη (Base)

set_option maxHeartbeats 1300000 in
theorem blockSeedFloerGeometry_matchesEnds : (D).MatchesEnds := by
  intro n X d i
  dsimp only
  intro q hq x
  have h := blockFloerGeometry_matchesEnds P J hJ degree n X d i q hq x
  by_cases hn : 2 ≤ n
  · dsimp only at h ⊢
    have hStrip : q ∈ closedStrip := hq.2
    have hZ : blockSeedHamiltonian seed η d ((((Base).polygonData n X d).endChart i).toFun q) x = 0 := by
      rw [blockFloerGeometry_chart d hn P X J hJ degree i hStrip]
      exact blockSeedHamiltonian_zero_on_harmonicChart d hn seed η i hq x
    simpa only [FloerGeometry.stripDataAtEnd,blockSeedFloerGeometry_pairData,blockSeedFloerGeometry_chart,
      blockSeedFloerGeometry_structure,← PolygonData.hamiltonianForm_apply,
      blockSeedFloerGeometry_stable_form seed η hη (Base) hn,hZ,add_zero] using h
  · simpa only [FloerGeometry.stripDataAtEnd,blockSeedFloerGeometry_pairData,
      blockSeedFloerGeometry_small seed η hη (Base) (Nat.lt_of_not_ge hn)] using h

theorem blockSeedFloerGeometry_zeroBoundaryPerturbation : (D).ZeroBoundaryPerturbation := by
  intro n X d i z hz x
  have h := blockFloerGeometry_zeroBoundaryPerturbation P J hJ degree n X d i z hz x
  rcases n with _ | n
  · simpa only [blockSeedFloerGeometry_small seed η hη (Base) (by decide : 0 < 2)] using h
  · by_cases hn : 2 ≤ n+1
    · simpa only [← PolygonData.hamiltonianForm_apply,blockSeedFloerGeometry_stable_form seed η hη (Base) hn,
        blockSeedHamiltonian_zero_on_side seed η d i hz x,add_zero] using h
    · simpa only [blockSeedFloerGeometry_small seed η hη (Base) (Nat.lt_of_not_ge hn)] using h

theorem blockSeedFloerGeometry_boundaryStructures
    (hP : ∀ a b t, t = 0 ∨ t = 1 → (P a b).complexStructure.freezeSmooth t = J) :
    BoundaryStructures (D) (fun _ ↦ J) := by
  simpa only [BoundaryStructures,blockSeedFloerGeometry_pairData,blockSeedFloerGeometry_structure] using
    blockFloerGeometry_boundaryStructures P J hJ degree hP

omit [FiniteDimensional ℝ E] in
private theorem constant_componentLimit_of_marked {n : ℕ} (hn : 2 ≤ n+1)
    (X : Fin (n+2) → O) (d e : PolygonDomain (n+1)) (f : DiscAutomorphism)
    (hf : ∀ i, f.toFun (d.puncture i) = e.puncture i) :
    V4.ComponentLimit X X (fun _ ↦ e) d (fun _ ↦ f) id := by
  obtain ⟨hNormal,hGauge⟩ := stableNormalization_equivariant hn d e f hf
  refine ⟨surjective_id,rfl,?_ ,?_⟩
  · intro i
    change Tendsto (fun _ : ℕ ↦ f.invFun (e.puncture i)) atTop (𝓝 (d.puncture i))
    rw [← hf i,f.inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary i))]
    exact tendsto_const_nhds
  · intro i z hz
    apply Eventually.of_forall
    intro k
    have hzC := (d.side_subset_surface i hz).1
    have hy : (stableNormalizer hn d).toFun z ∈ (stableNormalizedDomain hn d).val.side i :=
      stableNormalizer_image_side hn d i ▸ mem_image_of_mem _ hz
    rw [hNormal,← stableNormalizer_image_side hn e i] at hy
    obtain ⟨y,hy,heq⟩ := hy
    have hEq : y = f.toFun z :=
      (stableNormalizer hn e).inverse.1.injOn (e.side_subset_surface i hy).1 (f.mapsTo_closed hzC)
        (heq.trans (hGauge hzC).symm)
    exact ⟨i,hEq ▸ hy,rfl⟩

set_option maxHeartbeats 2100000 in
theorem blockSeedFloerGeometry_positiveAutEquivariance : Floer.V2.PositiveAutEquivariance (D) := by
  intro n X d e f hf z hz x
  have h := blockFloerGeometry_positiveAutEquivariance P J hJ degree n X d e f hf z hz x
  rcases n with _ | n
  · simpa only [blockSeedFloerGeometry_small seed η hη (Base) (by decide : 1 < 2)] using h
  · dsimp only at h ⊢
    refine ⟨fun v ↦ ?_,?_⟩
    · let hn : 2 ≤ n+1+1 := by omega
      have hConstant := constant_componentLimit_of_marked hn X d e f hf
      have hLimit := blockSeedFloerGeometry_component_covector_tendsto P J hJ degree seed η hη
        hn hn (X := X) (Y := X) (ds := fun _ ↦ e) (d := d) (φ := fun _ ↦ f)
        ⟨n+1,n+1,rfl,rfl,id,by simpa only [Fin.cast_refl,id_eq] using hConstant⟩
        (DiscBoundaryExpansion.openDisc_subset_surface d hz) x v
      have hEq := tendsto_nhds_unique hLimit tendsto_const_nhds
      have hClosed : closedDisc ∈ 𝓝 z := mem_of_superset (isOpen_ball.mem_nhds hz) ball_subset_closedBall
      simpa only [PolygonData.hamiltonianForm_apply,fderivWithin_of_mem_nhds hClosed] using hEq.symm
    · simpa only [blockSeedFloerGeometry_structure] using h.2

set_option maxHeartbeats 2100000 in
theorem blockSeedFloerGeometry_smoothDomainDependence (hr : 2 ≤ seed) :
    Floer.V3.SmoothDomainDependence (D) := by
  intro m n X d U hU hd
  let A := Fin m → ℝ
  have h := blockFloerGeometry_smoothDomainDependence P J hJ degree m n X d U hU hd
  rcases n with _ | n
  · simpa only [blockSeedFloerGeometry_small seed η hη (Base) (by decide : 1 < 2)] using h
  · let hn : 2 ≤ n+1+1 := by omega
    have hη' (w : ℂ) : ContMDiff (𝓘(ℝ,A).prod (𝓘(ℝ,ℂ).prod I)) 𝓘(ℝ) ∞
        (fun p : A × ℂ × M ↦ η p.2.1 p.2.2 w) := (hη w).comp contMDiff_snd
    have hK := blockSeedHamiltonian_moving_smooth seed hr (fun _ : A ↦ η) hη' hU hd
    refine ⟨?_,?_,?_,?_⟩
    · refine (h.1.add (hK 1)).congr ?_
      intro p _
      simp only [blockSeedFloerGeometry,ite_eq_left hn,blockSeedPolygonData,PolygonData.withHamiltonian,Pi.add_apply]
    · refine (h.2.1.add (hK Complex.I)).congr ?_
      intro p _
      simp only [blockSeedFloerGeometry,ite_eq_left hn,blockSeedPolygonData,PolygonData.withHamiltonian,Pi.add_apply]
    · simpa only [blockSeedFloerGeometry_structure] using h.2.2.1
    · simpa only [blockSeedFloerGeometry_chart] using h.2.2.2

set_option maxHeartbeats 2000000 in
theorem blockSeedFloerGeometry_seidelConsistency : Floer.V4.SeidelConsistency (D) := by
  refine ⟨?_,?_⟩
  · simpa only [Floer.V4.StripEndGermEquivariance,blockSeedFloerGeometry_chart] using
      blockFloerGeometry_stripEndGerm P J hJ degree
  intro n m hn hm X Y ds d φ π hφ
  have h := (Floer.V4.blockFloerGeometry_seidelConsistency P J hJ degree).2 n m hn hm X Y ds d φ π hφ
  refine ⟨?_,?_⟩
  · simpa only [Floer.V4.InheritedEndConsistency,blockSeedFloerGeometry_chart] using h.1
  intro x₀ K hK hKS r
  refine ⟨fun v _ ↦ componentHamiltonian_tendsto_of_blockSeed hm hφ P J hJ degree seed η hη hn x₀ K hK hKS r v,?_⟩
  have hP (k : ℕ) : Floer.V4.componentStructure (D) X (ds k) (φ k) x₀ =
      Floer.V4.componentStructure (Base) X (ds k) (φ k) x₀ := by
    funext p
    simp only [Floer.V4.componentStructure,blockSeedFloerGeometry_structure]
  have hQ : Floer.V4.componentStructure (D) Y d DiscAutomorphism.refl x₀ =
      Floer.V4.componentStructure (Base) Y d DiscAutomorphism.refl x₀ := by
    funext p
    simp only [Floer.V4.componentStructure,blockSeedFloerGeometry_structure]
  simpa only [hP,hQ] using (h.2 x₀ K hK hKS r).2

end JainFirst.NativeInterface.V2
