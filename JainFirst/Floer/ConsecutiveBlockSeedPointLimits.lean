module

public import JainFirst.Floer.ConsecutiveBlockSeedV4Limits
public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
import all JainFirst.Floer.V4.Coherence
import all JainFirst.Floer.PolygonDataTransport

/-! Order zero readback in a fixed target chart, with the original component arities. -/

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

variable (seed : ℕ) (η : ℂ → M → ℂ →L[ℝ] ℝ)
  (hη : ∀ v, ContMDiff (𝓘(ℝ,ℂ).prod I) 𝓘(ℝ) ∞ (fun p : ℂ × M ↦ η p.1 p.2 v))

local notation "D" => blockSeedFloerGeometry seed η hη (blockFloerGeometry P J hJ degree)

set_option maxHeartbeats 1500000 in
/-- The actual fixed-point coefficient limit of the selected all-arity
field, ready for reading the nodal value of any signed local extension. -/
theorem blockSeedFloerGeometry_component_covector_tendsto
    {n m : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    {X : Fin (n+1) → O} {Y : Fin (m+1) → O}
    {ds : ℕ → PolygonDomain n} {d : PolygonDomain m} {φ : ℕ → DiscAutomorphism}
    (h : ∃ (r s : ℕ) (hn : n = r+1) (hm : m = s+1),
      ∃ π : Fin (r+2) → Fin (s+2),
        V4.ComponentLimit
          (fun i ↦ X (Fin.cast (congrArg (·+1) hn.symm) i))
          (fun i ↦ Y (Fin.cast (congrArg (·+1) hm.symm) i))
          (fun k ↦ hn ▸ ds k) (hm ▸ d) φ π)
    {z : ℂ} (hz : z ∈ d.surface) (x : M) (v : ℂ) :
    Tendsto (fun k ↦ ((D).polygonData n X (ds k)).hamiltonianForm ((φ k).toFun z) x
        (fderivWithin ℝ (φ k).toFun closedDisc z v))
      atTop (𝓝 (((D).polygonData m Y d).hamiltonianForm z x v)) := by
  obtain ⟨r,s,rfl,rfl,π,hφ⟩ := h
  have hφ' : V4.ComponentLimit X Y ds d φ π := by simpa only [Fin.cast_refl,id_eq] using hφ
  let e := extChartAt I x
  let a : ℂ × E := (z,e x)
  let K : Set (ℂ × E) := {a}
  have hx : x ∈ e.source := mem_extChartAt_source x
  have ha : a ∈ d.surface ×ˢ e.target := ⟨hz,e.map_source hx⟩
  have hK : K ⊆ d.surface ×ˢ e.target := singleton_subset_iff.mpr ha
  have hj := componentHamiltonian_tendsto_of_blockSeed (show 1 ≤ s by omega) hφ' P J hJ degree
    seed η hη (show 1 ≤ r by omega) x K isCompact_singleton hK 0 v
  have hU : TendstoUniformlyOn
      (fun k (p : ℂ × E) ↦ V4.componentHamiltonian (D) X (ds k) (φ k) v p.1 (e.symm p.2))
      (fun p : ℂ × E ↦ V4.componentHamiltonian (D) Y d DiscAutomorphism.refl v p.1 (e.symm p.2))
      atTop K := by
    simpa only [Metric.tendstoUniformlyOn_iff,dist_iteratedFDerivWithin_zero] using hj
  have hAt := hU.tendsto_at (show a ∈ K from mem_singleton a)
  have he := e.left_inv hx
  have hId : fderivWithin ℝ DiscAutomorphism.refl.toFun closedDisc z = ContinuousLinearMap.id ℝ ℂ :=
    (hasFDerivAt_id z).hasFDerivWithinAt.fderivWithin (DiscAutomorphism.uniqueDiffOn_closedDisc z hz.1)
  simpa only [a,he,V4.componentHamiltonian,← PolygonData.hamiltonianForm_apply,hId,
    ContinuousLinearMap.id_apply,show DiscAutomorphism.refl.toFun z = z from rfl] using hAt

end JainFirst.NativeInterface.V2
