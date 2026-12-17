module

public import JainFirst.Floer.ConsecutiveBlockMarkedReadback
public import JainFirst.Floer.ConsecutiveBlockHamiltonianLimits
public import JainFirst.Floer.V4.BlockStructureComponentLimits
public import JainFirst.Floer.AffineHarmonicComponentLimits
import all JainFirst.Floer.V4.Coherence

/-! The literal component-limit condition for the common block polygon assignment. -/

public noncomputable section

open Complex Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.V4

open NativeInterface.V2 NativeInterface.V2.MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {L : O → Set M}
  (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
  (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)

local notation "D" => blockFloerGeometry P J hJ degree

set_option maxHeartbeats 1800000 in
/-- Arbitrary stable rescalings recover all three fields of the same selected geometry. -/
theorem blockFloerGeometry_seidelConsistency : SeidelConsistency (D) := by
  refine ⟨blockFloerGeometry_stripEndGerm P J hJ degree,?_⟩
  intro n m hn hm X Y ds d φ π hφ
  have hn' : 2 ≤ n+1 := by omega
  have hm' : 2 ≤ m+1 := by omega
  refine ⟨inheritedEndConsistency_of_harmonic_selection (D) hn hm hφ ?_ ?_,?_⟩
  · intro k i q hq
    exact blockFloerGeometry_chart (ds k) hn' P X J hJ degree i hq.2
  · intro i q hq
    exact blockFloerGeometry_chart d hm' P Y J hJ degree i hq.2
  intro x₀ K hK hKS r
  refine ⟨fun v _ ↦ componentHamiltonian_tendsto_of_block_selection hm hφ P (D)
      (fun k z hz x ↦ blockFloerGeometry_form (ds k) hn' P X J hJ degree hz x)
      (fun z hz x ↦ blockFloerGeometry_form d hm' P Y J hJ degree hz x) x₀ K hK hKS r v,?_⟩
  exact componentStructure_tendsto_of_block_selection (D) P hJ hn hm hφ
    (fun k _ hz ↦ blockFloerGeometry_structure (ds k) hn' P X J hJ degree hz)
    (fun _ hz ↦ blockFloerGeometry_structure d hm' P Y J hJ degree hz) x₀ K hK hKS r

end JainFirst.Floer.V4
