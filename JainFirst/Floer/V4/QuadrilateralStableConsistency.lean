module

public import JainFirst.Floer.TwoInputFloerGeometry
public import JainFirst.Floer.V4.RecoveredTwoInputConsistency
public import JainFirst.NativeInterface.V2.QuadrilateralComponentCoverage
import all JainFirst.NativeInterface.V2.QuadrilateralComponentCoverage
import all JainFirst.NativeInterface.V2.QuadrilateralEndpointRecovery
import all JainFirst.NativeInterface.V2.CommonOutputSewingClassification
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! The shared actual Floer geometry satisfies the V4 clauses on every normalized
quadrilateral sequence with an actual triangular component limit. -/

open Filter Set TauCeti Topology
open scoped ContDiff Manifold Topology

public noncomputable section

namespace JainFirst.Floer.V4

open NativeInterface NativeInterface.V2 NativeInterface.V2.CommonOutputSewing

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}

set_option backward.isDefEq.respectTransparency false

/-- Every actual triangle component of a normalized quadrilateral sequence has
the literal inherited-end and Hamiltonian and almost-complex-structure convergence
for the same chosen Floer geometry. The data on any complementary interior
region are arbitrary. -/
theorem twoInputFloerGeometry_quadrilateralStableConsistency
    (P : O → O → StripData form) (J : SmoothAlmostComplexStructure I M) (hJ : form.Compatible J)
    (degree : ∀ X Y, HamiltonianChord (P X Y) (L X) (L Y) → ZMod 2)
    (interior : ∀ (_X : Fin 4 → O) (d : NormalizedDomain 3), PolygonData d.val form)
    (X : Fin 4 → O) (Y : Fin 3 → O) (ds : ℕ → PolygonDomain 3)
    (hds : ∀ k, ds k ∈ NormalizedDomain 3) (d : PolygonDomain 2)
    (φ : ℕ → DiscAutomorphism) (π : Fin 4 → Fin 3) (hφ : ComponentLimit X Y ds d φ π) :
    StableComponentConvergence (twoInputFloerGeometry P J hJ degree interior) X Y ds d φ π := by
  let D := twoInputFloerGeometry P J hJ degree interior
  have hC := twoInputFloerGeometry_triangle P J hJ degree interior
  obtain ⟨s, seq, hseq, hzero, _⟩ := quadrilateralEndpointChart_recovers X Y
    (fun k ↦ ⟨ds k, hds k⟩) d φ π hφ
  obtain ⟨σ, hp, heq⟩ := quadPositiveTail (hseq.mono fun _ hk ↦ hk.1)
  have ht : (fun k ↦ (quadrilateralEndpointChart s (σ k)).val) =ᶠ[atTop] ds := by
    filter_upwards [hseq, heq] with k hk he
    rw [← he]
    exact congrArg Subtype.val hk.2
  have hσ := hzero.congr' heq
  fin_cases s
  · let A := quadrilateralRootLabels 0 X
    let B := quadrilateralChildLabels 0 X
    have hl : oneNodeParentLabels A B = X := firstParentLabels_of_quadrilateral X
    have ht' : (fun k ↦ oneNodeParentDomain (σ k)) =ᶠ[atTop] ds := ht
    have hModel := componentLimit_changeParentsEventually ht'.symm hφ
    rw [← hl] at hModel
    have h := firstInputStableConsistency_of_shared_data (by decide : 1 ≤ 1) D P A B rfl rfl J hJ σ hp hσ
      (Eventually.of_forall fun k ↦ twoInputFloerGeometry_firstParent P J hJ degree interior _ _ (hp k))
      hC Y d φ π hModel
    rw [hl] at h
    exact h.congr_parent_domains ht'
  · let A := quadrilateralRootLabels 1 X
    let B := quadrilateralChildLabels 1 X
    let r (k : ℕ) := secondInputSewingRadius (σ k)
    have hr (k : ℕ) : 0 < r k := secondInputSewingRadius_pos _ (hp k)
    have hr' (k : ℕ) : r k < 1 / 2 := secondInputSewingRadius_lt _
    have hs (k : ℕ) : secondInputDilation (r k) (hr k) < 1 / 16 := secondInputSewingRadius_dilation _ (hp k)
    have hrzero : Tendsto r atTop (𝓝 0) := secondInputSewingRadius_tendsto_zero σ hσ
    have ht' : (fun k ↦ (secondInputParent (r k) (hr k) (hr' k)).val) =ᶠ[atTop] ds := by
      filter_upwards [ht] with k hk
      exact (secondInputSewingChart_apply_of_positive (σ k) (hp k)).symm.trans hk
    have hl : oneNodeSecondParentLabels A B = X := secondParentLabels_of_quadrilateral X
    have hModel := componentLimit_changeParentsEventually ht'.symm hφ
    rw [← hl] at hModel
    have h := secondInputStableConsistency_of_shared_data (by decide : 1 ≤ 1) D P A B rfl rfl J hJ
      r hr hr' hs hrzero
      (Eventually.of_forall fun k ↦ twoInputFloerGeometry_secondParent P J hJ degree interior _ _ (hp k))
      hC Y d φ π hModel
    rw [hl] at h
    exact h.congr_parent_domains ht'

end JainFirst.Floer.V4
