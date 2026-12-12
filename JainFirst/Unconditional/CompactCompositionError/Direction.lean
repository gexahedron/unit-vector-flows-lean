module

public import JainFirst.Unconditional.CompactCompositionError.Exterior
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Pairwise.HamiltonianImageContinuationVariation

/-! The actual Hamiltonian column has a uniform ambient bound on the middle window. The estimate uses the compact product of the source window and the entire target. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactCompositionError

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "Band" => Set.prod (univ : Set ℝ) Width


open Bundle
local notation "IS" => 𝓘(ℝ, Point)
variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {γ : C(ChordInterval, M)}


theorem direction_bound [FiniteDimensional ℝ E] [CompactSpace M]
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    (hω : form.IsNondegenerate) (P : StripData form) (K : ContinuationHamiltonian I M) :
    ∃ B > (0 : ℝ), ∀ z ∈ openStrip, |z.1| ≤ 1 →
      ∀ D : ContinuationData form, D.ExactOnStripData P {z.1} →
      ∀ U : C(Square, M),
      ‖(show A from mfderiv I 𝓘(ℝ, A) i (stripMap U z)
        (continuationHamiltonianDirection D U K z))‖ ≤ B := by
  let J := (ContinuationData.ofStripData P).complexStructure
  let f : Point × M → TangentBundle I M := fun q ↦
    ⟨q.2, J.tangentEndomorphism q
      (form.hamiltonianVectorField (fun x ↦ K (q.1,x)) q.2)⟩
  have hK : ContMDiff ((IS).prod I) 𝓘(ℝ) ((0 : WithTop ℕ∞) + 1)
      (uncurry (fun z x ↦ K (z, x))) := K.contMDiff.of_le (by simp)
  have hX := (hω.contMDiff_hamiltonianVectorField_uncurry (J := IS) (n := 0)
    (by simp) hK).continuous
  have hf : Continuous f :=
    J.contMDiff_tangentEndomorphism.continuous.clm_bundle_apply hX
  let read : TangentBundle I M → A := fun p ↦ mfderiv I 𝓘(ℝ, A) i p.1 p.2
  have hread : Continuous read := by
    have ht := i.contMDiff.continuous_tangentMap (by simp)
    have h : Continuous (fun p : TangentBundle I M ↦
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)
          (tangentMap I 𝓘(ℝ, A) (i : M → A) p)).2) :=
      continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, A)).continuous.comp ht)
    exact h.congr (fun _ ↦ rfl)
  have hc : IsCompact ((Icc (-1 : ℝ) 1 ×ˢ Width) ×ˢ (univ : Set M)) :=
    (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn (hread.comp hf).continuousOn
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro z hz hw D hD U
  have hj : D.complexStructure.tangentEndomorphism (z,stripMap U z) =
      J.tangentEndomorphism (z,stripMap U z) :=
    hD.complexStructure z.1 rfl z.2 (stripMap U z)
  unfold continuationHamiltonianDirection
  rw [hj]
  exact (hB (z,stripMap U z) ⟨⟨abs_le.mp hw,Ioo_subset_Icc_self hz⟩,mem_univ _⟩).trans
    (le_max_right _ _)

end JainFirst.Unconditional.CompactCompositionError
