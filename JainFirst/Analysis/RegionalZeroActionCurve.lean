module

public import JainFirst.Analysis.SmoothLocalActionFromObservations

/-!
# Actual shift curves at every nearby regional zero

The smooth action in the original zero chart supplies a smooth ambient
curve at every zero in one ambient open neighbourhood. The curve remains
in the original region and represents the literal physical shifts.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ContDiff Topology

namespace JainFirst.Analysis

set_option autoImplicit false

variable {X Y M : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [TopologicalSpace M]
  {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hzero : f 0 = 0}
  {physical : X → M} {shift : ℝ → M → M}

namespace SmoothRegionalZeroAction

omit [TopologicalSpace M] in
/-- A smooth regional zero action produces actual physical shift curves
at every zero in one ambient open neighbourhood, for the same equation
and the same original region. No smooth ambient action is required. -/
theorem exists_regionalShiftCurves
    (T : SmoothRegionalZeroAction f D U hzero physical shift) (hU : IsOpen U) :
    ∃ N : Set X, IsOpen N ∧ (0 : X) ∈ N ∧ N ⊆ U ∧
      ∀ b ∈ N, f b = 0 →
        ∃ g : ℝ → X, g 0 = b ∧ ContDiffAt ℝ ∞ g 0 ∧
          ∀ᶠ a : ℝ in 𝓝 0,
            g a ∈ U ∧ f (g a) = 0 ∧ physical (g a) = shift a (physical b) := by
  let S : Set ↥{x | f x = 0} := T.chart.source ∩ T.chart ⁻¹' T.base
  have hS : IsOpen S := T.chart.isOpen_inter_preimage T.base_open
  have hS₀ : (⟨0,hzero⟩ : ↥{x | f x = 0}) ∈ S := by
    refine ⟨T.zero_source,?_⟩
    change T.chart ⟨0,hzero⟩ ∈ T.base
    rw [T.chart_zero]
    exact T.base_zero
  obtain ⟨W,hW,hWS⟩ := isOpen_induced_iff.mp hS
  have hW₀ : (0 : X) ∈ W := by
    change (⟨0,hzero⟩ : ↥{x | f x = 0}) ∈ Subtype.val ⁻¹' W
    rw [hWS]
    exact hS₀
  refine ⟨U ∩ W,hU.inter hW,⟨T.source_region _ T.zero_source,hW₀⟩,
    inter_subset_left,?_⟩
  intro b hb hzeroB
  let z : ↥{x | f x = 0} := ⟨b,hzeroB⟩
  have hzS : z ∈ S := by
    rw [← hWS]
    exact hb.2
  let k := T.chart z
  have hk : k ∈ T.base := hzS.2
  have hPair₀ : ((0 : ℝ),k) ∈ T.domain := T.zero_pairs k hk
  have hInverse : ((T.chart.symm k : ↥{x | f x = 0}) : X) = b :=
    congrArg Subtype.val (T.chart.left_inv hzS.1)
  let g (a : ℝ) : X := ((T.chart.symm (T.action (a,k)) : ↥{x | f x = 0}) : X)
  refine ⟨g,?_,?_,?_⟩
  · change ((T.chart.symm (T.action (0,k)) : ↥{x | f x = 0}) : X) = b
    rw [T.action_zero k hk]
    exact hInverse
  · have hState : ContDiffAt ℝ ∞
        (fun q : ℝ × D.ker ↦ ((T.chart.symm (T.action q) : ↥{x | f x = 0}) : X))
        (0,k) :=
      T.state_smooth.contDiffAt (T.domain_open.mem_nhds hPair₀)
    have hPairSmooth : ContDiffAt ℝ ∞ (fun a : ℝ ↦ (a,k)) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    change ContDiffAt ℝ ∞
      ((fun q : ℝ × D.ker ↦ ((T.chart.symm (T.action q) : ↥{x | f x = 0}) : X)) ∘
        (fun a : ℝ ↦ (a,k))) 0
    exact ContDiffAt.comp (f := fun a : ℝ ↦ (a,k))
      (g := fun q : ℝ × D.ker ↦ ((T.chart.symm (T.action q) : ↥{x | f x = 0}) : X))
      (0 : ℝ) hState hPairSmooth
  · have hPair : ContinuousAt (fun a : ℝ ↦ (a,k)) 0 :=
      continuousAt_id.prodMk continuousAt_const
    have hDomain : ∀ᶠ a : ℝ in 𝓝 0, (a,k) ∈ T.domain :=
      hPair.preimage_mem_nhds (T.domain_open.mem_nhds hPair₀)
    filter_upwards [hDomain] with a ha
    have hgSource : T.chart.symm (T.action (a,k)) ∈ T.chart.source :=
      T.chart.map_target (T.base_target (T.action_mem (a,k) ha))
    refine ⟨T.source_region _ hgSource,(T.chart.symm (T.action (a,k))).property,?_⟩
    have hPhysical := T.physical_shift (a,k) ha
    rw [hInverse] at hPhysical
    exact hPhysical

end SmoothRegionalZeroAction

end JainFirst.Analysis
