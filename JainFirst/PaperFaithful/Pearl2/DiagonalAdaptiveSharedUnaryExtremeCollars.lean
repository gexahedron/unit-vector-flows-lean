module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryCollarExclusion
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnaryCollarExclusion
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveFlags
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBreaks
import all JainFirst.PaperFaithful.Pearl2.TopUnaryPhase

/-! All bounded intermediate fields preserve the actual one-disc minimum
and top expected-one branches near the colliding marks. -/

public noncomputable section

open Filter Function Projectivization Set TauCeti
open JainFirst.Floer.V5.Morse3
open scoped LinearAlgebra.Projectivization Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

local notation "e" => trineShearCoordinates
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)

private theorem stable_minimum_open : IsOpen ((Φ).stableSet p₀) := by
  have h : (Φ).stableSet p₀ = (e) ⁻¹' affineOpen (0 : Fin 4) := by
    ext q
    rw [trineAdaptive_same_stable, FirstUnaryBreaks.stable_iff_projective, rp3SymmetricField_mem_stableSet_iff]
    have hv : ∀ j : Fin 4, ¬ j < (0 : Fin 4) := by decide
    change (e q ∈ affineOpen (0 : Fin 4) ∧ ∀ j : Fin 4, j < 0 → e q ∉ affineOpen j) ↔ e q ∈ affineOpen (0 : Fin 4)
    simp only [hv, false_implies, implies_true, and_true]
  rw [h]
  exact (isOpen_affineOpen _).preimage (e).continuous

private theorem unstable_top_open : IsOpen ((Φ).unstableSet p₃) := by
  have h : (Φ).unstableSet p₃ = (e) ⁻¹' affineOpen (3 : Fin 4) := by
    ext q
    rw [trineAdaptive_same_unstable, trine_unstable_iff, rp3SymmetricField_mem_unstableSet_iff]
    have hv : ∀ j : Fin 4, ¬ (3 : Fin 4) < j := by decide
    simp only [hv, false_implies, implies_true, and_true, mem_preimage]
  rw [h]
  exact (isOpen_affineOpen _).preimage (e).continuous

private theorem minimum_stable : p₀ ∈ (Φ).stableSet p₀ := by
  apply Flow.mem_stableSet.2
  exact tendsto_const_nhds.congr (fun t ↦
    (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t).symm)

private theorem sharedBinaryRoot_continuous : Continuous sharedBinaryRoot := by
  let f (a : ℝ) : ℝ × TrineLevel := (a, p₃)
  have hf : Continuous f := continuous_id.prodMk continuous_const
  change Continuous ((fun v : ℝ × TrineLevel ↦ sharedBinaryMove v.1 v.2) ∘ f)
  exact sharedBinaryMove_smooth.continuous.comp hf

/-- Uniform existence of both actual extreme exterior ray incidences for
every diagonal disc near the two-mark collision and every bounded shear.
For the minimum the physical input is the second, output-first mark.
For the top the input mark is normalized first. -/
theorem sharedUnaryExterior_collar (i : Fin 3) :
    ∃ U : Set Circle, IsOpen U ∧ (1 : Circle) ∈ U ∧
      ∀ (a : ℝ) (w : Circle), a ∈ Icc (-1 : ℝ) 1 → w ∈ U →
        (sharedBinaryMove a).symm (basedBoundary i p₀ w) ∈ (Φ).stableSet p₀ ∧
          basedBoundary i (sharedBinaryRoot a) w ∈ (Φ).unstableSet p₃ := by
  let f (v : ℝ × Circle) : ℝ × TrineLevel := (v.1, basedBoundary i p₀ v.2)
  let g (v : ℝ × Circle) : TrineLevel × Circle := (sharedBinaryRoot v.1, v.2)
  have hA : Continuous (Prod.fst : ℝ × Circle → ℝ) := continuous_fst
  have hW : Continuous (Prod.snd : ℝ × Circle → Circle) := continuous_snd
  have hg : Continuous g :=
    (sharedBinaryRoot_continuous.comp hA).prodMk hW
  have hf : Continuous f := hA.prodMk ((AdaptiveUnary.continuous_basedBoundary i p₀).comp hW)
  let P : Set (ℝ × TrineLevel) :=
    (fun v : ℝ × TrineLevel ↦ (sharedBinaryMove v.1).symm v.2) ⁻¹' (Φ).stableSet p₀
  let Q : Set (TrineLevel × Circle) :=
    (fun v : TrineLevel × Circle ↦ basedBoundary i v.1 v.2) ⁻¹' (Φ).unstableSet p₃
  have hP : IsOpen P := stable_minimum_open.preimage sharedBinaryMove_inverse_smooth.continuous
  have hQ : IsOpen Q := unstable_top_open.preimage (basedBoundary_joint_continuous i)
  let X := (f ⁻¹' P ∩ g ⁻¹' Q)ᶜ
  have hX : IsClosed X := ((hP.preimage hf).inter (hQ.preimage hg)).isClosed_compl
  have hOne (a : ℝ) (_ : a ∈ Icc (-1 : ℝ) 1) : (a, (1 : Circle)) ∉ X := by
    change ¬ ¬ ((sharedBinaryMove a).symm (basedBoundary i p₀ 1) ∈ (Φ).stableSet p₀ ∧
      basedBoundary i (sharedBinaryRoot a) 1 ∈ (Φ).unstableSet p₃)
    rw [basedBoundary_one, basedBoundary_one, sharedBinaryMove_inverse, sharedBinaryMove_minimum]
    exact not_not.mpr ⟨minimum_stable, sharedBinaryRoot_top_unstable a⟩
  obtain ⟨U, hU, hMem, hRest⟩ := compact_open_exclusion (Icc (-1 : ℝ) 1) isCompact_Icc X hX 1 hOne
  exact ⟨U, hU, hMem, fun a w ha hw ↦ not_not.mp (hRest a ha w hw)⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
