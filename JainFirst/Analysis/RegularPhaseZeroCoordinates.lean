module

public import JainFirst.Analysis.RegularZeroCoordinates
public import JainFirst.Native.StripAnalysis.SliceIndex
import all TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-! Local smooth coordinates for the exact phase-zero level of a regular
Fredholm equation, not just for the unsliced solution set. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff

namespace JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Restrict the original equation to the exact linear phase slice. Its
regular zero coordinates have the actual sliced kernel, of dimension one
less than the original Fredholm index. -/
theorem exists_regularPhaseZeroCoordinates
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X}
    (phase : X →L[ℝ] ℝ) (orbit : X)
    (hU : IsOpen U) (hU₀ : (0 : X) ∈ U) (hCont : ContDiffOn ℝ ∞ f U)
    (hf : HasFDerivAt f D 0) (hFred : D.IsFredholm)
    (hOn : Surjective D) (hzero : f 0 = 0)
    (hNorm : phase orbit = 1) (hKernel : D orbit = 0) :
    let A := D.comp phase.ker.subtypeL
    FiniteDimensional ℝ A.ker ∧
      (Module.finrank ℝ A.ker : ℤ) = D.index - 1 ∧
      Nonempty (RegularZeroCoordinates
        (fun x : phase.ker ↦ f x.val) A (Subtype.val ⁻¹' U) hzero) := by
  let : CompleteSpace phase.ker := phase.isClosed_ker.completeSpace_coe
  let A := D.comp phase.ker.subtypeL
  obtain ⟨hIdx, hSurj⟩ :=
    JainFirst.Native.StripAnalysis.stripIndexRealization_of_normalized_kernel
      D phase orbit hNorm hKernel hFred
  obtain ⟨_, _, _, _, hA, hAi, _⟩ := hIdx
  have hTop : A.range = ⊤ := LinearMap.range_eq_top.mpr (hSurj hOn)
  have hDim : (Module.finrank ℝ A.ker : ℤ) = A.index := by
    rw [ContinuousLinearMap.index_eq_finrank_sub]
    change (Module.finrank ℝ A.ker : ℤ) = (Module.finrank ℝ A.ker : ℤ) -
      Module.finrank ℝ (Y ⧸ A.range)
    rw [hTop]
    simp [Module.finrank_zero_of_subsingleton]
  have hDiff : HasStrictFDerivAt f D 0 :=
    (hCont.contDiffAt (hU.mem_nhds hU₀)).hasStrictFDerivAt hf (by simp)
  have hStrict : HasStrictFDerivAt (fun x : phase.ker ↦ f x.val) A 0 :=
    hDiff.comp 0 phase.ker.subtypeL.hasStrictFDerivAt
  have hSmooth : ContDiffOn ℝ ∞ (fun x : phase.ker ↦ f x.val) (Subtype.val ⁻¹' U) :=
    hCont.comp phase.ker.subtypeL.contDiff.contDiffOn (fun _ hx ↦ hx)
  exact ⟨hA.finite_ker, hDim.trans hAi,
    exists_regularZeroCoordinates (f := fun x : phase.ker ↦ f x.val) (D := A)
      (hU.preimage continuous_subtype_val) (show (0 : phase.ker) ∈ Subtype.val ⁻¹' U from hU₀) hSmooth hStrict
      hTop hA.closedComplemented_ker hzero⟩

/-- On an open region of recovered zeros, retaining only actual maps in
an open native neighbourhood cuts out an open subset. The embedding is
the native map readout, not a change to the completed-section topology. -/
theorem isOpen_representedZeroRegion
    {Z N M : Type*} [TopologicalSpace Z] [TopologicalSpace N] [TopologicalSpace M]
    {U : Set Z} {V : Set N} {physical : Z → M} {read : N → M}
    (hU : IsOpen U) (hV : IsOpen V) (hread : Topology.IsEmbedding read)
    (hphysical : ContinuousOn physical U)
    (hactual : ∀ z ∈ U, ∃ n, physical z = read n) :
    IsOpen {z | z ∈ U ∧ ∃ n ∈ V, physical z = read n} := by
  obtain ⟨O, hO, hVO⟩ := hread.isInducing.isOpen_iff.mp hV
  have he : {z | z ∈ U ∧ ∃ n ∈ V, physical z = read n} = U ∩ physical ⁻¹' O := by
    ext z
    constructor
    · rintro ⟨hz, n, hn, he⟩
      refine ⟨hz, ?_⟩
      change physical z ∈ O
      rw [he]
      change n ∈ read ⁻¹' O
      rw [hVO]
      exact hn
    · rintro ⟨hz, ho⟩
      obtain ⟨n, hn⟩ := hactual z hz
      exact ⟨hz, n, hVO.symm ▸ (show read n ∈ O from hn ▸ ho), hn⟩
  rw [he]
  exact hphysical.isOpen_inter_preimage hU hO

end JainFirst.Analysis

/-- info: 'JainFirst.Analysis.exists_regularPhaseZeroCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_regularPhaseZeroCoordinates

/-- info: 'JainFirst.Analysis.isOpen_representedZeroRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.isOpen_representedZeroRegion
