module

public import JainFirst.NativeInterface.V2.Data
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Geometry.Manifold.Immersion
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-! A finite nodal lift in the exact native reference fibre. The node
is the original marked disc value, not its physical Cayley image at -1.
Only the reference tangent range is identified; no global trace
trivialization or change of completed operator is used. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

open NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

section IntrinsicEndpoint

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {hform : form.IsNondegenerate}
  (B : BraneData I M) (y : B.carrier) (x : M)
  (F : TangentSpace I x ≃L[ℝ] E)

/-- Encode the very same intrinsic nodal evaluation value in the chosen
native reference frame. The chord endpoint is shared by both pieces. -/
def markedNativeNodeReadout : B.modelSpace →L[ℝ] E :=
  F.toContinuousLinearMap.comp
    ((tangentSpaceCast I (B.embedding y) x).toContinuousLinearMap.comp
      (mfderiv B.model I B.embedding y))

/-- Exact physical range and injectivity of the common nodal readout.
For a selected W row, use its realised zero frame on the actual
exterior attaching edge; do not use the blow-up centre. -/
theorem markedNativeNodeReadout_range
    (hV : B.Valid hform) (hy : B.embedding y = x) (Λ : Submodule ℝ E)
    (hTrace : ∀ v : TangentSpace I x, F v ∈ Λ ↔ B.TangentAt x v) :
    (markedNativeNodeReadout B y x F).range = Λ ∧
      Injective (markedNativeNodeReadout B y x F) := by
  constructor
  · ext w
    constructor
    · rintro ⟨u,rfl⟩
      apply (hTrace _).2
      exact ⟨y, hy, Submodule.mem_map.mpr
        ⟨_, LinearMap.mem_range_self (mfderiv B.model I B.embedding y).toLinearMap u, rfl⟩⟩
    · intro hw
      let v := F.symm w
      have hL : F v ∈ Λ := by simpa only [v, F.apply_symm_apply] using hw
      obtain ⟨y', hy', hmem⟩ := (hTrace v).1 hL
      have hEq : y' = y := hV.2.1.isEmbedding.injective (hy'.trans hy.symm)
      subst y'
      obtain ⟨t, ⟨u, hu⟩, ht⟩ := Submodule.mem_map.mp hmem
      change (mfderiv B.model I B.embedding y) u = t at hu
      change tangentSpaceCast I (B.embedding y) x t = v at ht
      refine ⟨u, ?_⟩
      change F (tangentSpaceCast I (B.embedding y) x (mfderiv B.model I B.embedding y u)) = w
      rw [hu, ht]
      exact F.apply_symm_apply w
  · exact F.injective.comp ((tangentSpaceCast I (B.embedding y) x).injective.comp
      (hV.2.1.isImmersion.mfderiv_injective (by simp) y))

end IntrinsicEndpoint

section CutLift

variable {V E L Z : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  (J : V →L[ℝ] E) (B₀ : L →L[ℝ] E) (B : Z → L →L[ℝ] E)

/-- Lift the original intrinsic value through one fixed finite axis
selection. No conditions on the operator outside the local physical
trace window, and no section-valued inverse, are needed. -/
theorem exists_markedNativeNodalAxisLift (hR : J.range = B₀.range) :
    ∃ R : V →L[ℝ] L,
      B₀.comp R = J ∧
      (∀ z v, B z (R v) ∈ (B z).range) ∧
      ∀ z, ‖(B z).comp R - J‖ ≤ ‖B z - B₀‖ * ‖R‖ := by
  let D := B₀.codRestrict B₀.range (fun v ↦ LinearMap.mem_range_self B₀.toLinearMap v)
  have hD : Surjective D := by
    intro y
    obtain ⟨v,hv⟩ := y.property
    exact ⟨v, Subtype.ext hv⟩
  obtain ⟨K,hK⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hD)
  let j := J.codRestrict B₀.range
    (fun v ↦ by rw [← hR]; exact LinearMap.mem_range_self J.toLinearMap v)
  let R : V →L[ℝ] L := K.comp j
  have hRJ : B₀.comp R = J := by
    ext v
    exact congrArg Subtype.val (DFunLike.congr_fun hK (j v))
  refine ⟨R,hRJ,fun z v ↦ LinearMap.mem_range_self (B z).toLinearMap _,?_⟩
  intro z
  rw [← hRJ, ← ContinuousLinearMap.sub_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

end CutLift

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNativeNodeReadout_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.markedNativeNodeReadout_range

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_markedNativeNodalAxisLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.exists_markedNativeNodalAxisLift
