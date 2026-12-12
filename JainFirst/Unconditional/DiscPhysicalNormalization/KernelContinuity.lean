module

public import JainFirst.GluingNativeSlices
public import JainFirst.Floer.V5.Native.Gluing2Parameters
import all JainFirst.GluingNativeSlices
import all JainFirst.Floer.V5.Native.Gluing2Parameters

/-!
# Continuous projections onto the actual physical normalization kernels

After the physical rows have been transported by the retained source frames,
one reference right inverse gives a continuous local family by the existing
Neumann formula. The associated projections have exactly the physical kernels
as their ranges and fix every vector of those kernels.

The reference right inverse is an explicit hypothesis here. The geometric
application must establish it for the original position and scale tests.
-/

@[expose] public noncomputable section

open Function Set
open scoped Topology

namespace JainFirst.Unconditional.DiscPhysicalNormalization

open JainFirst.StripGluing

set_option autoImplicit false

variable {X Y α : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The retained kernel is the exact range of the usual bounded projection. -/
theorem kernelProjection_range (Λ : X →L[ℝ] Y) (R : Y →L[ℝ] X)
    (hRight : Λ.comp R = ContinuousLinearMap.id ℝ Y) :
    (sliceKernelProjection Λ R).range = Λ.ker := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact sliceKernelProjection_mem_ker Λ R hRight y
  · intro hx
    exact ⟨x, sliceKernelProjection_eq_self Λ R hx⟩

/-- Operator-norm continuity of the rows and right inverses gives
operator-norm continuity of the actual kernel projections. -/
theorem continuous_kernelProjection [TopologicalSpace α]
    {Λ : α → X →L[ℝ] Y} {R : α → Y →L[ℝ] X}
    (hΛ : Continuous Λ) (hR : Continuous R) :
    Continuous (fun a ↦ sliceKernelProjection (Λ a) (R a)) := by
  simp only [sliceKernelProjection]
  exact continuous_const.sub (hR.clm_comp hΛ)

/-- One genuine right inverse at the reference parameter produces a
continuous local choice, retaining that same reference inverse. Its exact
kernel projections vary in operator norm, have the actual kernels as their
ranges, are idempotent and fix every vector of those kernels. -/
theorem exists_local_kernelProjection [TopologicalSpace α] [CompleteSpace Y]
    (Λ : α → X →L[ℝ] Y) (hΛ : Continuous Λ) (a₀ : α)
    (R₀ : Y →L[ℝ] X)
    (hR₀ : (Λ a₀).comp R₀ = ContinuousLinearMap.id ℝ Y) :
    ∃ (U : Set α) (_hU : IsOpen U) (ha : a₀ ∈ U)
      (R : U → Y →L[ℝ] X) (P : U → X →L[ℝ] X),
      R ⟨a₀, ha⟩ = R₀ ∧ Continuous R ∧ Continuous P ∧
      ∀ a : U,
        (Λ a.val).comp (R a) = ContinuousLinearMap.id ℝ Y ∧
        ‖R a‖ ≤ 2 * ‖R₀‖ ∧
        P a = sliceKernelProjection (Λ a.val) (R a) ∧
        (P a).range = (Λ a.val).ker ∧
        (P a).comp (P a) = P a ∧
        ∀ x ∈ (Λ a.val).ker, P a x = x := by
  let U : Set α := {a | ‖(Λ a).comp R₀ - ContinuousLinearMap.id ℝ Y‖ < 1 / 2}
  have hU : IsOpen U :=
    isOpen_lt ((hΛ.clm_comp continuous_const).sub continuous_const).norm continuous_const
  have ha : a₀ ∈ U := by
    change ‖(Λ a₀).comp R₀ - ContinuousLinearMap.id ℝ Y‖ < 1 / 2
    rw [hR₀, sub_self, norm_zero]
    norm_num
  let R : U → Y →L[ℝ] X := fun a ↦
    Floer.V5.NativeGluing.neumannRightInverse (Λ a.val) R₀
  have hR : Continuous R := by
    apply continuous_iff_continuousAt.2
    intro a
    exact Floer.V5.NativeGluing.continuousAt_neumannRightInverse
      (hΛ.comp continuous_subtype_val).continuousAt continuousAt_const
      (a.property.trans (by norm_num : (1 / 2 : ℝ) < 1))
  have hRight (a : U) : (Λ a.val).comp (R a) = ContinuousLinearMap.id ℝ Y :=
    (Floer.V5.NativeGluing.neumannRightInverse_spec (Λ a.val) R₀
      (a.property.trans (by norm_num : (1 / 2 : ℝ) < 1))).1
  let P : U → X →L[ℝ] X := fun a ↦ sliceKernelProjection (Λ a.val) (R a)
  have hP : Continuous P :=
    continuous_kernelProjection (hΛ.comp continuous_subtype_val) hR
  refine ⟨U, hU, ha, R, P, ?_, hR, hP, ?_⟩
  · dsimp only [R, Floer.V5.NativeGluing.neumannRightInverse]
    rw [hR₀,
      show ContinuousLinearMap.id ℝ Y = (1 : Y →L[ℝ] Y) from rfl,
      Ring.inverse_one, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  · intro a
    refine ⟨hRight a,
      Floer.V5.NativeGluing.neumannRightInverse_norm_le (Λ a.val) R₀ a.property.le,
      rfl, kernelProjection_range (Λ a.val) (R a) (hRight a),
      sliceKernelProjection_idempotent (Λ a.val) (R a) (hRight a), ?_⟩
    intro x hx
    exact sliceKernelProjection_eq_self (Λ a.val) (R a) hx

end JainFirst.Unconditional.DiscPhysicalNormalization
