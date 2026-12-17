module

public import JainFirst.Native.NativeKleinCayleyFields
public import JainFirst.Native.NativeCompatibleCayleyFamily

/-!
# Compatibility of native four-companion directions

Symplectic symmetries and antisymplectic reversals act in the same way on
Cayley coefficients: by differential conjugation. The signs in the form and
the reference complex structure cancel. Thus their four-companion sum is an
allowed compatible direction, including for nontrivial tangent bundles.
-/

@[expose] public noncomputable section

open Bundle Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Native.Slice.Block.F3

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

local notation "End" => E →L[ℝ] E
local notation "Time" => ℝ × M
local notation "EndAt" x:max => TangentSpace I x →L[ℝ] TangentSpace I x

/-- A smooth involution with the same nonzero sign on the symplectic form
and on the reference complex structure. The two cases used below have signs
`1` and `-1`. -/
structure NativeCompatibleInvolution (σ : SmoothTwoForm I M)
    (J : SmoothAlmostComplexStructure I M) where
  map : M ≃ₘ⟮I, I⟯ M
  involutive : Function.Involutive map
  sign : ℝ
  sign_ne_zero : sign ≠ 0
  form : ∀ (x : M) (v w : TangentSpace I x),
    (σ.eval₂ (map x) (mfderiv I I map x v) (mfderiv I I map x w) : ℝ) =
      sign * σ.eval₂ x v w
  complex : ∀ (x : M) (v : TangentSpace I x),
    J.toEndomorphism (map x) (mfderiv I I map x v) =
      sign • mfderiv I I map x (J.toEndomorphism x v)

variable {σ : SmoothTwoForm I M} {J : SmoothAlmostComplexStructure I M}
  (hσ : σ.IsNondegenerate)

/-- Pullback under either kind of actual symmetry preserves the compatible
Cayley tangent space. -/
theorem nativeEndPullback_mem_compatible (g : NativeCompatibleInvolution σ J)
    (C : ∀ q : Time, EndAt q.2)
    (hC : ∀ q, (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2))
    (q : Time) :
    (nativeEndPullback g.map C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2) := by
  obtain ⟨hAnti, hSkew⟩ := SymplecticForm.mem_compatibleTangentSpace.1 (hC (q.1, g.map q.2))
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply] at hAnti hSkew
  apply SymplecticForm.mem_compatibleTangentSpace.2
  simp only [SmoothAlmostComplexStructure.almostComplexStructureAt_toLinearMap,
    ContinuousLinearMap.coe_coe, SmoothTwoForm.IsNondegenerate.symplecticFormAt_apply]
  constructor
  · intro v
    apply (g.map.isInvertible_mfderiv (x := q.2) (by simp)).injective
    apply smul_right_injective E g.sign_ne_zero
    calc
      g.sign • mfderiv I I g.map q.2
          (nativeEndPullback g.map C q (J.toEndomorphism q.2 v)) =
          C (q.1, g.map q.2) (g.sign • mfderiv I I g.map q.2 (J.toEndomorphism q.2 v)) := by
            erw [mfderiv_nativeEndPullback, map_smul]
      _ = C (q.1, g.map q.2) (J.toEndomorphism (g.map q.2) (mfderiv I I g.map q.2 v)) :=
        congrArg (C (q.1, g.map q.2)) (g.complex q.2 v).symm
      _ = -J.toEndomorphism (g.map q.2) (C (q.1, g.map q.2) (mfderiv I I g.map q.2 v)) :=
        hAnti _
      _ = g.sign • mfderiv I I g.map q.2
          (-J.toEndomorphism q.2 (nativeEndPullback g.map C q v)) := by
        erw [← mfderiv_nativeEndPullback, g.complex, map_neg, smul_neg]
  · intro v w
    change σ.eval₂ q.2 (nativeEndPullback g.map C q v) w +
      σ.eval₂ q.2 v (nativeEndPullback g.map C q w) = 0
    apply (mul_left_cancel₀ g.sign_ne_zero)
    rw [mul_zero, mul_add, ← g.form, ← g.form]
    erw [mfderiv_nativeEndPullback, mfderiv_nativeEndPullback]
    exact hSkew _ _

/-- The four-term sum is a genuine compatible tangent field. -/
theorem nativeKleinSum_mem_compatible
    (g h : NativeCompatibleInvolution σ J)
    (C : ∀ q : Time, EndAt q.2)
    (hC : ∀ q, (C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2))
    (q : Time) :
    (nativeKleinSum g.map h.map C q).toLinearMap ∈
      (hσ.symplecticFormAt q.2).compatibleTangentSpace (J.almostComplexStructureAt q.2) := by
  exact Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ (hC q) (nativeEndPullback_mem_compatible hσ g C hC q))
      (nativeEndPullback_mem_compatible hσ h C hC q))
    (nativeEndPullback_mem_compatible hσ g (nativeEndPullback h.map C)
      (nativeEndPullback_mem_compatible hσ h C hC) q)

omit [IsManifold I ∞ M] in
/-- A four-companion direction vanishes on an invariant frozen region if
the original direction does. The region may depend on strip time. -/
theorem nativeKleinSum_zero_on_invariant
    (g h : M ≃ₘ⟮I, I⟯ M) (K : Set Time)
    (hg : ∀ q ∈ K, (q.1, g q.2) ∈ K)
    (hh : ∀ q ∈ K, (q.1, h q.2) ∈ K)
    (C : ∀ q : Time, EndAt q.2) (hC : ∀ q ∈ K, C q = 0)
    (q : Time) (hq : q ∈ K) : nativeKleinSum g h C q = 0 := by
  rw [nativeKleinSum_eq_of_companion_zero g h C q
    (hC _ (hg q hq)) (hC _ (hh q hq)) (hC _ (hh _ (hg q hq)))]
  exact hC q hq

end JainFirst.Native.Slice.Block.F3
