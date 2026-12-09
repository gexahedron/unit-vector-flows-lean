module

public import JainFirst.Pairwise.NativeCylindricalTraceAtlas
public import JainFirst.Pairwise.NativeCylindricalTraceHomology
public import JainFirst.Pairwise.PlaneHandleCompletedHomology

/-!
# Equality of the two native polar completions

The completion described by the central height band and quarter-height
polar caps is the same ambient subset as the cylindrical trace described
by the full nonpolar lift and half-height caps. Changing these overlap
thresholds changes neither the trace nor its literal incoming torus.
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace TauCeti
open scoped ContinuousMap ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

open SphereCylinder EdgeCircleLift

set_option backward.isDefEq.respectTransparency false

local notation "M" => (ℂ × (UnitSphere × UnitSphere))

theorem traceNativeNonpolarMap_eq_cylindrical {R : ℝ} (hR : 0 < R) :
    (traceNativeNonpolarMap hR : planeHandle hR × Circle → M) =
      nonpolarCylindricalTraceMap hR := rfl

/-- The two overlap choices give exactly the same completed ambient subset. -/
theorem traceNativeCompletion_eq_cylindricalTrace {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) : traceNativeCompletion hR hsmall = cylindricalTrace hR := by
  rw [traceNativeCompletion_eq_nonpolar_union_poles hR hsmall,
    traceNativeNonpolarMap_eq_cylindrical]
  ext p
  constructor
  · rintro (hp | ⟨q, b, hb, rfl⟩)
    · exact Or.inl hp
    · exact Or.inr ⟨mem_range_self (q, b), by
        change 1 / 2 < |(b : Vec3) 2|
        rw [hb]
        norm_num⟩
  · rintro (hp | ⟨⟨⟨q, b⟩, rfl⟩, hb⟩)
    · exact Or.inl hp
    · by_cases hh : |(b : Vec3) 2| < 1
      · exact Or.inl (polarArc_mem_nonpolarCylindricalTrace hR (by linarith)
          q b hh (by change 1 / 2 < |(b : Vec3) 2| at hb; linarith))
      · refine Or.inr ⟨q, b, ?_, rfl⟩
        have hn := horizontal_norm_sq b
        nlinarith [sq_nonneg ‖horizontal b‖, sq_abs ((b : Vec3) 2),
          abs_nonneg ((b : Vec3) 2), le_of_not_gt hh]

/-- The comparison is the identity on actual ambient points. -/
def traceNativeCompletionHomeomorph {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) :
    traceNativeCompletion hR hsmall ≃ₜ cylindricalTrace hR :=
  Homeomorph.setCongr (traceNativeCompletion_eq_cylindricalTrace hR hsmall)

/-- Both homology constructions use the same incoming torus inclusion. -/
theorem traceIncomingCompletedTorusMap_eq_cylindrical {R q : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) (hq : 5 * R < q) :
    (traceNativeCompletionHomeomorph hR hsmall).toHomotopyEquiv.toFun.comp
        (traceIncomingCompletedTorusMap hR hsmall hq) =
      traceIncomingCylindricalTorusMap hR hsmall hq := by
  apply ContinuousMap.ext
  intro p
  apply Subtype.ext
  change (traceIncomingCompletedTorusMap hR hsmall hq p).val =
    (traceIncomingCylindricalTorusMap hR hsmall hq p).val
  rw [traceIncomingCompletedTorusMap_apply, traceIncomingCylindricalTorusMap_val]

/-- The already constructed smooth proper Lagrangian atlas applies to
the literal height-band completion as well. -/
theorem traceNativeCompletion_isProperLagrangian {R : ℝ} (hR : 0 < R)
    (hsmall : R < 1 / 8) :
    ∃ c : ChartedSpace ((ℝ × ℝ) × ℝ) (traceNativeCompletion hR hsmall),
      letI := c
      IsManifold 𝓘(ℝ, (ℝ × ℝ) × ℝ) ∞ (traceNativeCompletion hR hsmall) ∧
        nativeLiftedCollarNondegenerate.IsLagrangianEmbedding 𝓘(ℝ, (ℝ × ℝ) × ℝ)
          (Subtype.val : traceNativeCompletion hR hsmall → M) ∧
        IsProperMap (Subtype.val : traceNativeCompletion hR hsmall → M) := by
  rw [traceNativeCompletion_eq_cylindricalTrace hR hsmall]
  exact cylindricalTrace_isProperLagrangian hR (by linarith)

end JainFirst.Pairwise.GraphTrace
