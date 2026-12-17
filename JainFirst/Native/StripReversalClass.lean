module

public import JainFirst.Native.StripReversalIsolated
public import JainFirst.Floer.SignedSquareReflection
public import JainFirst.Floer.StripQuotientClass
import all JainFirst.Floer.StripClassCore

/-!
# Integral labelled classes under the literal strip symmetries

The actual antipodal reversal negates the labelled pushforward class. The
comparison is made on the full compactified square, and consequently descends
to the native translation quotient and its entire isolated carrier. Two
reversals cancel the sign, as well as the longitudinal reflections.
-/

@[expose] public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.StripAntiSymmetry

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  (A B : StripAntiSymmetry D L₀ L₁)
  {input output : HamiltonianChord D L₀ L₁}

/-- Pushforward by the target involution, retaining the two boundary labels. -/
def labelledClassMap :
    PolygonClass (TopCat.of M) (stripLabels L₀ L₁) ⟶
      PolygonClass (TopCat.of M) (stripLabels L₀ L₁) :=
  PolygonClass.map (X := TopCat.of M) (Y := TopCat.of M)
    (stripLabels L₀ L₁) (stripLabels L₀ L₁)
    (TopCat.ofHom (⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M)))
    (id : Bool → Bool) (by
      intro b
      cases b
      · exact A.lower
      · exact A.upper)

/-- Longitudinal reversal contributes exactly one minus sign to the actual
integral labelled class. -/
theorem strip_polygonClass (u : Strip D input output) :
    (A.strip u).polygonClass = -A.labelledClassMap u.polygonClass := by
  rw [(A.strip u).polygonClass_eq_signedSquareClass, u.polygonClass_eq_signedSquareClass]
  unfold labelledClassMap
  rw [signedSquareClass_map]
  exact signedSquareClass_length_reverse (stripLabels L₀ L₁) false true
    ((⟨A.map, A.map.contMDiff.continuous⟩ : C(M, M)).comp u.map)
    (fun s ↦ A.lower (u.atLower s)) (fun s ↦ A.upper (u.atUpper s))
    ⟨reflectStripLength, continuous_reflectStripLength⟩
    reflectStripLength_start reflectStripLength_finish

/-- The same sign formula holds on the unchanged native translation quotient. -/
theorem stripModuliHomeomorph_polygonClass (q : StripModuli input output) :
    (A.stripModuliHomeomorph q).polygonClass = -A.labelledClassMap q.polygonClass := by
  induction q using Quotient.inductionOn with
  | h u =>
    rw [A.stripModuliHomeomorph_mk, StripModuli.polygonClass_mk,
      StripModuli.polygonClass_mk]
    exact A.strip_polygonClass u.val

/-- In particular, the full isolated carrier has the actual signed class action. -/
theorem isolatedStripHomeomorph_polygonClass (q : SplitProduct.IsolatedStrip input output) :
    (A.isolatedStripHomeomorph q).val.polygonClass = -A.labelledClassMap q.val.polygonClass :=
  A.stripModuliHomeomorph_polygonClass q.val

/-- The ordinary target composition obtained from two reversals has no sign. -/
theorem doubleReversalStripHomeomorph_polygonClass (u : Strip D input output) :
    (A.doubleReversalStripHomeomorph B u).polygonClass =
      B.labelledClassMap (A.labelledClassMap u.polygonClass) := by
  change (B.strip (A.strip u)).polygonClass = _
  rw [B.strip_polygonClass, A.strip_polygonClass, map_neg, neg_neg]

/-- The ordinary class action also holds on every isolated native orbit. -/
theorem doubleReversalIsolatedHomeomorph_polygonClass
    (q : SplitProduct.IsolatedStrip input output) :
    (A.doubleReversalIsolatedHomeomorph B q).val.polygonClass =
      B.labelledClassMap (A.labelledClassMap q.val.polygonClass) := by
  change (B.isolatedStripHomeomorph (A.isolatedStripHomeomorph q)).val.polygonClass = _
  rw [B.isolatedStripHomeomorph_polygonClass, A.isolatedStripHomeomorph_polygonClass,
    map_neg, neg_neg]

end JainFirst.Floer.StripAntiSymmetry
