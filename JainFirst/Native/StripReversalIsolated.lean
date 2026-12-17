module

public import JainFirst.Native.StripReversalTopology
public import JainFirst.Floer.IsolatedStripCore
import all JainFirst.Native.StripReversalTopology

/-!
# Reversal on the full isolated native strip carrier

The existing literal reversal is a homeomorphism of the native translation
quotients. Restricting that homeomorphism gives the complete isolated carrier,
without an index-preservation premise. Composing two such reversals cancels the
longitudinal reflections and gives the ordinary composition of their target maps.
No regularity, finite presentation, or Sobolev transport is used here.
-/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Floer.StripAntiSymmetry

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : StripData form} {L₀ L₁ : Set M}
  (A B : StripAntiSymmetry D L₀ L₁)
  {input output : HamiltonianChord D L₀ L₁}

/-- Isolation is preserved and reflected in the unchanged native topology. -/
theorem isolated_iff (q : StripModuli input output) :
    IsOpen ({A.stripModuliHomeomorph q} : Set (StripModuli (A.chord output) (A.chord input))) ↔
      IsOpen ({q} : Set (StripModuli input output)) := by
  simpa only [Set.image_singleton] using
    (A.stripModuliHomeomorph.isOpen_image (s := {q}))

/-- The literal reversal acts on every isolated native orbit. -/
def isolatedStripHomeomorph : SplitProduct.IsolatedStrip input output ≃ₜ
    SplitProduct.IsolatedStrip (A.chord output) (A.chord input) :=
  A.stripModuliHomeomorph.subtype (fun q ↦ (A.isolated_iff q).symm)

@[simp] theorem isolatedStripHomeomorph_val (q : SplitProduct.IsolatedStrip input output) :
    (A.isolatedStripHomeomorph q).val = A.stripModuliHomeomorph q.val := rfl

/-- Finiteness transfers for the full isolated carrier, without an index filter. -/
theorem finite_isolated_iff :
    Finite (SplitProduct.IsolatedStrip input output) ↔
      Finite (SplitProduct.IsolatedStrip (A.chord output) (A.chord input)) :=
  A.isolatedStripHomeomorph.toEquiv.finite_iff

/-- Two reversals compose to an ordinary target transformation of actual strips. -/
def doubleReversalStripHomeomorph : Strip D input output ≃ₜ
    Strip D (B.chord (A.chord input)) (B.chord (A.chord output)) :=
  A.stripHomeomorph.trans B.stripHomeomorph

/-- The longitudinal reflections cancel on the entire compactified square. -/
@[simp] theorem doubleReversalStripHomeomorph_map
    (u : Strip D input output) (z : ChordInterval × ChordInterval) :
    (A.doubleReversalStripHomeomorph B u).map z = B.map (A.map (u.map z)) := by
  change B.compactMap (A.compactMap u.map) z = _
  simp only [compactMap_apply, reflectStripLength_involutive]

/-- The ordinary target composition acts by a homeomorphism of native quotients. -/
def doubleReversalModuliHomeomorph : StripModuli input output ≃ₜ
    StripModuli (B.chord (A.chord input)) (B.chord (A.chord output)) :=
  A.stripModuliHomeomorph.trans B.stripModuliHomeomorph

/-- Its native representative is the actual twice-reversed strip. -/
@[simp] theorem doubleReversalModuliHomeomorph_mk
    (u : {u : Strip D input output // u.Nonstationary}) :
    A.doubleReversalModuliHomeomorph B (Quotient.mk (stripTranslation input output) u) =
      Quotient.mk (stripTranslation (B.chord (A.chord input)) (B.chord (A.chord output)))
        (B.nonstationaryStripHomeomorph (A.nonstationaryStripHomeomorph u)) := by
  change B.stripModuliHomeomorph
    (A.stripModuliHomeomorph (Quotient.mk (stripTranslation input output) u)) = _
  rw [A.stripModuliHomeomorph_mk, B.stripModuliHomeomorph_mk]

/-- The ordinary target composition restricts to all isolated native orbits. -/
def doubleReversalIsolatedHomeomorph : SplitProduct.IsolatedStrip input output ≃ₜ
    SplitProduct.IsolatedStrip (B.chord (A.chord input)) (B.chord (A.chord output)) :=
  A.isolatedStripHomeomorph.trans B.isolatedStripHomeomorph

@[simp] theorem doubleReversalIsolatedHomeomorph_val
    (q : SplitProduct.IsolatedStrip input output) :
    (A.doubleReversalIsolatedHomeomorph B q).val = A.doubleReversalModuliHomeomorph B q.val := rfl

end JainFirst.Floer.StripAntiSymmetry
