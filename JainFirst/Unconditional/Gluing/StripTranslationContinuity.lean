module

public import JainFirst.Native.StripAnalysis.StripSourceTranslation
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import all JainFirst.Native.StripAnalysis.StripSourceTranslation

/-!
# Gate 4, package G4-N (strips): strong continuity of the longitudinal translations

The splice right inverses of the actual strip gluing move fixed local inverses by longitudinal
translations `nativeStripTranslateLp p a` (`StripSourceTranslation.lean`), by `±R` for the two
pieces. These translations are isometries; raw translations are not continuous in operator norm,
but they are strongly continuous for finite `p`, which is all `exists_continuous_sliceZero_of_splice`
requires. This file proves (weight `0` sources; the weighted nonlinear problem needs a fixed
compatible Sobolev source, e.g. the unrestricted-trace `StripW1p`, see gate4 STATE):

* `tendsto_nativeStripTranslateLp`, `continuous_nativeStripTranslateLp_prod`,
  `continuous_nativeStripTranslateLp`: joint continuity in the shift and the vector;
* `continuous_val_translateStripSource`: the translated native source `translateStripSource P a p`
  (whose planes `shiftedStripPlanes P a` move with `a`) is continuous in `a` in the ambient jet
  space `Lp (E × E × E) p`;
* `continuous_conjugate_translate_apply`: for a fixed operator `Q`, the conjugates
  `a ↦ τ_a ∘ Q ∘ τ_{-a}` are strongly continuous, with `‖τ_a Q τ_{-a}‖ ≤ ‖Q‖`.

These are the strong-continuity inputs of `exists_continuous_sliceZero_of_splice`
(`StrongParametricNewton.lean`) for the translated pieces of an actual splice.
-/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal Topology

namespace JainFirst.Unconditional.Gluing

open JainFirst.NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The continuous longitudinal shift `z ↦ z + (a, 0)`. -/
def stripShiftMap (a : ℝ) : C(Point, Point) := ⟨fun z ↦ z + (a, 0), by fun_prop⟩

theorem continuous_stripShiftMap : Continuous stripShiftMap :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous fun q : ℝ × Point ↦ q.2 + (q.1, (0 : ℝ))
    fun_prop)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem nativeStripTranslateLp_eq_comp (a : ℝ) (x : Lp F p ν) :
    nativeStripTranslateLp p a x = Lp.compMeasurePreserving (stripShiftMap a)
      (measurePreserving_nativeStripShift a) x := by
  unfold nativeStripTranslateLp
  rw [Lp.compMeasurePreservingₗᵢEquiv_apply]
  rfl

/-- **Joint continuity of translation.** Shifts `a i → a₀` and vectors `x i → x₀` give
`τ_{a i} (x i) → τ_{a₀} x₀` in `Lᵖ`, `p < ∞`. -/
theorem tendsto_nativeStripTranslateLp (hp : p ≠ ∞) {α : Type*} {l : Filter α}
    {a : α → ℝ} {a₀ : ℝ} {x : α → Lp F p ν} {x₀ : Lp F p ν}
    (ha : Tendsto a l (𝓝 a₀)) (hx : Tendsto x l (𝓝 x₀)) :
    Tendsto (fun i ↦ nativeStripTranslateLp p (a i) (x i)) l
      (𝓝 (nativeStripTranslateLp p a₀ x₀)) := by
  simp only [nativeStripTranslateLp_eq_comp]
  exact hx.compMeasurePreservingLp ((continuous_stripShiftMap.tendsto a₀).comp ha)
    (fun i ↦ measurePreserving_nativeStripShift (a i)) (measurePreserving_nativeStripShift a₀) hp

theorem continuous_nativeStripTranslateLp_prod (hp : p ≠ ∞) :
    Continuous fun q : ℝ × Lp F p ν ↦ nativeStripTranslateLp p q.1 q.2 :=
  continuous_iff_continuousAt.2 fun _ ↦
    tendsto_nativeStripTranslateLp hp continuous_fst.continuousAt continuous_snd.continuousAt

/-- **Strong continuity of translation** for `p < ∞`. -/
theorem continuous_nativeStripTranslateLp (hp : p ≠ ∞) (x : Lp F p ν) :
    Continuous fun a : ℝ ↦ nativeStripTranslateLp p a x :=
  (continuous_nativeStripTranslateLp_prod hp).comp (continuous_id.prodMk continuous_const)

/-- The translated native source moves continuously in the ambient jet space, although its
boundary planes `shiftedStripPlanes P a` change with `a`. -/
theorem continuous_val_translateStripSource {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Bool → ℝ → Submodule ℝ E) (hp : p ≠ ∞) (x : StripW1p 0 P p) :
    Continuous fun a : ℝ ↦ (translateStripSource P a p x).val := by
  unfold translateStripSource
  exact continuous_nativeStripTranslateLp hp x.val

/-- **Strong continuity of translated operators.** For a fixed operator `Q` between strip `Lᵖ`
spaces, the conjugates `a ↦ τ_a Q τ_{-a}` are strongly continuous. -/
theorem continuous_conjugate_translate_apply {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (hp : p ≠ ∞) (Q : Lp F p ν →L[ℝ] Lp G p ν) (y : Lp F p ν) :
    Continuous fun a : ℝ ↦ nativeStripTranslateLp p a (Q (nativeStripTranslateLp p (-a) y)) :=
  (continuous_nativeStripTranslateLp_prod hp).comp (continuous_id.prodMk
    (Q.continuous.comp ((continuous_nativeStripTranslateLp_prod hp).comp
      (continuous_neg.prodMk continuous_const))))

/-- The conjugates are bounded by the original operator. -/
theorem norm_conjugate_translate_apply_le {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (Q : Lp F p ν →L[ℝ] Lp G p ν) (a : ℝ) (y : Lp F p ν) :
    ‖nativeStripTranslateLp p a (Q (nativeStripTranslateLp p (-a) y))‖ ≤ ‖Q‖ * ‖y‖ := by
  rw [LinearIsometryEquiv.norm_map]
  refine (Q.le_opNorm _).trans ?_
  rw [LinearIsometryEquiv.norm_map]

end JainFirst.Unconditional.Gluing
