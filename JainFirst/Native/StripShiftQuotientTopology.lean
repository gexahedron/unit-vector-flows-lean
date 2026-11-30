module

public import JainFirst.Floer.StripLongitudinalShift
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Data

/-!
# The topological translation action on native nonstationary strips

Longitudinal translation acts continuously in the specified compact-open
strip topology. The native quotient projection is open because each
saturation is a union of open translates.
-/

public noncomputable section

open Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2900000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁)

local notation "N" => Subtype (fun u : NativeInterface.Strip input output ↦ Floer.Strip.Nonstationary u)

/-- Shift a nonstationary strip within the genuine native quotient carrier. -/
def shiftNativeStrip (a : ℝ) (u : N) : N :=
  ⟨u.val.longitudinalShift a, u.val.longitudinalShift_nonstationary u.property a⟩

@[simp] theorem shiftNativeStrip_map (a : ℝ) (u : N) :
    (shiftNativeStrip A input output a u).val.map = Floer.compactStripShift a u.val.map := by
  unfold shiftNativeStrip
  exact Floer.Strip.longitudinalShift_map _ _

private theorem strip_ext_map {u v : NativeInterface.Strip input output} (he : u.map = v.map) : u = v := by
  cases u
  cases v
  cases he
  rfl

@[simp] theorem shiftNativeStrip_zero (u : N) : shiftNativeStrip A input output 0 u = u := by
  apply Subtype.ext
  apply strip_ext_map (A := A) (input := input) (output := output)
  rw [shiftNativeStrip_map, Floer.compactStripShift_zero]

/-- Shifting the actual representative preserves the quotient point. -/
@[simp] theorem stripPoint_shiftNativeStrip (a : ℝ) (u : N) :
    stripPoint A input output (shiftNativeStrip A input output a u) = stripPoint A input output u := by
  refine Quotient.sound ⟨a, fun s t ↦ ?_⟩
  rw [shiftNativeStrip_map, Floer.compactStripShift_finite]

/-- Both the shift and the native strip can vary continuously. -/
theorem continuous_shiftNativeStrip :
    Continuous (fun p : ℝ × N ↦ shiftNativeStrip A input output p.1 p.2) := by
  have hm : Continuous (fun u : NativeInterface.Strip input output ↦ u.map) := continuous_induced_dom
  have hval : Continuous (fun p : ℝ × N ↦ (shiftNativeStrip A input output p.1 p.2).val) := by
    apply continuous_induced_rng.2
    change Continuous (fun p : ℝ × N ↦ (shiftNativeStrip A input output p.1 p.2).val.map)
    have hInput : Continuous (fun p : ℝ × N ↦ (p.1, p.2.val.map)) :=
      continuous_fst.prodMk (hm.comp (continuous_subtype_val.comp continuous_snd))
    have h : Continuous (fun p : ℝ × N ↦ Floer.compactStripShift p.1 p.2.val.map) :=
      Floer.continuous_compactStripShift.comp hInput
    simpa only [shiftNativeStrip_map] using h
  exact hval.subtype_mk _

/-- The continuous quotient projection for the existing native translation relation. -/
theorem isQuotientMap_stripPoint : IsQuotientMap (stripPoint A input output) :=
  isQuotientMap_quotient_mk'

/-- The genuine native strip quotient projection is open. -/
theorem isOpenMap_stripPoint : IsOpenMap (stripPoint A input output) := by
  let q := stripPoint A input output
  intro U hU
  apply (isQuotientMap_stripPoint A input output).isCoinducing.isOpen_preimage.1
  change IsOpen (q ⁻¹' (q '' U))
  have hSat : q ⁻¹' (q '' U) = ⋃ a : ℝ, shiftNativeStrip A input output a ⁻¹' U := by
    ext u
    simp only [mem_preimage, mem_image, mem_iUnion]
    constructor
    · rintro ⟨v, hv, he⟩
      have hRel : (Floer.stripTranslation input output).r v u := Quotient.exact he
      obtain ⟨a, ha⟩ := hRel
      refine ⟨a, ?_⟩
      have hm : v.val.map = (shiftNativeStrip A input output a u).val.map := by
        rw [shiftNativeStrip_map]
        apply Floer.compactStripMap_ext
        intro s t
        rw [Floer.compactStripShift_finite]
        exact ha s t
      exact (Subtype.ext (strip_ext_map (A := A) (input := input) (output := output) hm) : v = shiftNativeStrip A input output a u) ▸ hv
    · rintro ⟨a, ha⟩
      refine ⟨shiftNativeStrip A input output a u, ha, Quotient.sound ?_⟩
      refine ⟨a, fun s t ↦ ?_⟩
      rw [shiftNativeStrip_map, Floer.compactStripShift_finite]
  rw [hSat]
  apply isOpen_iUnion
  intro a
  exact hU.preimage ((continuous_shiftNativeStrip A input output).comp (continuous_const.prodMk continuous_id))

end JainFirst.NativeInterface.V2

