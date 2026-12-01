module

public import JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.NativeInterface.Data
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Data

/-! Pull genuine longitudinal shifts back through the actual native open chart. -/

public noncomputable section

open Filter Function Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁)

local notation "N" => Subtype (fun u : NativeInterface.Strip input output ↦ Floer.Strip.Nonstationary u)
local notation "Square" => (Floer.ChordInterval × Floer.ChordInterval)

/-- Every regional zero has an eventual family in the same state carrier,
representing its actual physical shifts. The family is obtained from the
exact open image of the original chart and starts at the same state. -/
theorem exists_eventually_shifted_state_of_openEmbedding {W F : Type}
    [TopologicalSpace W] [Zero F] (region : Set W) (sectionMap : W → F) (map : W → C(Square, M))
    (r : {x : W // x ∈ region ∧ sectionMap x = 0} → N) (hr : IsOpenEmbedding r)
    (hMap : ∀ x, (r x).val.map = map x.val)
    (b : {x : W // x ∈ region ∧ sectionMap x = 0}) :
    ∃ f : ℝ → W, f 0 = b.val ∧
      ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ region ∧ sectionMap (f a) = 0 ∧
        map (f a) = Floer.compactStripShift a (r b).val.map := by
  classical
  let v (a : ℝ) : N := shiftNativeStrip A input output a (r b)
  have hv : Continuous v := (continuous_shiftNativeStrip A input output).comp
    (continuous_id.prodMk continuous_const)
  have hv₀ : v 0 = r b := shiftNativeStrip_zero A input output _
  have h0 : v 0 ∈ range r := by rw [hv₀]; exact mem_range_self _
  have hNear : ∀ᶠ a in 𝓝 (0 : ℝ), v a ∈ range r :=
    hv.continuousAt (hr.isOpen_range.mem_nhds h0)
  let choose (a : ℝ) : {x : W // x ∈ region ∧ sectionMap x = 0} :=
    if h : v a ∈ range r then Classical.choose h else b
  have hChoose (a : ℝ) (ha : v a ∈ range r) : r (choose a) = v a := by
    dsimp only [choose]
    rw [dite_eq_left ha]
    exact Classical.choose_spec ha
  let f (a : ℝ) : W := (choose a).val
  refine ⟨f, congrArg Subtype.val (hr.injective ((hChoose 0 h0).trans hv₀)), ?_⟩
  filter_upwards [hNear] with a ha
  refine ⟨(choose a).2.1, (choose a).2.2, ?_⟩
  calc
    map (f a) = (r (choose a)).val.map := (hMap _).symm
    _ = (v a).val.map := congrArg (fun u : N ↦ u.val.map) (hChoose a ha)
    _ = _ := shiftNativeStrip_map A input output _ _

end JainFirst.NativeInterface.V2

