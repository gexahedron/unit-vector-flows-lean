module

public import JainFirst.Analysis.ContinuousShiftRoot
public import JainFirst.Analysis.StripShiftIntegral
public import JainFirst.Floer.StripShiftSeparation
public import JainFirst.Native.StripShiftQuotientTopology
public import JainFirst.NativeInterface.Data
public import JainFirst.Topology.LocalSliceOpenEmbedding
import all JainFirst.Native.StripShiftQuotientTopology
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Data

/-!
# A local native quotient slice from a compact-open phase

Small shifts are selected by the actual scalar phase. Large shifts were
excluded in the native compact-open topology. The existing quotient map
therefore restricts to an open embedding of nearby phase-zero strips.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Floer

/-- Evaluation after the exact compactified translation is the same
physical shift as the one in the averaged phase integral. -/
theorem stripShiftIntegral_compactStripShift {M A : Type} [TopologicalSpace M]
    (ι : M → A) (K : (ℝ × ℝ) × A → ℝ) (m : C(ChordInterval × ChordInterval, M)) (a : ℝ) :
    JainFirst.Analysis.stripShiftIntegral K (1, 0) (ι ∘ stripMap m) a =
      JainFirst.Analysis.stripShiftIntegral K (1, 0) (ι ∘ stripMap (compactStripShift a m)) 0 := by
  simp only [JainFirst.Analysis.stripShiftIntegral, zero_smul, add_zero, Function.comp_apply,
    stripMap_compactStripShift]
  apply integral_congr_ae
  apply ae_of_all
  intro z
  have hz : z + a • ((1, 0) : ℝ × ℝ) = (z.1 + a, z.2) := by ext <;> simp
  exact congrArg (fun w : ℝ × ℝ ↦ K (z, ι (stripMap m w))) hz

end JainFirst.Floer

namespace JainFirst.NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4300000
set_option synthInstance.maxHeartbeats 125000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : PairData (form := form)) {L₀ L₁ : Set M}
  (input output : Chord A L₀ L₁)

local notation "N" => Subtype (fun u : NativeInterface.Strip input output ↦ Floer.Strip.Nonstationary u)
local notation "Square" => (Floer.ChordInterval × Floer.ChordInterval)

/-- The actual quotient is locally the phase-zero slice in the native
compact-open topology. The neighborhood may be chosen inside any given
open neighborhood where the completed chart recovers the native maps. -/
theorem exists_stripPhase_openSlice (u₀ : N)
    (F : ℝ → C(Square, M) → ℝ) (hF : Continuous (uncurry F))
    (hD : Continuous (fun p : ℝ × C(Square, M) ↦ deriv (fun r ↦ F r p.2) p.1))
    (hF₀ : F 0 u₀.val.map = 0) (hD₀ : 0 < deriv (fun r ↦ F r u₀.val.map) 0)
    (hShift : ∀ a m, F a m = F 0 (Floer.compactStripShift a m))
    (W₀ : Set N) (hW₀ : IsOpen W₀) (h₀ : u₀ ∈ W₀) :
    ∃ W : Set N, IsOpen W ∧ u₀ ∈ W ∧ W ⊆ W₀ ∧
      IsOpenEmbedding (fun u : ↥(W ∩ {u : N | F 0 u.val.map = 0}) ↦ stripPoint A input output u.val) := by
  let m : N → C(Square, M) := fun u ↦ u.val.map
  let q := stripPoint A input output
  obtain ⟨ε, hε, U, hU, huU, α, hα, _, hRoot⟩ :=
    JainFirst.Analysis.exists_continuous_unique_small_shift F hF hD hF₀ hD₀
  obtain ⟨d, hd, hSeparate⟩ := u₀.val.exists_translation_small_of_closeness u₀.property hε
  have hm : Continuous m := (show Continuous (fun u : NativeInterface.Strip input output ↦ u.map)
    from continuous_induced_dom).comp continuous_subtype_val
  let V := m ⁻¹' U
  let S := {u : N | F 0 (m u) = 0}
  let W := W₀ ∩ V ∩ m ⁻¹' ball (m u₀) d
  have hV : IsOpen V := hU.preimage hm
  have hW : IsOpen W := (hW₀.inter hV).inter (isOpen_ball.preimage hm)
  have huW : u₀ ∈ W := ⟨⟨h₀, huU⟩, mem_ball_self hd⟩
  have hWV : W ⊆ V := fun _ hb ↦ hb.1.2
  let gauge : N → N := fun u ↦ shiftNativeStrip A input output (α (m u)) u
  have hg : ContinuousOn gauge V :=
    (continuous_shiftNativeStrip A input output).comp_continuousOn
      ((hα.comp hm.continuousOn (fun _ hu ↦ hu)).prodMk continuousOn_id)
  have hgS : MapsTo gauge V S := by
    intro u hu
    change F 0 (shiftNativeStrip A input output (α (m u)) u).val.map = 0
    rw [shiftNativeStrip_map, ← hShift]
    exact (hRoot _ hu).2.1
  have hOrbit : EqOn (q ∘ gauge) q V := fun u _ ↦ stripPoint_shiftNativeStrip A input output (α (m u)) u
  have hZero : (0 : ℝ) ∈ Icc (-ε) ε := ⟨neg_nonpos.mpr hε.le, hε.le⟩
  have hFixed : EqOn gauge id (V ∩ S) := by
    intro u hu
    have he : α (m u) = 0 := ((hRoot _ hu.1).2.2 0 hZero hu.2).symm
    change shiftNativeStrip A input output (α (m u)) u = u
    rw [he, shiftNativeStrip_zero]
  have hInj : InjOn q (W ∩ S) := by
    intro v hv w hw hq
    have hRel : (Floer.stripTranslation input output).r v w := Quotient.exact hq
    obtain ⟨a, ha⟩ := hRel
    have haε : |a| < ε := hSeparate (m v) (m w) hv.1.2 hw.1.2 a ha
    have hmSlide : m v = Floer.compactStripShift a (m w) := Floer.compactStripMap_ext fun s t ↦
      (ha s t).trans (Floer.compactStripShift_finite a (m w) s t).symm
    have hv₀ : F 0 (m v) = 0 := hv.2
    have hFa : F a (m w) = 0 := (hShift a (m w)).trans ((congrArg (F 0) hmSlide).symm.trans hv₀)
    have hRootw := hRoot (m w) (hWV hw.1)
    have ha₀ : a = 0 := (hRootw.2.2 a (abs_le.mp haε.le) hFa).trans
      (hRootw.2.2 0 hZero hw.2).symm
    apply Subtype.ext
    apply strip_ext_map (A := A) (input := input) (output := output)
    rwa [ha₀, Floer.compactStripShift_zero] at hmSlide
  exact ⟨W, hW, huW, fun _ hu ↦ hu.1.1,
    JainFirst.isOpenEmbedding_local_slice q (isQuotientMap_stripPoint A input output).continuous
      (isOpenMap_stripPoint A input output) hV hW hWV gauge hg hgS hOrbit hFixed hInj⟩

end JainFirst.NativeInterface.V2

