module

public import JainFirst.Pairwise.TrineSpatialGluingProperness
import all JainFirst.Floer.StripTopologyCore

/-!
# Open quotient neighborhoods excluding long two-level configurations

The genuine native quotient projection is open. The continuous-map
separation theorem therefore descends to an open neighborhood of each
unbroken strip class, with a threshold uniform over all representatives
and all longitudinal translations.
-/

public noncomputable section

open Filter Function Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.NativeInterface.V2

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} (A : StripData form) {L₀ L₁ : Set M}
  (input output : HamiltonianChord A L₀ L₁)

local notation "N" => Subtype (fun u : Strip A input output ↦ Strip.Nonstationary u)
local notation "Q" => StripModuli input output

/-- Every unbroken native quotient point has an actual open neighborhood
that excludes every map with the two prescribed long-neck oscillations.
No Hausdorffness, slice, smooth quotient or compactification is assumed. -/
theorem exists_open_stripModuli_avoiding_two_separations
    (s₀ s₁ r₀ r₁ : ℝ) (t₀ t₁ : ChordInterval) {c : ℝ} (hc : 0 < c)
    (q : Q) :
    ∃ V : Set Q, IsOpen V ∧ q ∈ V ∧ ∃ T : ℝ,
      ∀ ℓ ≥ T, ∀ v : N,
        c < dist (v.val.map (stripParameter (s₀-ℓ),t₀))
          (v.val.map (stripParameter (s₁-ℓ),t₀)) →
        c < dist (v.val.map (stripParameter (r₀+ℓ),t₁))
          (v.val.map (stripParameter (r₁+ℓ),t₁)) →
        stripPoint A input output v ∉ V := by
  refine Quotient.inductionOn q ?_
  intro u
  obtain ⟨T,hT⟩ := exists_long_neck_dist_compactStripShift_ge
    u.val.map s₀ s₁ r₀ r₁ t₀ t₁ hc
  let W : Set N := {v | dist v.val.map u.val.map < c/4}
  have hW : IsOpen W :=
    isOpen_lt ((continuous_nativeStrip_map A input output).dist continuous_const)
      continuous_const
  refine ⟨stripPoint A input output '' W,
    isOpenMap_stripPoint A input output W hW, ?_, T, ?_⟩
  · refine ⟨u,?_,rfl⟩
    change dist u.val.map u.val.map < c/4
    simpa only [dist_self] using div_pos hc (by norm_num : (0 : ℝ) < 4)
  · intro ℓ hℓ v hL hR hv
    obtain ⟨w,hw,heq⟩ := hv
    have hRel : (stripTranslation input output).r w v := Quotient.exact heq
    obtain ⟨a,ha⟩ := hRel
    have hMap : w.val.map = compactStripShift a v.val.map := by
      apply compactStripMap_ext
      intro s t
      simpa only [compactStripShift_finite] using ha s t
    have hNear : dist (compactStripShift a v.val.map) u.val.map < c/4 := by
      rw [← hMap]
      exact hw
    exact (hT ℓ hℓ v.val.map hL hR a).not_gt hNear

end JainFirst.NativeInterface.V2
