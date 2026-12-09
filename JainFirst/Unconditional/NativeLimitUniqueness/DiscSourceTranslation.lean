module

public import JainFirst.Unconditional.NativeLimitUniqueness.SourceTranslationCore
public import JainFirst.Unconditional.DiscNativeConvergence.Main
import all JainFirst.Native.NativeDiscFacePreglueCutoff

/-!
# Transport of a retained disc reading under actual source translation

Two lifts of one native unary moduli point differ by an actual longitudinal
translation of the strip.  The retained reading transports by adding that
translation to its node.  The side, disc, area, scale and every jet clause
are preserved by literal equality of the source-reading functions.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer StripCompactness NativeDiscFacePreglue DiscNativeConvergence

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

/-- Adding a longitudinal source translation changes only the real node
of the same side-coordinate disc rescaling. -/
theorem rescaledPoint_add_node (upper : Bool) (a t ε : ℝ) (z : ℂ) :
    rescaledPoint upper (a + t) ε z = rescaledPoint upper a ε z + (t, 0) := by
  cases upper <;> ext <;> simp [rescaledPoint] <;> ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool} {disc : ℂ → M} {energy : ℝ}

/-- Pull back a supplied retained reading to the original source sequence.
Only its node changes, by the exact pointwise source translation; no node,
scale, representative or subsequence is selected again. -/
def stripDiscReading_source_translation
    (w v : ℕ → {u : Strip A x x // u.Nonstationary}) (t : ℕ → ℝ)
    (hmap : ∀ n, (v n).val.map = ((w n).val.longitudinalShift (t n)).map)
    (R : StripDiscReading I x upper disc energy v) :
    StripDiscReading I x upper disc energy w where
  node n := R.node n + t n
  scale := R.scale
  scale_pos := R.scale_pos
  scale_tendsto := R.scale_tendsto
  root := by
    have hread :
        (fun n p ↦ (w n).val.complexMap (p + ((R.node n + t n : ℝ) : ℂ))) =
        (fun n p ↦ (v n).val.complexMap (p + (R.node n : ℂ))) := by
      funext n p
      rw [complexMap_source_translation (fun n ↦ (w n).val) (fun n ↦ (v n).val)
        t hmap n]
      congr 1
      simp only [Complex.ofReal_add, add_assoc]
    rw [hread]
    exact R.root
  disc_conv := by
    have hread :
        (fun n ζ ↦ stripMap (w n).val.map
          (rescaledPoint upper (R.node n + t n) (R.scale n) ζ)) =
        (fun n ζ ↦ stripMap (v n).val.map
          (rescaledPoint upper (R.node n) (R.scale n) ζ)) := by
      funext n ζ
      rw [stripMap_source_translation (fun n ↦ (w n).val) (fun n ↦ (v n).val)
        t hmap n, rescaledPoint_add_node]
    rw [hread]
    exact R.disc_conv
  energy := source_translation_energy_tendsto
    (fun n ↦ (w n).val) (fun n ↦ (v n).val) t hmap R.energy

end JainFirst.Unconditional.NativeLimitUniqueness
