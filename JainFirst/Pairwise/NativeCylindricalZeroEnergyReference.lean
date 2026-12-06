module

public import JainFirst.Pairwise.CobordismFixedBoundaryAmbientFrame
public import JainFirst.Native.StripAnalysis.SquareIntegrable
public import JainFirst.NativePairedCompletedZeroEnergyReadout
import all JainFirst.NativeInterface.V2.StripSpaces
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-!
# The original cylindrical reference velocity is square integrable

The physical translation vector is already an element of the retained
positive-weight completion. Its first unweighted jet slot is the actual
longitudinal derivative in the same frame. The continuous ambient frame
is bounded on the compactified strip, so its physical readout is L².
No lower energy estimate, compact target, or new asymptotic selector is
needed for this reference estimate.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeCylindricalZero

open Floer NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 160000

variable {E W H M : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord A L₀ L₁}

local instance energyReferenceExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "ν" => (volume.restrict openStrip : Measure Point)

/-- Read the L² ambient longitudinal derivative directly from the actual
completed physical translation vector in the original positive weight. -/
theorem ambient_longitudinal_memLp_of_translationJet
    (u : Strip A input output) (F : CobordismFixedBoundaryAmbientFrame i u.map)
    {δ : ℝ} (hδ : 0 < δ) {planes : Bool → ℝ → Submodule ℝ E}
    (orbit : StripW1p δ planes 4)
    (hRaw : (orbit.val : Point → E × E × E) =ᵐ[ν]
      stripJet δ (fun z ↦ (F.frame (stripParameter z.1, chordParameter z.2)).symm
        (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0)))) :
    MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z (1, 0)) 2 ν := by
  let ξ (z : Point) : E :=
    (F.frame (stripParameter z.1, chordParameter z.2)).symm
      (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))
  have hRawLp := memLp_unweightedStripJet_two hδ planes orbit
  have hv : MemLp (fun z : Point ↦ Real.exp (-δ * |z.1|) • (orbit.val z).1) 2 ν := by
    have h := (ContinuousLinearMap.fst ℝ E (E × E)).comp_memLp' hRawLp
    exact MemLp.ae_eq (Filter.Eventually.of_forall fun z ↦
      (ContinuousLinearMap.fst ℝ E (E × E)).map_smul (Real.exp (-δ * |z.1|))
        (orbit.val z)) h
  have hξ : MemLp ξ 2 ν := by
    apply MemLp.ae_eq ?_ hv
    filter_upwards [hRaw] with z hz
    rw [hz]
    change Real.exp (-δ * |z.1|) • (Real.exp (δ * |z.1|) • ξ z) = ξ z
    rw [smul_smul, ← Real.exp_add, show -δ * |z.1| + δ * |z.1| = 0 by ring,
      Real.exp_zero, one_smul]
  have ho : IsOpen (openStrip : Set Point) := isOpen_Ioo.preimage continuous_snd
  have hs : ContDiffOn ℝ 1 (i ∘ stripMap u.map) openStrip :=
    ((i.contMDiff.comp_contMDiffOn u.smooth).contDiffOn.of_le (by simp)).mono
      (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hm : AEStronglyMeasurable
      (fun z ↦ fderiv ℝ (i ∘ stripMap u.map) z (1, 0)) ν :=
    ((hs.continuousOn_fderiv_of_isOpen ho le_rfl).clm_apply
      (continuousOn_const (c := ((1, 0) : Point)))).aestronglyMeasurable
        (μ := volume) ho.measurableSet
  apply hξ.of_le_mul (c := ‖F.matrix‖) hm
  filter_upwards [ae_restrict_mem ho.measurableSet] with z hz
  have hd : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap u.map) z :=
    ((u.smooth.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contMDiffAt
      (ho.mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := i.contMDiff.mdifferentiableAt (x := stripMap u.map z) (by simp)
  have hchain := mfderiv_comp z hi hd
  rw [mfderiv_eq_fderiv] at hchain
  have he : fderiv ℝ (i ∘ stripMap u.map) z (1, 0) =
      F.matrix (stripParameter z.1, chordParameter z.2) (ξ z) := by
    rw [F.matrix_eq]
    change fderiv ℝ (i ∘ stripMap u.map) z (1, 0) =
      mfderiv I 𝓘(ℝ, W) i (stripMap u.map z)
        (F.frame (stripParameter z.1, chordParameter z.2)
          ((F.frame (stripParameter z.1, chordParameter z.2)).symm
            (mfderiv 𝓘(ℝ, Point) I (stripMap u.map) z (1, 0))))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    exact DFunLike.congr_fun hchain (1, 0)
  rw [he]
  exact ((F.matrix (stripParameter z.1, chordParameter z.2)).le_opNorm (ξ z)).trans
    (mul_le_mul_of_nonneg_right (F.matrix.norm_coe_le_norm _) (norm_nonneg _))

end JainFirst.Pairwise.NativeCylindricalZero
