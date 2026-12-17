module

public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.StripCompactnessHamiltonianEnergy
import Mathlib.Analysis.Normed.Module.HahnBanach
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-!
# Genuine translation jets for Hamiltonian strips

Nonstationarity makes the raw longitudinal translation jet nonzero for any
time-dependent pair structure and Hamiltonian. Smooth closed-strip representatives
with sufficiently fast decay give actual native completion elements and bounded
normalized slice functionals. Only the interior must agree with the unrestricted
manifold derivative; the smooth representative retains the true boundary traces.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : NativeInterface.PairData (form := form)} {L₀ L₁ : Set M}
  {input output : NativeInterface.Chord A L₀ L₁}

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

/-- The actual translation of a nonstationary Hamiltonian strip cannot be the
zero element of the native weighted completion. -/
theorem strip_translation_jet_ne_zero (u : Floer.Strip A input output)
    (hu : u.Nonstationary) (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ E)
    (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (frame : ∀ z, TangentSpace I (Floer.stripMap u.map z) ≃L[ℝ] E)
    (orbit : StripW1p δ planes p)
    (hreal : (orbit.val : Point → E × E × E) =ᵐ[μ] stripJet δ (fun z ↦ frame z
      (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) z (1, 0)))) : orbit ≠ 0 := by
  intro hzero
  have hder : ∀ᵐ z ∂μ,
      mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) z (1, 0) = 0 := by
    subst orbit
    filter_upwards [hreal, Lp.coeFn_zero (E × E × E) p μ] with z hz h₀
    have hf := congrArg Prod.fst (h₀.symm.trans hz)
    change 0 = Real.exp (δ * |z.1|) • frame z
      (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) z (1, 0)) at hf
    have he : frame z (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) z (1, 0)) = 0 :=
      (smul_eq_zero.mp hf.symm).resolve_left (Real.exp_ne_zero _)
    exact (frame z).injective (he.trans (map_zero _).symm)
  have henergy : u.energy = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hder, ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzin
    rw [u.density_eq_tame_square hzin, hz]
    exact SmoothBundleForm.eval₂_zero_left _ _ _
  exact (u.energy_pos_of_nonstationary_hamiltonian hu).ne' henergy

/-- A decaying smooth representative of the physical translation field gives
an actual nonzero completed jet and a bounded real slice normalized at that jet. -/
theorem exists_strip_translation_slice_of_exp_decay (u : Floer.Strip A input output)
    (hu : u.Nonstationary) {δ rate C R : ℝ} (hrate : δ < rate)
    (planes : Bool → ℝ → Submodule ℝ E) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ⊤)
    (frame : ∀ z, TangentSpace I (Floer.stripMap u.map z) ≃L[ℝ] E)
    (ξ : Point → E) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hphysical : EqOn ξ (fun z ↦ frame z
      (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) z (1, 0))) Floer.openStrip)
    (hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s)
    (hdec : ∀ z ∈ Floer.closedStrip, R ≤ |z.1| →
      ‖(ξ z, fderivWithin ℝ ξ Floer.closedStrip z (1, 0),
        fderivWithin ℝ ξ Floer.closedStrip z (0, 1))‖ ≤
          C * Real.exp (-(rate * |z.1|))) :
    ∃ (orbit : StripW1p δ planes p) (slice : StripW1p δ planes p →L[ℝ] ℝ),
      (orbit.val : Point → E × E × E) =ᵐ[μ] stripJet δ (fun z ↦ frame z
        (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) z (1, 0))) ∧
      orbit ≠ 0 ∧ slice orbit = 1 := by
  obtain ⟨orbit, horbit⟩ := exists_stripW1p_of_exp_decay hrate planes p hp ξ hξ hplanes hdec
  have hreal : (orbit.val : Point → E × E × E) =ᵐ[μ] stripJet δ (fun z ↦ frame z
      (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) z (1, 0))) := by
    filter_upwards [horbit, ae_restrict_mem
      (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzin
    have heq : ξ =ᶠ[𝓝 z] (fun w ↦ frame w
        (mfderiv 𝓘(ℝ, Point) I (Floer.stripMap u.map) w (1, 0))) := by
      filter_upwards [(isOpen_Ioo.preimage continuous_snd).mem_nhds hzin] with w hw
      exact hphysical hw
    rw [hz]
    simp only [stripJet, heq.self_of_nhds, heq.fderivWithin_eq_of_nhds]
  have hn := strip_translation_jet_ne_zero u hu δ planes p frame orbit hreal
  have hnrm := norm_ne_zero_iff.mpr hn
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ orbit hnrm
  refine ⟨orbit, ‖orbit‖⁻¹ • ℓ, hreal, hn, ?_⟩
  simp only [smul_apply, smul_eq_mul, hℓ, RCLike.ofReal_real_eq_id, id_eq,
    inv_mul_cancel₀ hnrm]

end JainFirst.Native.StripAnalysis
