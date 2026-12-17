module

public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.StripGluingSobolev
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all JainFirst.StripGluingLp
import all JainFirst.StripGluingSobolev
import all TauCeti.Analysis.Sobolev.Strip.Jet
import all TauCeti.Analysis.Sobolev.Strip.Basic
import TauCeti.Analysis.Sobolev.Trace.Reflection.HalfSpace
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Geometry.Symplectic.Floer.Pregluing

/-!
# Global C² representatives for the literal native strip core

Finite-order half-space reflection extends the two cutoff pieces at the two
boundary lines. The pieces add back to the original section everywhere on
the closed strip. Hence the open-strip first jets and both boundary values are
unchanged, with compact support restored by a final cutoff.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti TauCeti.HalfSpaceExtension
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private abbrev Point := ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private def lowerCutoff (t : ℝ) : ℝ := TauCeti.Floer.pregluingCutoff (6 * t - 3)

private theorem contDiff_lowerCutoff : ContDiff ℝ 2 lowerCutoff :=
  TauCeti.Floer.contDiff_pregluingCutoff.comp (by fun_prop)

private theorem lowerCutoff_zero {t : ℝ} (ht : 2 / 3 ≤ t) : lowerCutoff t = 0 :=
  TauCeti.Floer.pregluingCutoff_of_one_le (by linarith)

private theorem lowerCutoff_one {t : ℝ} (ht : t ≤ 1 / 3) : lowerCutoff t = 1 :=
  TauCeti.Floer.pregluingCutoff_of_le_neg_one (by linarith)

private theorem contDiffOn_halfSpace_cut_piece {u : Point → V}
    (hu : ContDiffOn ℝ 2 u Floer.closedStrip) {α : ℝ → ℝ} (hα : ContDiff ℝ 2 α)
    (hαzero : ∀ t ≥ 2 / 3, α t = 0) {φ : Point → Point} (hφ : ContDiff ℝ 2 φ)
    (hφmem : ∀ z : Point, 0 ≤ z.1 → z.1 < 1 → φ z ∈ Floer.closedStrip) :
    ContDiffOn ℝ 2 (fun z : Point ↦ α z.1 • u (φ z)) (upperHalfSpace ℝ) := by
  let U : Set Point := {z | z.1 < 1}
  have hU : IsOpen U := isOpen_lt continuous_fst continuous_const
  intro z hz
  by_cases h : z ∈ U
  · have hφU : MapsTo φ (upperHalfSpace ℝ ∩ U) Floer.closedStrip := by
      exact fun w hw ↦ hφmem w (mem_upperHalfSpace.mp hw.1) hw.2
    have hcomp := hu.comp hφ.contDiffOn hφU
    have hlocal := (contDiffWithinAt_inter (hU.mem_nhds h)).mp (hcomp z ⟨hz, h⟩)
    exact (hα.comp contDiff_fst).contDiffAt.contDiffWithinAt.smul hlocal
  · have hgt : (2 / 3 : ℝ) < z.1 := by
      have hz₁ : 1 ≤ z.1 := le_of_not_gt h
      linarith
    have heq : (fun z : Point ↦ α z.1 • u (φ z)) =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_fst).mem_nhds hgt] with w hw
      have hw' : (2 / 3 : ℝ) < w.1 := hw
      simp [hαzero w.1 hw'.le]
    exact (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq heq |>.contDiffWithinAt

/-- A compactly supported map that is C² within the closed strip has a globally
C² compactly supported representative with exactly the same values on the strip. -/
theorem exists_contDiff_two_compactStrip_extension {u : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 2 u Floer.closedStrip) (hc : HasCompactSupport u) :
    ∃ v : ℝ × ℝ → V, ContDiff ℝ 2 v ∧ HasCompactSupport v ∧ EqOn v u Floer.closedStrip := by
  let lower : Point → V := fun z ↦ lowerCutoff z.1 • u (z.2, z.1)
  let upper : Point → V := fun z ↦ (1 - lowerCutoff (1 - z.1)) • u (z.2, 1 - z.1)
  have hlo : ContDiffOn ℝ 2 lower (upperHalfSpace ℝ) :=
    contDiffOn_halfSpace_cut_piece hu contDiff_lowerCutoff
      (fun _ ht ↦ lowerCutoff_zero ht) (φ := fun z ↦ (z.2, z.1)) (by fun_prop)
      (fun z h₀ h₁ ↦ (show z.1 ∈ Icc (0 : ℝ) 1 from ⟨h₀, h₁.le⟩))
  have hup : ContDiffOn ℝ 2 upper (upperHalfSpace ℝ) :=
    contDiffOn_halfSpace_cut_piece hu
      (contDiff_const.sub (contDiff_lowerCutoff.comp (by fun_prop)))
      (fun t ht ↦ by
        change 1 - lowerCutoff (1 - t) = 0
        rw [lowerCutoff_one (by linarith), sub_self])
      (φ := fun z ↦ (z.2, 1 - z.1)) (by fun_prop)
      (fun z h₀ h₁ ↦ (show 1 - z.1 ∈ Icc (0 : ℝ) 1 from ⟨by linarith, by linarith⟩))
  obtain ⟨l, hl, hle⟩ := exists_contDiff_extension_halfSpace 2 lower hlo
  obtain ⟨r, hr, hre⟩ := exists_contDiff_extension_halfSpace 2 upper hup
  let g : Point → V := fun z ↦ l (z.2, z.1) + r (1 - z.2, z.1)
  have hg : ContDiff ℝ 2 g := (hl.comp (by fun_prop)).add (hr.comp (by fun_prop))
  have hgu : EqOn g u Floer.closedStrip := by
    intro z hz
    have hlo' : (z.2, z.1) ∈ upperHalfSpace ℝ := mem_upperHalfSpace.mpr hz.1
    have hup' : (1 - z.2, z.1) ∈ upperHalfSpace ℝ := mem_upperHalfSpace.mpr (sub_nonneg.mpr hz.2)
    change l (z.2, z.1) + r (1 - z.2, z.1) = u z
    rw [hle hlo', hre hup']
    simp only [lower, upper, sub_sub_cancel, Prod.mk.eta]
    rw [← add_smul, add_sub_cancel]
    exact one_smul ℝ _
  obtain ⟨β, hβ, -, hβ₁, hβc, -⟩ := hc.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ
    (subset_univ (tsupport u))
  refine ⟨fun z ↦ β z • g z, (hβ.of_le (by simp)).smul hg, hβc.smul_right, ?_⟩
  intro z hz
  change β z • g z = u z
  rw [hgu hz]
  by_cases hs : z ∈ tsupport u
  · rw [(hβ₁ z hs).self_of_nhds, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hs, smul_zero]

private theorem stripOpen_ae : ∀ᵐ z ∂μ, z ∈ Floer.openStrip :=
  ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet

private theorem stripClosed_mem_nhds {z : Point} (hz : z ∈ Floer.openStrip) :
    Floer.closedStrip ∈ 𝓝 z :=
  mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)

/-- The finite-order extension represents exactly the same raw jet on the
open-strip measure, for every growing rate and any exponent. -/
theorem exists_stripCore_contDiff_two_representative (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞)
    (x : Lp (V × V × V) p μ) (hx : x ∈ stripCore δ planes p) :
    ∃ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ ∧ HasCompactSupport ξ ∧
      (∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s) ∧
      (x : ℝ × ℝ → V × V × V) =ᵐ[μ] stripJet δ ξ := by
  obtain ⟨u, hu, hc, hplanes, hreal⟩ := hx
  obtain ⟨v, hv, hvc, heq⟩ := exists_contDiff_two_compactStrip_extension (hu.of_le (by simp)) hc
  refine ⟨v, hv, hvc, fun s ↦ ?_, ?_⟩
  · have h₀ : (s, (0 : ℝ)) ∈ Floer.closedStrip := ⟨le_rfl, zero_le_one⟩
    have h₁ : (s, (1 : ℝ)) ∈ Floer.closedStrip := ⟨zero_le_one, le_rfl⟩
    rw [heq h₀, heq h₁]
    exact hplanes s
  · filter_upwards [hreal, stripOpen_ae] with z hξ hz
    have hvu : v =ᶠ[𝓝 z] u := mem_of_superset (stripClosed_mem_nhds hz) (fun _ h ↦ heq h)
    rw [hξ]
    simp only [stripJet, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz),
      hvu.self_of_nhds, hvu.fderiv_eq]

section FixedPlanes

open StripGluing.Sobolev TauCeti.StripSobolev

private theorem measure_eq_native_open : stripMeasure = μ := by
  rw [JainFirst.StripGluing.stripMeasure_eq_openBand]
  congr 1
  ext z
  simp [JainFirst.StripGluing.openBand, Floer.openStrip]

private theorem nativeStrip_id_measurePreserving : MeasurePreserving id stripMeasure μ := by
  rw [measure_eq_native_open]
  exact MeasurePreserving.id _

private def nativeStripRawReading (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (V × V × V) p μ →L[ℝ] Lp (V × V × V) p stripMeasure :=
  (Lp.compMeasurePreservingₗᵢ ℝ id nativeStrip_id_measurePreserving).toContinuousLinearMap

private theorem nativeStripRawReading_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Lp (V × V × V) p μ) : nativeStripRawReading p x =ᵐ[stripMeasure] x :=
  Lp.coeFn_compMeasurePreserving x nativeStrip_id_measurePreserving

variable (F₀ F₁ : Submodule ℝ V)

local notation "planes" => (fun (side : Bool) (_ : ℝ) ↦ ite (side = true) F₁ F₀)

private theorem nativeStripRawReading_mem_testCompletion (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p 0 planes p) : nativeStripRawReading p x.val ∈ W1p F₀ F₁ p := by
  let C := (W1p F₀ F₁ p).comap (nativeStripRawReading p).toLinearMap
  have hC : IsClosed (C : Set (Lp (V × V × V) p μ)) :=
    (isClosed_W1p F₀ F₁ p).preimage (nativeStripRawReading p).continuous
  have hspan : Submodule.span ℝ (stripCore 0 planes p) ≤ C := by
    apply Submodule.span_le.2
    intro w hw
    obtain ⟨ξ, hξ, hc, hplanes, hreal⟩ :=
      exists_stripCore_contDiff_two_representative 0 planes p w hw
    obtain ⟨R, hR, hsupport⟩ := hc.isBounded.subset_ball_lt 0 (0 : Point)
    let test : testSection F₀ F₁ := ⟨ξ, mem_testSection_iff.2 ⟨hξ,
      fun s ↦ by simpa using (hplanes s).1, fun s ↦ by simpa using (hplanes s).2,
      R, fun s t hs ↦ image_eq_zero_of_notMem_tsupport (fun hz ↦ by
        have hn : ‖(s, t)‖ < R := by simpa [Metric.mem_ball] using hsupport hz
        have hf : |s| ≤ ‖(s, t)‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le (s, t)
        exact (not_lt_of_ge hs) (hf.trans_lt hn))⟩⟩
    change nativeStripRawReading p w ∈ W1p F₀ F₁ p
    have heq : nativeStripRawReading p w = StripGluing.Sobolev.testJet F₀ F₁ p test := by
      apply Lp.ext
      have hm : stripMeasure ≤ μ := measure_eq_native_open.le
      filter_upwards [nativeStripRawReading_ae p w, hreal.filter_mono (ae_mono hm),
        stripOpen_ae.filter_mono (ae_mono hm), StripGluing.Sobolev.testJet_ae F₀ F₁ p test]
        with z hread hz hΩ ht
      rw [hread, hz, ht]
      change stripJet 0 ξ z = jet ξ z
      simp only [stripJet, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hΩ),
        zero_mul, Real.exp_zero, one_smul, jet_apply]
    rw [heq]
    exact StripGluing.Sobolev.testJet_mem F₀ F₁ p test
  exact (Submodule.topologicalClosure_minimal _ hspan hC) x.property

/-- The literal unweighted completed strip with fixed planes reads into the
globally smooth test completion with those same planes. -/
def nativeStripFixedReading (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripW1p 0 planes p →L[ℝ] W1p F₀ F₁ p :=
  ((nativeStripRawReading p).comp (StripW1p 0 planes p).subtypeL).codRestrict _
    (nativeStripRawReading_mem_testCompletion F₀ F₁ p)

/-- The fixed-plane reading retains all three literal jet entries almost everywhere. -/
theorem nativeStripFixedReading_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p 0 planes p) : (nativeStripFixedReading F₀ F₁ p x).val =ᵐ[stripMeasure] x.val :=
  nativeStripRawReading_ae p x.val

end FixedPlanes

end JainFirst.Native.Slice.Block
