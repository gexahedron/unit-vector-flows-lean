module

public import JainFirst.Floer.V4.PairExistence.StationaryStripJets
public import JainFirst.Native.StripAnalysis.DecayingMembership
public import JainFirst.StripComplexRealization
import all JainFirst.StripComplexRealization
import all JainFirst.Native.BlockC2Geometry
import all JainFirst.NativeInterface.V2.Strips

/-!
# Interior test functions in the literal weighted spatial strip completion

The fixed geometric frame may have different moving trace planes at every
longitudinal coordinate. Interior tests vanish at both trace times and lift
to that exact raw-jet completion. The target isometry is the ordinary
Lebesgue coordinate change.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Set TauCeti TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "Point" => (ℝ × ℝ)
local notation "ν" => Measure.restrict (volume : Measure ℂ) (openComplexStrip : Set ℂ)
local notation "μ" => Measure.restrict (volume : Measure Point) openStrip

private theorem measurePreserving_nativeComplex :
    MeasurePreserving Complex.measurableEquivRealProd ν μ := by
  change MeasurePreserving Complex.measurableEquivRealProd
    ((volume : Measure ℂ).restrict (Complex.measurableEquivRealProd ⁻¹' openStrip)) μ
  exact stripRealProd_measurePreserving

/-- Exact transport of the native equation target into the interior complex strip. -/
def nativeComplexStripLpEquiv : StripLp (E := V) p ≃ₗᵢ[ℝ] Lp V p ν :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_nativeComplex
    (measurePreserving_nativeComplex.symm Complex.measurableEquivRealProd)
    (Eventually.of_forall Complex.measurableEquivRealProd.apply_symm_apply)

theorem nativeComplexStripLpEquiv_ae (a : StripLp (E := V) p) :
    nativeComplexStripLpEquiv p a =ᵐ[ν] fun z ↦ a (z.re, z.im) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ _ _ _ a

variable (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)

/-- An interior test has literal weighted value and both weighted derivative slots,
with vanishing trace in the given moving planes. -/
theorem exists_nativeWeight_interiorComplexTest (hp : p ≠ ⊤) (φ : 𝓓(openComplexStrip, V)) :
    ∃ b : StripW1p δ planes p,
      (b.val : Point → V × V × V) =ᵐ[μ]
        stripJet δ ((φ : ℂ → V) ∘ Complex.equivRealProdCLM.symm) := by
  let e := Complex.equivRealProdCLM
  let ξ : Point → V := (φ : ℂ → V) ∘ e.symm
  have hξ : ContDiff ℝ ∞ ξ := φ.contDiff.comp e.symm.contDiff
  have hξc : HasCompactSupport ξ := φ.hasCompactSupport.comp_homeomorph e.symm.toHomeomorph
  have hξs : tsupport ξ ⊆ openStrip := by
    intro z hz
    have h := φ.tsupport_subset
      (tsupport_comp_subset_preimage (φ : ℂ → V) e.symm.continuous hz)
    change (e.symm z).im ∈ Ioo (0 : ℝ) 1 at h
    change z.2 ∈ Ioo (0 : ℝ) 1
    simpa [e, Complex.equivRealProdCLM_symm_apply, Complex.add_im, Complex.mul_im] using h
  have hplanes : ∀ s, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
    intro s
    have h₀ := image_eq_zero_of_notMem_tsupport (f := ξ) (x := (s, 0)) (fun h ↦
      (show ¬(s, (0 : ℝ)) ∈ openStrip from by simp [openStrip]) (hξs h))
    have h₁ := image_eq_zero_of_notMem_tsupport (f := ξ) (x := (s, 1)) (fun h ↦
      (show ¬(s, (1 : ℝ)) ∈ openStrip from by simp [openStrip]) (hξs h))
    rw [h₀, h₁]
    exact ⟨(planes false s).zero_mem, (planes true s).zero_mem⟩
  obtain ⟨R, hR⟩ := hξc.isCompact.exists_bound_of_continuousOn
    (continuous_fst.continuousOn : ContinuousOn (Prod.fst : Point → ℝ) (tsupport ξ))
  apply exists_stripW1p_of_exp_decay (rate := δ + 1) (C := 0) (R := R + 1)
    (by linarith) planes p hp ξ hξ.contDiffOn hplanes
  intro z hz hs
  have hNot : z ∉ tsupport ξ := fun hm ↦ (not_le_of_gt (by linarith : R < |z.1|))
    (by simpa only [Real.norm_eq_abs] using hR z hm)
  have hz0 := image_eq_zero_of_notMem_tsupport (f := ξ) hNot
  have hClosed : IsClosed (tsupport ξ) := isClosed_closure
  have heq : ξ =ᶠ[𝓝 z] (fun _ ↦ (0 : V)) := by
    filter_upwards [hClosed.isOpen_compl.mem_nhds hNot] with w hw
    exact image_eq_zero_of_notMem_tsupport hw
  have hD : fderivWithin ℝ ξ closedStrip z = 0 := by
    rw [heq.fderivWithin_eq_of_nhds, fderivWithin_const_apply]
  simp [hz0, hD]

/-- Transport of an actual moving-plane weighted jet operator contains every
classical interior test with the same literal growing exponential weight. -/
theorem exists_nativeWeight_complexInteriorOperatorTest (hp : p ≠ ⊤)
    (A : StripW1p δ planes p →L[ℝ] StripLp (E := V) p)
    (J S : ℂ → V →L[ℝ] V)
    (hA : ∀ b : StripW1p δ planes p, A b =ᵐ[μ] fun w ↦
      (b.val w).2.1 + J (Complex.equivRealProdCLM.symm w) ((b.val w).2.2) +
        S (Complex.equivRealProdCLM.symm w) ((b.val w).1))
    (φ : 𝓓(openComplexStrip, V)) :
    ∃ b : StripW1p δ planes p, nativeComplexStripLpEquiv p (A b) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.re|) •
        (fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z Complex.I) + S z (φ z)) := by
  let e := Complex.equivRealProdCLM
  let ξ : Point → V := (φ : ℂ → V) ∘ e.symm
  obtain ⟨b, hb⟩ := exists_nativeWeight_interiorComplexTest p δ planes hp φ
  have he : (Complex.measurableEquivRealProd : ℂ → Point) = e := by
    funext z
    exact rfl
  have hmp := measurePreserving_nativeComplex.quasiMeasurePreserving
  refine ⟨b, ?_⟩
  have hφ : ξ ∘ e = (φ : ℂ → V) :=
    funext fun z ↦ congrArg (φ : ℂ → V) (e.symm_apply_apply z)
  have hΩ : MeasurableSet (openComplexStrip : Set ℂ) := openComplexStrip.isOpen.measurableSet
  filter_upwards [nativeComplexStripLpEquiv_ae p (A b), hmp.ae_eq_comp (hA b),
    hmp.ae_eq_comp hb, ae_restrict_mem hΩ] with z h0 h1 h2 hz
  simp only [Function.comp_apply, he] at h1 h2
  have hz' : (z.re, z.im) ∈ openStrip := hz
  rw [h0, show (z.re, z.im) = e z from rfl, h1, h2, e.symm_apply_apply, stripJet]
  have hw : e z ∈ openStrip := hz'
  have hN : closedStrip ∈ 𝓝 (e z) := mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hw) (fun _ h ↦ Ioo_subset_Icc_self h)
  have hs := fderiv_comp_equivRealProdCLM_one ξ z
  have ht := fderiv_comp_equivRealProdCLM_I ξ z
  rw [hφ] at hs ht
  simp only [stdComplexLineReal_eq, stdComplexLineImag_eq] at hs ht
  simp only [fderivWithin_of_mem_nhds hN, Prod.smul_fst, Prod.smul_snd, map_smul]
  change Real.exp (δ * |z.re|) • fderiv ℝ ξ (e z) (1, 0) +
      Real.exp (δ * |z.re|) • J z (fderiv ℝ ξ (e z) (0, 1)) +
      Real.exp (δ * |z.re|) • S z (ξ (e z)) = _
  have hξz : ξ (e z) = φ z := congrFun hφ z
  rw [← hs, ← ht, hξz]
  simp only [smul_add]

end JainFirst.Native.StripAnalysis
