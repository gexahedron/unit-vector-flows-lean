module

public import JainFirst.Native.BlockF2Operator
public import TauCeti.Analysis.Sobolev.Strip.Jet
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# Variable CR coefficients on the actual raw strip completion

Every compact interior smooth test section belongs to the literal V2 growing
completion for arbitrary curved boundary planes. A bounded variable coefficient
then acts on the actual three jet slots, with the correct weighted CR formula.
The coefficient includes the zeroth-order term of a varying compatible path.
This construction proves boundedness and the test realization, not Fredholmness.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal

namespace JainFirst.Native.Slice.Block.F3

open NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The smooth full derivative jet has compact support whenever its value does. -/
theorem hasCompactSupport_fullJet {ξ : ℝ × ℝ → V} (hξ : HasCompactSupport ξ) :
    HasCompactSupport (StripSobolev.jet ξ) := by
  have hs := HasCompactSupport.fderiv_apply (𝕜 := ℝ) hξ (1, 0)
  have ht := HasCompactSupport.fderiv_apply (𝕜 := ℝ) hξ (0, 1)
  have hv := hasCompactSupport_iff_eventuallyEq.mp hξ
  rw [hasCompactSupport_iff_eventuallyEq] at hs ht ⊢
  filter_upwards [hv, hs, ht] with z hz hs ht
  exact Prod.ext hz (Prod.ext hs ht)

/-- Every smooth compact interior section has an actual element of the growing
raw jet completion, for every boundary-plane assignment and every real weight. -/
theorem exists_stripW1p_interiorTest (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ V) {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ ∞ ξ) (hc : HasCompactSupport ξ)
    (hs : tsupport ξ ⊆ Floer.openStrip) :
    ∃ v : StripW1p δ planes p,
      (v.val : ℝ × ℝ → V × V × V) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ := by
  let field := fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|) • StripSobolev.jet ξ z
  have hfield : Continuous field :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst.abs)).smul
      (StripSobolev.continuous_jet (hξ.of_le (by simp)))
  have hfieldc : HasCompactSupport field :=
    HasCompactSupport.smul_left (f := fun z : ℝ × ℝ ↦ Real.exp (δ * |z.1|))
      (hasCompactSupport_fullJet hc)
  have hm : MemLp field p (volume.restrict Floer.openStrip) :=
    hfield.memLp_of_hasCompactSupport hfieldc
  let raw := hm.toLp field
  have hreal : (raw : ℝ × ℝ → V × V × V)
      =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ := by
    filter_upwards [hm.coeFn_toLp,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with z hz hzin
    rw [hz]
    have hn : Floer.closedStrip ∈ 𝓝 z :=
      mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hzin)
        (fun _ hw ↦ Ioo_subset_Icc_self hw)
    simp only [field, stripJet, StripSobolev.jet_apply, fderivWithin_of_mem_nhds hn]
  have hplanes (s : ℝ) : ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s := by
    have h₀ : (s, (0 : ℝ)) ∉ tsupport ξ := fun h ↦ (hs h).1.false
    have h₁ : (s, (1 : ℝ)) ∉ tsupport ξ := fun h ↦ (hs h).2.false
    rw [image_eq_zero_of_notMem_tsupport h₀, image_eq_zero_of_notMem_tsupport h₁]
    exact ⟨(planes false s).zero_mem, (planes true s).zero_mem⟩
  exact ⟨⟨raw, Submodule.le_topologicalClosure _
    (Submodule.subset_span ⟨ξ, hξ.contDiffOn, hc, hplanes, hreal⟩)⟩, hreal⟩

/-- The actual variable first-order coefficient, including the zeroth-order term. -/
def crJetCoefficient (J S : V →L[ℝ] V) : V × V × V →L[ℝ] V :=
  S.comp (ContinuousLinearMap.fst ℝ V (V × V)) +
    (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V)) +
    J.comp ((ContinuousLinearMap.snd ℝ V V).comp
      (ContinuousLinearMap.snd ℝ V (V × V)))

/-- The coefficient reads the value, longitudinal, and transverse raw slots. -/
theorem crJetCoefficient_apply (J S : V →L[ℝ] V) (v : V × V × V) :
    crJetCoefficient J S v = S v.1 + v.2.1 + J v.2.2 := by
  simp [crJetCoefficient]

/-- The completed bounded variable operator on the literal V2 source. -/
def rawStripOperator (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (M : Lp (V × V × V →L[ℝ] V) ∞ (volume.restrict Floer.openStrip)) :
    StripW1p δ planes p →L[ℝ] StripLp (E := V) p :=
  (Lp.operatorMultiplication p M).comp (StripW1p δ planes p).subtypeL

/-- The actual completed variable operator acts on the actual raw jet almost everywhere. -/
theorem rawStripOperator_ae (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (M : Lp (V × V × V →L[ℝ] V) ∞ (volume.restrict Floer.openStrip))
    (v : StripW1p δ planes p) :
    rawStripOperator δ planes M v =ᵐ[volume.restrict Floer.openStrip]
      fun z ↦ M z (v.val z) := Lp.operatorMultiplication_ae M v.val

/-- The essential coefficient bound controls the actual operator norm. -/
theorem norm_rawStripOperator_le (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (M : Lp (V × V × V →L[ℝ] V) ∞ (volume.restrict Floer.openStrip)) :
    ‖rawStripOperator (p := p) δ planes M‖ ≤ ‖M‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M)
  exact fun v ↦ Lp.norm_operatorMultiplication_apply_le M v.val

/-- A bounded variable CR coefficient realizes all interior test values exactly
in the raw growing norm. The zeroth-order coefficient may be nonzero. -/
theorem rawStripOperator_interiorTest (δ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ V)
    (M : Lp (V × V × V →L[ℝ] V) ∞ (volume.restrict Floer.openStrip))
    {J S : ℝ × ℝ → V →L[ℝ] V}
    (hM : M =ᵐ[volume.restrict Floer.openStrip] fun z ↦ crJetCoefficient (J z) (S z))
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ ∞ ξ) (hc : HasCompactSupport ξ)
    (hs : tsupport ξ ⊆ Floer.openStrip) :
    ∃ v : StripW1p δ planes p,
      rawStripOperator δ planes M v =ᵐ[volume.restrict Floer.openStrip]
        fun z ↦ Real.exp (δ * |z.1|) •
          (fderiv ℝ ξ z (1, 0) + J z (fderiv ℝ ξ z (0, 1)) + S z (ξ z)) := by
  obtain ⟨v, hv⟩ := exists_stripW1p_interiorTest (p := p) δ planes hξ hc hs
  refine ⟨v, ?_⟩
  filter_upwards [rawStripOperator_ae δ planes M v, hv, hM,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hvz hMz hzΩ
  have hn : Floer.closedStrip ∈ 𝓝 z :=
    mem_of_superset ((isOpen_Ioo.preimage continuous_snd).mem_nhds hzΩ)
      (fun _ hw ↦ Ioo_subset_Icc_self hw)
  rw [hz, hvz, hMz]
  simp only [stripJet, map_smul, crJetCoefficient_apply, fderivWithin_of_mem_nhds hn]
  congr 1
  abel

end JainFirst.Native.Slice.Block.F3
