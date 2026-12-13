module

public import JainFirst.Unconditional.MovingHomotopyLevels.Levels
public import JainFirst.Unconditional.MovingEndInverse.MovingFatou
import all JainFirst.Unconditional.ContinuationCentralEquationPassage.NativeLevelDensityBudget
import all JainFirst.Unconditional.ContinuationHomotopySmallEnergy.TranslatedReading
import TauCeti.Geometry.Manifold.DifferentialForm.Continuity

/-! On moving windows the Hamiltonians may differ at every finite length.
Read both densities using the actual longitudinal derivatives and the common
tame structure at each fixed transverse time. -/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ENNReal ContDiff Manifold Topology TauCeti

namespace JainFirst.Unconditional.MovingEndInverse

open Floer StripCompactness ContinuationEndWindowPassage Extraction.SmallEnergy
  ContinuationCentralEquationPassage ContinuationHomotopySmallEnergy
  ContinuationChordEnds MovingHomotopyLevels

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "R2" => (ℝ × ℝ)
local notation "IR" => 𝓘(ℝ, R2)

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {D : ℕ → ContinuationData form}
  {low : ℕ → ChordInterval → Set M} {U : Set M} {x y : ℕ → C(ChordInterval, M)}

private theorem tangent_density {D' : ContinuationData form} {v : R2 → M} {q : R2}
    (h : ContinuationEquationAt D' v q) :
    continuationLimitDensity D' v q =
      form.eval₂ (v q) (mfderiv IR I v q (1,0))
        (D'.complexStructure.tangentEndomorphism (q,v q) (mfderiv IR I v q (1,0))) := by
  have ht := eq_neg_of_add_eq_zero_left ((continuationEquationAt_iff _ _ _).mp h)
  rw [continuationLimitDensity_eq_native,ht,map_neg,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply,neg_neg]

private theorem shifted_density {D₀ D' : ContinuationData form} {l h : ChordInterval → Set M}
    {i o : C(ChordInterval,M)} (u : ContinuationStrip D₀ l h i o) (a : ℝ)
    {q : R2} (hq : q ∈ openStrip)
    (hJ : ∀ p, D₀.complexStructure.tangentEndomorphism (q+(a,0),p) =
      D'.complexStructure.tangentEndomorphism (q,p)) :
    let f := stripMap (compactStripShift a u.map)
    form.eval₂ (f q) (mfderiv IR I f q (1,0))
      (D'.complexStructure.tangentEndomorphism (q,f q) (mfderiv IR I f q (1,0))) =
      continuationDensity D₀ u.map (q+(a,0)) := by
  have ho : q+(a,0) ∈ openStrip := by
    change (q+(a,0)).2 ∈ Ioo (0:ℝ) 1
    rw [Prod.snd_add,add_zero]
    exact hq
  dsimp only
  rw [continuationDensity,u.timeDerivative_eq_complexStructure ho,hJ]
  let d (m : C(ChordInterval × ChordInterval,M)) (w : R2) : R2 →L[ℝ] E :=
    mfderiv IR I (stripMap m) w
  have hd : d (compactStripShift a u.map) q = d u.map (q+(a,0)) :=
    u.compactStripShift_mfderiv a q hq
  let G (p : M) (b : E) := form.eval₂ p b (D'.complexStructure.tangentEndomorphism (q,p) b)
  change G (stripMap (compactStripShift a u.map) q) (d (compactStripShift a u.map) q (1,0)) =
    G (stripMap u.map (q+(a,0))) (d u.map (q+(a,0)) (1,0))
  rw [hd,stripMap_compactStripShift_add]
  rfl

theorem moving_density [FiniteDimensional ℝ E]
    (u : ∀ n, ContinuationStrip (D n) (low n) (fun _ ↦ U) (x n) (y n))
    {K : Set M} {δ B : ℝ} {σ : ℕ → ℕ} {a : ℕ → ℝ}
    {D' : ContinuationData form} {L : ℝ → Set M} {Z : Finset R2} {v : R2 → M}
    (h : Profile u K δ B σ a D' L Z v)
    {q : R2} (hq : q ∈ openStrip \ (Z : Set R2))
    (hJ : ∀ᶠ n in atTop, ∀ p, (D (σ n)).complexStructure.tangentEndomorphism (q+(a n,0),p) =
      D'.complexStructure.tangentEndomorphism (q,p)) :
    Tendsto (fun n ↦ continuationDensity (D (σ n)) (u (σ n)).map (q+(a n,0))) atTop
      (𝓝 (continuationLimitDensity D' v q)) := by
  obtain ⟨_,_,hval,⟨hs,hj⟩,hE,_⟩ := h
  rw [tangent_density (hE q hq)]
  have hN : closedStrip ∈ 𝓝 q := Filter.mem_of_superset
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hq.1)
    (fun _ hz ↦ Ioo_subset_Icc_self hz)
  have hV : IsOpen ((Z : Set R2)ᶜ) :=
    Z.finite_toSet.isClosed.isOpen_compl
  have hqS : q ∈ closedStrip ∩ (Z : Set R2)ᶜ :=
    ⟨Ioo_subset_Icc_self hq.1,hq.2⟩
  have hfirst := real_fderivWithin_of_first_jets
    (D := closedStrip)
    (U := (closedStrip ∩ (Z : Set R2)ᶜ) ∩ v ⁻¹' (extChartAt I (v q)).source)
    (fun z hz ↦ uniqueDiffOn_closedStrip z hz.1.1) (hj (v q) 1)
  have hder := hfirst.tendsto_at ⟨hqS,mem_extChartAt_source (v q)⟩
  simp only [fderivWithin_of_mem_nhds hN] at hder
  let f := maps u σ a
  let J := D'.complexStructure.freezeSmooth q
  let R : TangentBundle I M → TangentBundle I M :=
    fun p ↦ TotalSpace.mk' E p.proj (J p.proj p.2)
  have hR : ContMDiff I.tangent I.tangent ∞ R :=
    (J.toEndomorphism.contMDiff.comp (contMDiff_proj (TangentSpace I))).clm_bundle_apply contMDiff_id
  have hv := hval.tendsto_at hqS
  have ha := tendsto_tangent_of_chart_derivatives (u := f) (x := q)
    (Eventually.of_forall fun n ↦
      (((u (σ n)).compactStripShift_smooth (a n)).contMDiffAt hN).mdifferentiableAt (by simp))
    ((hs.contMDiffAt (inter_mem hN (hV.mem_nhds hq.2))).mdifferentiableAt (by simp))
    hv hder (1,0)
  have hb := (hR.continuous.tendsto _).comp ha
  have ht := (form.isSmoothForm.of_le (by simp)).tendsto_apply hv
    (v := fun n ↦ ![mfderiv IR I (f n) q (1,0), J (f n q) (mfderiv IR I (f n) q (1,0))])
    (v₀ := ![mfderiv IR I v q (1,0),J (v q) (mfderiv IR I v q (1,0))])
    (fun j ↦ by fin_cases j; exact ha; exact hb)
  simp only [J,ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at ht
  rw [SmoothBundleForm.eval₂_apply]
  refine ht.congr' ?_
  filter_upwards [hJ] with n hn
  simpa only [SmoothBundleForm.eval₂_apply] using! shifted_density (D' := D') (u (σ n)) (a n) hq.1 hn

end JainFirst.Unconditional.MovingEndInverse
