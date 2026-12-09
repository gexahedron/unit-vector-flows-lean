module

public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Floer.V4.PairExistence.ChordEndCoordinates
public import JainFirst.Floer.V4.PairExistence.ChordTailEnergy
public import JainFirst.Floer.V4.PairExistence.ChordTailReflection
public import JainFirst.Floer.V4.PairExistence.StripChordDecay
import all JainFirst.StripEndsc
import all JainFirst.StripEndEnergy
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import JainFirst.StripCompactnessEnergy

/-!
# Exponential geometric energy at the negative end of the selected graph strips

The exponent is chosen at the actual output chord. It applies to every solution
with that chord, with the start of the estimate allowed to depend on the strip.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Floer.V4

variable {V F : Type} [Fintype V] [Fintype F] (G : Graph V F)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "I₀" => sphereProductModel (Dart F)
local notation "E₀" => (Dart F → EuclideanSpace ℝ (Fin 2))
local notation "T" => Icc (0 : ℝ) 1
local notation "Tᵒ" => Ioo (0 : ℝ) 1
local notation "P" => roundGraphPairData G φ
local notation "C" => (fun X Y : Option V2.Label ↦
  HamiltonianChord (P X Y) (V2.decoratedLabels G X) (V2.decoratedLabels G Y))

private theorem stripNegativeTail_restrict_product (a : ℝ) :
    (volume : Measure (ℝ × ℝ)).restrict (Iic a ×ˢ T) =
      volume.restrict (Iio a ×ˢ Tᵒ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    restrict_Iio_eq_restrict_Iic, restrict_Ioo_eq_restrict_Icc]

/-- At any actual selected output chord, one positive exponent controls the
native geometric energy tail of every strip with that output. -/
theorem exists_roundGraphPairData_negativeTailEnergyDecay (X Y : Option V2.Label)
    (output : (C) X Y) :
    ∃ α > (0 : ℝ), ∀ (input : (C) X Y) (u : Strip (P X Y) input output),
      ∃ a : ℝ, a ≤ 0 ∧ ∀ s ≤ a,
        (∫ z in Iic s ×ˢ Tᵒ, stripDensity (P X Y) u.map z) ≤
          (∫ z in Iic a ×ˢ Tᵒ, stripDensity (P X Y) u.map z) * Real.exp (-α * (a - s)) := by
  let d := P X Y
  let form := sphereProductForm (Dart F)
  let hSymp := sphereProductForm_isSymplectic (Dart F)
  let J := (chordFlowStraightenedData d hSymp).complexStructure
  let n := Module.finrank ℝ (V5.braneModelSpace V F (V2.decoration X))
  let W := BoundaryCoordinates n
  let σ := stripEndSymplecticForm n
  obtain ⟨ψ, L₁, hx, hz, hdisj, hL₀, hL₁, hb₀, hb₁, hDarboux⟩ :=
    exists_roundGraphPairData_endDarbouxChart G φ X Y output
  have hzero : (0 : W) ∈ ψ.target := hz ▸ ψ.map_source hx
  obtain ⟨r, hr, hrψ⟩ := Metric.mem_nhds_iff.mp (ψ.open_target.mem_nhds hzero)
  let K := closedBall (0 : W) (r / 2)
  have hKψ : K ⊆ ψ.target := (closedBall_subset_ball (by linarith)).trans hrψ
  let A := chordEndChartStructure J ψ
  have hA : ContinuousOn A (T ×ˢ K) :=
    (continuousOn_chordEndChartStructure J ψ).mono (prod_mono (subset_univ _) hKψ)
  have hJpos t x (v : TangentSpace I₀ x) (hv : v ≠ 0) :
      0 < form.eval₂ x v (J.tangentEndomorphism (t, x) v) :=
    (chordFlowStraightenedData d hSymp).tame t x v hv
  obtain ⟨c, hc, hcoe⟩ := exists_uniform_tameFamily_coercive σ
    (isCompact_Icc.prod (isCompact_closedBall _ _)) hA
    (fun q hq v hv ↦ chordEndChartStructure_tame J ψ σ hDarboux hJpos q.1 (hKψ hq.2) v hv)
  obtain ⟨γ, hgap⟩ := exists_isStripSpectralGap
    (J₀ := boundaryStandardComplex n) norm_boundaryStandardComplex hdisj.symm
  have hγ : 0 < γ := hgap.1
  refine ⟨2 * (c * γ), mul_pos (by norm_num) (mul_pos hc hγ), ?_⟩
  intro input u
  let U := ψ.source ∩ ψ ⁻¹' ball (0 : W) (r / 2)
  have hU : IsOpen U :=
    ψ.contMDiffOn.continuousOn.isOpen_inter_preimage ψ.open_source isOpen_ball
  have hxU : output.val chordStart ∈ U := ⟨hx, hz ▸ by
    exact mem_ball_self (by positivity)⟩
  let u' := chordFlowStraightenedStrip hSymp u
  obtain ⟨a₀, ha₀, hnear⟩ := u'.exists_end_mapsTo_of_isOpen true isCompact_Icc hU (by
    intro t _
    change (chordFlowStraightenedChord hSymp output).val (chordParameter t) ∈ U
    rw [chordFlowStraightenedChord_apply]
    exact hxU)
  let a := -a₀
  have ha : a ≤ 0 := neg_nonpos.mpr ha₀
  let v := stripMap u'.map
  let Q := Iic a ×ˢ T
  let Qopen := Iio a ×ˢ Tᵒ
  let w := ψ ∘ v
  have hsub : Qopen ⊆ Q := prod_mono Iio_subset_Iic_self Ioo_subset_Icc_self
  have hQS : Q ⊆ closedStrip := fun _ hz ↦ hz.2
  have hmap : MapsTo v Q ψ.source := by
    intro z hz
    exact (hnear z.1 z.2 hz.2 hz.1).1
  have hwK : MapsTo w Q K := by
    intro z hz
    exact ball_subset_closedBall (hnear z.1 z.2 hz.2 hz.1).2
  have hsmooth : ContDiffOn ℝ ∞ w Q :=
    contMDiffOn_iff_contDiffOn.mp (ψ.contMDiffOn.comp (u'.smooth.mono hQS) hmap)
  have hw₀ (s : ℝ) (hs : s ≤ a) : w (s, 0) ∈ boundaryPlane n := by
    have hmem : (s, 0) ∈ Q := ⟨hs, left_mem_Icc.mpr zero_le_one⟩
    apply (hb₀ (hmap hmem)).mpr
    change u'.map (stripParameter s, chordParameter 0) ∈ _
    rw [show chordParameter 0 = chordStart from by ext; simp [chordParameter, projIcc]]
    exact u'.atLower _
  have hw₁ (s : ℝ) (hs : s ≤ a) : w (s, 1) ∈ L₁ := by
    have hmem : (s, 1) ∈ Q := ⟨hs, right_mem_Icc.mpr zero_le_one⟩
    apply (hb₁ (hmap hmem)).mpr
    change u'.map (stripParameter s, chordParameter 1) ∈ _
    rw [show chordParameter 1 = chordFinish from by ext; simp [chordParameter, projIcc]]
    exact u'.atUpper _
  let D := fderivWithin ℝ w Q
  have hD (z : ℝ × ℝ) (hz : z ∈ Qopen) (p : ℝ × ℝ) :
      D z p = mfderiv I₀ 𝓘(ℝ, W) ψ (v z) (mfderiv 𝓘(ℝ, ℝ × ℝ) I₀ v z p) := by
    have hnhds : Q ∈ 𝓝 z :=
      prod_mem_nhds (Iic_mem_nhds hz.1) (Icc_mem_nhds hz.2.1 hz.2.2)
    have hS : closedStrip ∈ 𝓝 z := mem_of_superset hnhds hQS
    have hd := (u'.smooth.mdifferentiableOn (by simp)).mdifferentiableAt hS
    have he := mfderiv_comp z (ψ.mdifferentiableAt (by simp) (hmap (hsub hz))) hd
    rw [mfderiv_eq_fderiv] at he
    change fderivWithin ℝ w Q z p = _
    rw [fderivWithin_of_mem_nhds hnhds]
    exact DFunLike.congr_fun he p
  have hCR : EqOn (fun z ↦ D z (1, 0)) (fun z ↦ -A (z.2, w z) (D z (0, 1))) Q := by
    have hCRopen : EqOn (fun z ↦ D z (1, 0)) (fun z ↦ -A (z.2, w z) (D z (0, 1))) Qopen := by
      intro z hz
      let ds : TangentSpace I₀ (v z) := mfderiv 𝓘(ℝ, ℝ × ℝ) I₀ v z (1, 0)
      let dt : TangentSpace I₀ (v z) := mfderiv 𝓘(ℝ, ℝ × ℝ) I₀ v z (0, 1)
      have hh := chordFlowStraightenedMap_equation hSymp.isNondegenerate u hz.2
      have he : (ds : E₀) = -(chordFlowPulledStructure d hSymp.isNondegenerate (v z) z.2 dt) :=
        eq_neg_of_add_eq_zero_left hh
      have hj : (J.tangentEndomorphism (z.2, v z) dt : E₀) =
          chordFlowPulledStructure d hSymp.isNondegenerate (v z) z.2 dt :=
        chordFlowPulledFamily_apply d hSymp.isNondegenerate z.2 (v z) dt
      have heq : (ds : E₀) = -(J.tangentEndomorphism (z.2, v z) dt : E₀) :=
        he.trans (congrArg (fun b : E₀ ↦ -b) hj).symm
      change D z (1, 0) = -A (z.2, ψ (v z)) (D z (0, 1))
      rw [hD z hz, hD z hz, chordEndChartStructure_mfderiv J ψ z.2 (hmap (hsub hz))]
      let L : TangentSpace I₀ (v z) →L[ℝ] W := mfderiv I₀ 𝓘(ℝ, W) ψ (v z)
      change L ds = -L (J.tangentEndomorphism (z.2, v z) dt)
      exact (congrArg (fun b : E₀ ↦ L b) heq).trans (map_neg L _)
    have hd : ContinuousOn D Q := hsmooth.continuousOn_fderivWithin
      ((uniqueDiffOn_Iic a).prod (uniqueDiffOn_Icc zero_lt_one)) (by simp)
    have hB := hA.comp (continuous_snd.continuousOn.prodMk hsmooth.continuousOn)
      (fun z hz ↦ ⟨hz.2, hwK hz⟩)
    have hclosure : Q ⊆ closure Qopen := by
      rw [show Qopen = Iio a ×ˢ Tᵒ from rfl, closure_prod_eq, closure_Iio,
        closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
    exact hCRopen.of_subset_closure (hd.clm_apply continuousOn_const)
      ((hB.clm_apply (hd.clm_apply continuousOn_const)).neg) hsub hclosure
  let e (z : ℝ × ℝ) := σ (D z (1, 0)) (D z (0, 1))
  have heq : EqOn e (stripDensity d u.map) Qopen := by
    intro z hz
    change σ (D z (1, 0)) (D z (0, 1)) = stripDensity d u.map z
    rw [hD z hz, hD z hz, ← hDarboux (v z) (hmap (hsub hz)) _ _]
    exact chordFlowStraightenedMap_density d hSymp u hz.2
  have hei : IntegrableOn e Q := by
    change Integrable e ((volume : Measure (ℝ × ℝ)).restrict (Iic a ×ˢ T))
    rw [stripNegativeTail_restrict_product]
    apply (u.finiteEnergy.mono_set (show Qopen ⊆ openStrip from fun _ hz ↦ hz.2)).congr
    exact (ae_restrict_mem (measurableSet_Iio.prod measurableSet_Ioo)).mono
      (fun _ hz ↦ (heq hz).symm)
  have hbound (z : ℝ × ℝ) (hz : z ∈ Q) : c * ‖D z (0, 1)‖ ^ 2 ≤ e z := by
    have h := hcoe (z.2, w z) ⟨hz.2, hwK hz⟩ (D z (0, 1))
    have hcz : D z (1, 0) = -A (z.2, w z) (D z (0, 1)) := hCR hz
    change _ ≤ σ (D z (1, 0)) (D z (0, 1))
    rw [hcz]
    refine h.trans_eq ?_
    rw [← σ.neg_eq (A (z.2, w z) _)]
    change -(σ.toBilinForm _ _) = σ.toBilinForm (-_) _
    exact (DFunLike.congr_fun (map_neg σ.toBilinForm _) _).symm
  have hdec := stripEnd_negativeAreaTail_le_exp_of_coercive hc norm_boundaryStandardComplex
    (fun v w ↦ stripEndSymplecticForm_eq_neg_inner v w) hgap hL₀ hL₁ (hsmooth.of_le (by simp))
    hw₀ hw₁ hei (fun _ _ ↦ rfl) hbound
  have htailEq (s : ℝ) (hs : s ≤ a) :
      (∫ z in Iic s ×ˢ T, e z) = ∫ z in Iic s ×ˢ Tᵒ, stripDensity d u.map z := by
    rw [stripNegativeTail_restrict_product]
    trans (∫ z in Iio s ×ˢ Tᵒ, stripDensity d u.map z)
    · exact setIntegral_congr_fun (measurableSet_Iio.prod measurableSet_Ioo)
        (fun z hz ↦ heq ⟨hz.1.trans_le hs, hz.2⟩)
    · rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
        restrict_Iio_eq_restrict_Iic]
  refine ⟨a, ha, fun s hs ↦ ?_⟩
  simpa only [htailEq s hs, htailEq a le_rfl] using hdec s hs

/-- One positive area exponent applies at every negative end on the same finite
selected chord bases. The estimate starts sufficiently far along the actual strip. -/
theorem exists_roundGraphPairData_uniform_negativeTailEnergyDecay :
    ∃ α > (0 : ℝ), ∀ (X Y : Option V2.Label) (input output : (C) X Y)
      (u : Strip (P X Y) input output),
      ∃ a : ℝ, a ≤ 0 ∧ ∀ s ≤ a,
        (∫ z in Iic s ×ˢ Tᵒ, stripDensity (P X Y) u.map z) ≤
          (∫ z in Iic a ×ˢ Tᵒ, stripDensity (P X Y) u.map z) * Real.exp (-α * (a - s)) := by
  classical
  choose α hα hdec using exists_roundGraphPairData_negativeTailEnergyDecay G φ
  let : ∀ X Y, Fintype ((C) X Y) := roundGraphPairGenerators G φ
  let Chords := Σ X : Option V2.Label, Σ Y : Option V2.Label, (C) X Y
  let : Fintype Chords := inferInstance
  let rates (g : Chords) := α g.1 g.2.1 g.2.2
  by_cases h : (Finset.univ : Finset Chords).Nonempty
  · let m := Finset.univ.inf' h rates
    have hm : 0 < m := (Finset.lt_inf'_iff h).2 fun g _ ↦ hα g.1 g.2.1 g.2.2
    refine ⟨m, hm, fun X Y input output u ↦ ?_⟩
    obtain ⟨a, ha, htail⟩ := hdec X Y output input u
    refine ⟨a, ha, fun s hs ↦ (htail s hs).trans ?_⟩
    have hmα : m ≤ α X Y output := Finset.inf'_le rates (Finset.mem_univ
      (⟨X, Y, output⟩ : Chords))
    have h₀ : 0 ≤ ∫ z in Iic a ×ˢ Tᵒ, stripDensity (P X Y) u.map z :=
      setIntegral_nonneg (measurableSet_Iic.prod measurableSet_Ioo)
        (fun _ hz ↦ u.density_nonneg hz.2)
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) h₀
    simpa only [neg_mul] using
      (neg_le_neg (mul_le_mul_of_nonneg_right hmα (sub_nonneg.mpr hs)))
  · refine ⟨1, one_pos, fun X Y input ↦ ?_⟩
    exact (h ⟨⟨X, Y, input⟩, Finset.mem_univ _⟩).elim

end JainFirst.Floer.V4
