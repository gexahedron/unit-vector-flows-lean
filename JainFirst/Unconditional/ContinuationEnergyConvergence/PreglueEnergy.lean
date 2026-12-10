module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.Preglue
public import JainFirst.Unconditional.ContinuationEnergyConvergence.EnergyQuadratic
public import JainFirst.Unconditional.ContinuationPreglueResidual.CoordinateJets
public import JainFirst.Unconditional.ContinuationPreglueResidual.EndJets
import all JainFirst.Floer.ContinuationCore
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Energy of the literal continuation preglues

The off-shell preglue is measured by the original tame quadratic form.
The original end-jet supplier gives first-jet decay in the retained chord
coordinates.  The original exact collar identifies the splice coefficient
with the autonomous endpoint coefficient.  Exact exterior formulas and
integrability of the original two solutions then give convergence to their
sum.  Neither preglue energy convergence nor a whole-strip class-area identity
is an input.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.Floer.V4
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
open JainFirst.Native.Slice.Block (stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Width" => Icc (0 : ℝ) 1
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {E H M V A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}

private theorem ofStripData_structure (P : StripData form) (z : Point) (x : M) :
    (ContinuationData.ofStripData P).complexStructure.tangentEndomorphism (z, x) =
      P.complexStructure.tangentEndomorphism (z.2, x) := by
  simp only [ContinuationData.ofStripData,
    ContMDiffAlmostComplexStructureFamily.tangentEndomorphism,
    ContMDiffAlmostComplexStructureFamily.comp_toEndomorphism_apply, ContMDiffMap.coeFn_mk]

/-- Exact source-translation germs transport the original tame density.
Only the coefficient at the two actual source points must agree. -/
theorem tameDensity_eq_of_translation_germ
    (D D' : ContinuationData form) (m n : C(Square, M)) (a : ℝ) (z : Point)
    (hn : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap n) (z + (a, 0)))
    (he : stripMap m =ᶠ[𝓝 z] fun q ↦ stripMap n (q + (a, 0)))
    (hJ : ∀ x : M, D.complexStructure.tangentEndomorphism (z, x) =
      D'.complexStructure.tangentEndomorphism (z + (a, 0), x)) :
    tameDensity D m z = tameDensity D' n (z + (a, 0)) := by
  have hdshift : HasMFDerivAt 𝓘(ℝ, Point) 𝓘(ℝ, Point)
      (fun q : Point ↦ q + (a, 0)) z (ContinuousLinearMap.id ℝ Point) :=
    ((hasFDerivAt_id z).add_const (a, 0)).hasMFDerivAt
  have hd : (mfderiv 𝓘(ℝ, Point) I (stripMap m) z : Point →L[ℝ] E) =
      mfderiv 𝓘(ℝ, Point) I (stripMap n) (z + (a, 0)) := by
    rw [he.mfderiv_eq (I := 𝓘(ℝ, Point)) (I' := I)]
    exact (hn.hasMFDerivAt.comp z hdshift).mfderiv.trans
      (ContinuousLinearMap.comp_id _)
  let eval (x : M) (v w : E) : ℝ := form.eval₂ x v w
  let J (x : M) : E →L[ℝ] E := D.complexStructure.tangentEndomorphism (z, x)
  let J' (x : M) : E →L[ℝ] E := D'.complexStructure.tangentEndomorphism (z + (a, 0), x)
  let dm : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap m) z
  let dn : Point →L[ℝ] E := mfderiv 𝓘(ℝ, Point) I (stripMap n) (z + (a, 0))
  have hD : dm = dn := hd
  change eval (stripMap m z) (dm (1, 0)) (J (stripMap m z) (dm (1, 0))) =
    eval (stripMap n (z + (a, 0))) (dn (1, 0))
      (J' (stripMap n (z + (a, 0))) (dn (1, 0)))
  rw [hD, he.eq_of_nhds]
  exact congrArg (fun T : E →L[ℝ] E ↦
    eval (stripMap n (z + (a, 0))) (dn (1, 0)) (T (dn (1, 0)))) (hJ _)

/-- The autonomous quadratic coefficient does not depend on the source
length coordinate; this is a property of the original endpoint datum. -/
theorem ambientTameBilinear_ofStripData_clock (i : M → A) (normalize : A → M)
    (s t r : ℝ) (x : A) :
    ambientTameBilinear (ContinuationData.ofStripData P) i normalize ((s, t), x) =
      ambientTameBilinear (ContinuationData.ofStripData P) i normalize ((r, t), x) := by
  simp only [ambientTameBilinear, continuationSpatialAmbientStructure, ofStripData_structure]

/-- On an exact autonomous window, the intrinsic tame density is the
original endpoint coefficient applied to the physical ambient velocity. -/
theorem tameDensity_eq_autonomousAmbient
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (normalize : A → M)
    {O : Set A} (hO : IsOpen O)
    (hNormalize : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize O)
    (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)
    (m : C(Square, M)) (z : Point)
    (hm : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap m) z)
    (hExact : ∀ x : M, K.complexStructure.tangentEndomorphism (z, x) =
      P.complexStructure.tangentEndomorphism (z.2, x)) :
    tameDensity K m z = ambientLongitudinalQuadratic i
      (fun p : ℝ × A ↦ ambientTameBilinear (ContinuationData.ofStripData P)
        i normalize ((0, p.1), p.2)) m z := by
  have hJ : K.complexStructure.tangentEndomorphism (z, stripMap m z) =
      (ContinuationData.ofStripData P).complexStructure.tangentEndomorphism (z, stripMap m z) :=
    (hExact _).trans (ofStripData_structure P z _).symm
  rw [tameDensity_eq_of_complexStructure K (ContinuationData.ofStripData P) m z hJ,
    tameDensity_eq_ambient (ContinuationData.ofStripData P) i normalize hO i.contMDiff
      hNormalize hImage hLeft m z hm]
  unfold ambientLongitudinalQuadratic
  rw [ambientTameBilinear_ofStripData_clock i normalize z.1 z.2 0]

private theorem autonomous_quadratic_continuousOn_chart
    [FiniteDimensional ℝ A]
    {γ : C(ChordInterval, M)} (C : ChordFlowCoordinates P L₀ L₁ γ V)
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A) (normalize : A → M)
    {O : Set A} (hO : IsOpen O)
    (hNormalize : ContMDiffOn 𝓘(ℝ, A) I ∞ normalize O)
    (hImage : range i ⊆ O) :
    ContinuousOn (fun p : ℝ × V ↦
      ambientTameBilinear (ContinuationData.ofStripData P) i normalize
        ((0, p.1), ambientChordTube i C p)) (univ ×ˢ C.chart.target) := by
  apply (continuousOn_ambientTameBilinear (ContinuationData.ofStripData P)
    i normalize hO i.contMDiff hNormalize).comp
  · exact (continuousOn_const.prodMk continuousOn_fst).prodMk
      (contDiffOn_ambientChordTube i C).continuousOn
  · intro p _
    exact ⟨mem_univ _, hImage (mem_range_self _)⟩

private theorem exponential_square_tendsto_zero {rate : ℝ} (hrate : 0 < rate) (B : ℝ) :
    Tendsto (fun R : ℝ ↦ B * (Real.exp (-(rate * (R / 2)))) ^ 2) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (hhalf.const_mul_atTop hrate)).pow 2 |>.const_mul B
  simpa only [Function.comp_apply, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero] using h

section Negative

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]
  {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper input x.val) (u : Strip P x y)

/-- The negative preglue's actual tame energy tends to the sum of the
two original component energies.  Its hypotheses are the original preglue,
end-rate supplier, embedding, and exact collar. -/
theorem negative_preglue_tame_energy_tendsto
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : NegativeBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : NegativeExactCollar K lower upper P L₀ L₁) :
    Tendsto (fun R : ℝ ↦ ∫ z in openStrip,
      tameDensity K (negativeBreakingPreglue C w u R) z) atTop
      (𝓝 (u.toContinuation.energy + w.energy)) := by
  let _ : Nonempty M := ⟨x.val chordStart⟩
  obtain ⟨O, hO, hiO, _, normalize, hNormalize, hLeft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Q : (ℝ × A) → A →L[ℝ] A →L[ℝ] ℝ := fun p ↦
    ambientTameBilinear (ContinuationData.ofStripData P) i normalize ((0, p.1), p.2)
  have hQ : ContinuousOn (fun p : ℝ × V ↦ Q (p.1, ambientChordTube i C p))
      (univ ×ˢ C.chart.target) :=
    autonomous_quadratic_continuousOn_chart C i normalize hO hNormalize hiO
  obtain ⟨rate, hrate, _, hw, hu⟩ := negative_matchedEndJets hRate hcol w u
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate hu
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hw
  have hu' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hu, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hw' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hw, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨B, hB, hbound⟩ := exists_negative_preglue_quadratic_exp C w u i Q hQ hgood
    hrate (add_pos hBu hBw) hu' hw'
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  apply integral_tendsto_of_moving_splice u.toContinuation.finiteEnergy w.finiteEnergy
    (fun R ↦ R) (fun _ ↦ 0) (fun R ↦ -(R / 2))
    (fun R ↦ B * (Real.exp (-(rate * (R / 2)))) ^ 2)
  · convert tendsto_atTop_add_const_right atTop (-1 : ℝ) hhalf using 1 <;>
      ext R <;> dsimp <;> ring
  · convert tendsto_atBot_add_const_right atTop (1 : ℝ)
      (tendsto_neg_atTop_atBot.comp hhalf) using 1 <;>
      ext R <;> dsimp <;> ring
  · exact exponential_square_tendsto_zero hrate B
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    exact (tameDensity_continuousOn K _ (hgood.at_length R hR).smooth).aestronglyMeasurable
      (isOpen_Ioo.preimage continuous_snd).measurableSet
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    intro z hz hleft
    have hAt := hgood.at_length R hR
    have hz' : z + (R, 0) ∈ openStrip := by simpa [openStrip] using hz
    have hgerm : stripMap (negativeBreakingPreglue C w u R) =ᶠ[𝓝 z]
        fun q ↦ stripMap u.map (q + (R, 0)) := by
      filter_upwards [stripClosed_mem_nhds hz,
        (isOpen_lt continuous_fst continuous_const).mem_nhds hleft] with q hq hql
      exact hAt.beyond q hq hql.le
    have hEq := tameDensity_eq_of_translation_germ K (ContinuationData.ofStripData P)
      (negativeBreakingPreglue C w u R) u.map R z
      ((u.smooth.contMDiffAt (stripClosed_mem_nhds hz')).mdifferentiableAt (by simp))
      hgerm (fun m ↦ ?_)
    · rw [hEq]
      exact (continuationDensity_eq_tameDensity (ContinuationData.ofStripData P)
        u.map _ (u.toContinuation.equation _ hz')).symm
    · have htime : (z + (R, 0)).2 = z.2 := by
        change z.2 + 0 = z.2
        exact add_zero _
      rw [ofStripData_structure, htime]
      exact hcol.coefficients.complexStructure z.1 (by
        change z.1 ≤ 0
        have hfour := hgood.four_le.trans hR
        linarith) z.2 m
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    intro z hz hright
    have hgerm : stripMap (negativeBreakingPreglue C w u R) =ᶠ[𝓝 z] stripMap w.map := by
      filter_upwards [stripClosed_mem_nhds hz,
        (isOpen_lt continuous_const continuous_fst).mem_nhds hright] with q hq hqr
      exact (hgood.at_length R hR).central q hq hqr.le
    simpa only [Prod.mk_zero_zero, add_zero] using
      (tameDensity_eq_of_germ K _ _ hgerm).trans
        (continuationDensity_eq_tameDensity K w.map z (w.equation z hz)).symm
  · filter_upwards [hbound, eventually_ge_atTop R₀] with R hboundR hR
    intro z hzW
    obtain ⟨hw, hz⟩ := mem_residualWindow_iff.mp hzW
    have hw' : |z.1 + R / 2| ≤ 1 := by simpa only [sub_neg_eq_add] using hw
    have hAt := hgood.at_length R hR
    have hexact : ∀ m : M, K.complexStructure.tangentEndomorphism (z, m) =
        P.complexStructure.tangentEndomorphism (z.2, m) := by
      intro m
      apply hAt.splice_exact.complexStructure z.1 _ z.2 m
      obtain ⟨hl, hu⟩ := abs_le.mp hw'
      exact ⟨by linarith, by linarith⟩
    rw [tameDensity_eq_autonomousAmbient i normalize hO hNormalize hiO hLeft _ z
      ((hAt.smooth.contMDiffAt (stripClosed_mem_nhds hz)).mdifferentiableAt (by simp)) hexact]
    exact hboundR z hz hw'

end Negative

section Positive

variable [FiniteDimensional ℝ E] [I.Boundaryless]
  [FiniteDimensional ℝ V] [FiniteDimensional ℝ A]
  {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  (C : ChordFlowCoordinates P L₀ L₁ x.val V)
  (w : ContinuationStrip K lower upper x.val output) (u : Strip P y x)

/-- Positive breaking has the same energy limit, with the original
continuation component fixed and the autonomous component translated by
the literal source shift `-R`. -/
theorem positive_preglue_tame_energy_tendsto
    (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
    {R₀ δ : ℝ} (hgood : PositiveBreakingPreglueAt C w u R₀)
    (hRate : EndpointRateSupplier P L₀ L₁ δ)
    (hcol : PositiveExactCollar K lower upper P L₀ L₁) :
    Tendsto (fun R : ℝ ↦ ∫ z in openStrip,
      tameDensity K (positiveBreakingPreglue C w u R) z) atTop
      (𝓝 (w.energy + u.toContinuation.energy)) := by
  let _ : Nonempty M := ⟨x.val chordStart⟩
  obtain ⟨O, hO, hiO, _, normalize, hNormalize, hLeft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  let Q : (ℝ × A) → A →L[ℝ] A →L[ℝ] ℝ := fun p ↦
    ambientTameBilinear (ContinuationData.ofStripData P) i normalize ((0, p.1), p.2)
  have hQ : ContinuousOn (fun p : ℝ × V ↦ Q (p.1, ambientChordTube i C p))
      (univ ×ˢ C.chart.target) :=
    autonomous_quadratic_continuousOn_chart C i normalize hO hNormalize hiO
  obtain ⟨rate, hrate, _, hw, hu⟩ := positive_matchedEndJets hRate hcol w u
  obtain ⟨Bw, hBw, hw⟩ := coordinate_endJets C i x.property.2.2.1 w hrate hw
  obtain ⟨Bu, hBu, hu⟩ := coordinate_endJets C i x.property.2.2.1 u.toContinuation hrate hu
  have hw' : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (-(rate * s)) := by
    filter_upwards [hw, eventually_ge_atTop (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bw * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonneg hsgn, neg_mul]
  have hu' : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            (Bu + Bw) * Real.exp (rate * s) := by
    filter_upwards [hu, eventually_le_atBot (0 : ℝ)] with s hs hsgn t ht
    obtain ⟨hsrc, hb⟩ := hs t ht
    refine ⟨hsrc, hb.trans ?_⟩
    calc
      Bu * Real.exp (-rate * |s|) ≤ (Bu + Bw) * Real.exp (-rate * |s|) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = _ := by simp only [abs_of_nonpos hsgn, neg_mul_neg]
  obtain ⟨B, hB, hbound⟩ := exists_positive_preglue_quadratic_exp C w u i Q hQ hgood
    hrate (add_pos hBu hBw) hw' hu'
  have hhalf : Tendsto (fun R : ℝ ↦ R / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  apply integral_tendsto_of_moving_splice w.finiteEnergy u.toContinuation.finiteEnergy
    (fun _ ↦ 0) (fun R ↦ -R) (fun R ↦ R / 2)
    (fun R ↦ B * (Real.exp (-(rate * (R / 2)))) ^ 2)
  · convert tendsto_atTop_add_const_right atTop (-1 : ℝ) hhalf using 1 <;>
      ext R <;> dsimp <;> ring
  · convert tendsto_atBot_add_const_right atTop (1 : ℝ)
      (tendsto_neg_atTop_atBot.comp hhalf) using 1 <;>
      ext R <;> dsimp <;> ring
  · exact exponential_square_tendsto_zero hrate B
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    exact (tameDensity_continuousOn K _ (hgood.at_length R hR).smooth).aestronglyMeasurable
      (isOpen_Ioo.preimage continuous_snd).measurableSet
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    intro z hz hleft
    have hgerm : stripMap (positiveBreakingPreglue C w u R) =ᶠ[𝓝 z] stripMap w.map := by
      filter_upwards [stripClosed_mem_nhds hz,
        (isOpen_lt continuous_fst continuous_const).mem_nhds hleft] with q hq hql
      exact (hgood.at_length R hR).central q hq hql.le
    simpa only [Prod.mk_zero_zero, add_zero] using (tameDensity_eq_of_germ K _ _ hgerm).trans
      (continuationDensity_eq_tameDensity K w.map z (w.equation z hz)).symm
  · filter_upwards [eventually_ge_atTop R₀] with R hR
    intro z hz hright
    have hAt := hgood.at_length R hR
    have hz' : z + (-R, 0) ∈ openStrip := by simpa [openStrip] using hz
    have hgerm : stripMap (positiveBreakingPreglue C w u R) =ᶠ[𝓝 z]
        fun q ↦ stripMap u.map (q + (-R, 0)) := by
      filter_upwards [stripClosed_mem_nhds hz,
        (isOpen_lt continuous_const continuous_fst).mem_nhds hright] with q hq hqr
      simpa only [sub_eq_add_neg, Prod.neg_mk, neg_zero] using hAt.beyond q hq hqr.le
    have hEq := tameDensity_eq_of_translation_germ K (ContinuationData.ofStripData P)
      (positiveBreakingPreglue C w u R) u.map (-R) z
      ((u.smooth.contMDiffAt (stripClosed_mem_nhds hz')).mdifferentiableAt (by simp))
      hgerm (fun m ↦ ?_)
    · rw [hEq]
      exact (continuationDensity_eq_tameDensity (ContinuationData.ofStripData P)
        u.map _ (u.toContinuation.equation _ hz')).symm
    · have htime : (z + (-R, 0)).2 = z.2 := by
        change z.2 + 0 = z.2
        exact add_zero _
      rw [ofStripData_structure, htime]
      exact hcol.coefficients.complexStructure z.1 (by
        change 1 ≤ z.1
        have hfour := hgood.four_le.trans hR
        linarith) z.2 m
  · filter_upwards [hbound, eventually_ge_atTop R₀] with R hboundR hR
    intro z hzW
    obtain ⟨hw, hz⟩ := mem_residualWindow_iff.mp hzW
    have hAt := hgood.at_length R hR
    have hexact : ∀ m : M, K.complexStructure.tangentEndomorphism (z, m) =
        P.complexStructure.tangentEndomorphism (z.2, m) := by
      intro m
      apply hAt.splice_exact.complexStructure z.1 _ z.2 m
      obtain ⟨hl, hu⟩ := abs_le.mp hw
      exact ⟨by linarith, by linarith⟩
    rw [tameDensity_eq_autonomousAmbient i normalize hO hNormalize hiO hLeft _ z
      ((hAt.smooth.contMDiffAt (stripClosed_mem_nhds hz)).mdifferentiableAt (by simp)) hexact]
    exact hboundR z hz hw

end Positive

end JainFirst.Unconditional.ContinuationEnergyConvergence
