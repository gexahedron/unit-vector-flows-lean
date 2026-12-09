module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativePairAcceptance
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeDecay
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialSectionChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialIndexParity
public import JainFirst.Unconditional.Polygon.Recover.HeightEndRate
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips

/-!
# Uniform weight facts for height-Hamiltonian pair families (Gate 2, v1.4)

Every input of `V4.exists_roundGraphRelative_pairRegularityAcceptance` except one is UNIFORM over
pair families with the selected height Hamiltonian that are round near their chords:
stationary regularity, Fredholm spatial section charts at every strip, the realized quotient chart
at a strip whose spatial linearization is onto, and (for the height pairs themselves) the end gaps
and chord decay. This file collects them at one weight, `HeightWeightFacts G φ δ`, valid for every
`δ` below one threshold (`exists_heightWeightFacts`). The selected weight `δ⋆` is chosen below
this threshold (`Spec/SelectedPair.lean`), so that pair regularity of a `J₀` height pair at `δ⋆`
reduces to surjectivity of the spatial linearization at its nonstationary strips
(`SpatialChartAt … (fun _ L ↦ Surjective L)`, `Spec/PairRegularity.lean`).

v1.4 adds four clauses, each the conclusion of a uniform V4 theorem at the single weight `δ`
(so that `δ⋆` lies below their thresholds too):
(e) the realized quotient chart in strong form (it is the restriction of the spatial section chart
to an open neighbourhood of the centre; `V4.exists_roundGraphRelativePair_uniform_realizedStripChart_of_centerRegular`);
(f) the boundary parity of the round principal operator
(`V4.exists_roundGraphRelativePair_uniform_spatialBoundaryParity`);
(g) invertible constant end models of the height chords
(`V4.exists_roundGraphHeight_uniform_normalizedEndModels`, needed for centre Fredholmness);
(h) the normalized end charts with `C¹` decay (`V4.exists_roundGraphRelativePair_uniform_normalizedEndC1`).
(e)–(h) give, at `δ⋆`, the index parity of the full-state derivative on the SAME realized strip chart
(unary orbit law).

v1.5 (gate2-recover) adds the end-rate clause (i) as the SEPARATE predicate `HeightEndRateFacts G φ δ`
(so that the positional structure of `HeightWeightFacts` is unchanged for its consumers): a rate
`γ > δ` such that every half-strip end of every height chord decays in `C¹` at every rate below `γ`
(`Recover.HeightHalfStripRate`, Robbin–Salamon Theorems A–B in the corner form of
`exists_common_halfStripC1_chart_atTop/atBot`); `exists_heightEndRateFacts` gives one threshold.
The weight selection (`Spec/SelectedPair.lean`) takes `δ⋆` below it too, which is what weighted
membership of recovered polygon coordinates needs (`δ⋆ < γ` on every end).

Also: chord decay acceptance is monotone in the weight (`chordDecayAcceptance_mono`);
`spatialChartAt_surjective_of_stripRegular` (a generic relative strip has an onto spatial chart at
every weight with the facts) and `pairRegularityAcceptance_of_spatialSurjective` (pair regularity of a
round height family from onto spatial charts at its nonstationary strips, its gaps and decay).
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.Polygon

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Monotonicity of chord decay in the weight -/

section Mono

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}

/-- Exponential asymptotics at a rate give them at every smaller rate. -/
theorem exponentialChordAsymptotics_mono {D : JainFirst.NativeInterface.PairData (form := form)} {L₀ L₁ : Set M}
    {input output : JainFirst.NativeInterface.Chord D L₀ L₁}
    {u : JainFirst.NativeInterface.Strip input output} {r rate : ℝ}
    (h : JainFirst.NativeInterface.ExponentialChordAsymptotics D u r) (hle : rate ≤ r) :
    JainFirst.NativeInterface.ExponentialChordAsymptotics D u rate := by
  intro out x₀ K hK hKsub hKchart k
  obtain ⟨C, R, hC, hR, hbd⟩ := h out x₀ K hK hKsub hKchart k
  refine ⟨C, R, hC, hR, fun s t ht hs ↦ ⟨(hbd s t ht hs).1, (hbd s t ht hs).2.trans ?_⟩⟩
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC
  nlinarith [abs_nonneg s]

/-- Chord decay acceptance at a weight gives it at every smaller positive weight (same gap). -/
theorem chordDecayAcceptance_mono {D : JainFirst.NativeInterface.PairData (form := form)} {L₀ L₁ : Set M}
    {input output : JainFirst.NativeInterface.Chord D L₀ L₁} {δ δ' gap : ℝ}
    (h : ChordDecayAcceptance D input output δ gap) (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    ChordDecayAcceptance D input output δ' gap := by
  obtain ⟨⟨_, hgap⟩, hdec⟩ := h
  refine ⟨⟨hδ', hle.trans_lt hgap⟩, fun rate _ hhi u ↦ ?_⟩
  have hlo : δ < max rate ((δ + gap) / 2) :=
    lt_max_of_lt_right (by linarith)
  have hhi' : max rate ((δ + gap) / 2) < gap := max_lt hhi (by linarith)
  exact exponentialChordAsymptotics_mono (hdec _ hlo hhi' u) (le_max_left _ _)

end Mono

/-! ### The uniform facts at one weight -/

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "Label" => Option V2.Label
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The real locus `ℝ^r ⊂ ℂ^r` (node `cap-degree`: the Lagrangian plane of the standard base pair). -/
@[expose] def standardBaseReal (r : ℕ) : Submodule ℝ (Fin r → ℂ) :=
  LinearMap.range (ContinuousLinearMap.piMap fun _ : Fin r ↦ Complex.ofRealCLM).toLinearMap

/-- **The constant operator of the standard base pair** `(i ℝ^r, ℝ^r)` at weight `ν` (node `cap-degree`, Seidel
§11g (11.21) with `α = -π/2`): lower plane `i ℝ^r`, upper plane `ℝ^r`, structure multiplication by `i`. -/
abbrev standardBaseOperator (r : ℕ) (ν : ℝ) :=
  stripConstantPrincipal (AlmostComplexStructure.ofComplexModule (Fin r → ℂ)).toLinearMap.toContinuousLinearMap ν
    (fun b _ ↦ if b then standardBaseReal r else
      (standardBaseReal r).map (AlmostComplexStructure.ofComplexModule (Fin r → ℂ)).toLinearMap) 4

/-- The standard area form `Σ_j (Re x_j Im y_j - Im x_j Re y_j)` on `ℂ^r` (node `cap-degree`). -/
@[expose] def standardBaseBilin (r : ℕ) : LinearMap.BilinForm ℝ (Fin r → ℂ) :=
  LinearMap.mk₂ ℝ (fun x y ↦ ∑ j, ((x j).re * (y j).im - (x j).im * (y j).re))
    (fun x x' y ↦ by simp only [Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]; congr 1; ext j; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, smul_eq_mul, Finset.mul_sum]; congr 1; ext j; ring)
    (fun x y y' ↦ by simp only [Pi.add_apply, Complex.add_re, Complex.add_im, ← Finset.sum_add_distrib]; congr 1; ext j; ring)
    (fun c x y ↦ by simp only [Pi.smul_apply, Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, smul_eq_mul, Finset.mul_sum]; congr 1; ext j; ring)

theorem standardBaseBilin_apply (r : ℕ) (x y : Fin r → ℂ) :
    standardBaseBilin r x y = ∑ j, ((x j).re * (y j).im - (x j).im * (y j).re) := rfl

theorem standardBaseBilin_pos (r : ℕ) (x : Fin r → ℂ) (hx : x ≠ 0) :
    0 < standardBaseBilin r x (AlmostComplexStructure.ofComplexModule (Fin r → ℂ) x) := by
  rw [standardBaseBilin_apply]
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hx
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · simp only [AlmostComplexStructure.ofComplexModule_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    nlinarith [sq_nonneg (x i).re, sq_nonneg (x i).im]
  · simp only [AlmostComplexStructure.ofComplexModule_apply, Pi.smul_apply, smul_eq_mul, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im]
    have : 0 < (x j).re ^ 2 + (x j).im ^ 2 := by
      rcases ne_or_eq (x j).re 0 with h | h
      · positivity
      · have him : (x j).im ≠ 0 := fun h' ↦ hj (Complex.ext (by simpa using h) (by simpa using h'))
        positivity
    nlinarith

/-- The standard symplectic form of `ℂ^r`, tamed by multiplication by `i`. -/
@[expose] def standardBaseForm (r : ℕ) : SymplecticForm (Fin r → ℂ) :=
  SymplecticForm.ofTames (standardBaseBilin r)
    (fun x ↦ by rw [standardBaseBilin_apply]; exact Finset.sum_eq_zero fun j _ ↦ by ring)
    (standardBaseBilin_pos r)

theorem standardBaseForm_apply (r : ℕ) (x y : Fin r → ℂ) : standardBaseForm r x y = standardBaseBilin r x y :=
  SymplecticForm.ofTames_apply _ _ x y

/-- **The standard base pair is invertible at all small weights of either sign**
(`exists_smallWeight_stripConstantPrincipal_isInvertible` for the standard compatible structure of `ℂ^r`; the image of
the real locus under `i` is Lagrangian by invariance and meets it trivially by tameness). -/
theorem exists_smallWeight_standardBaseOperator_isInvertible (r : ℕ) :
    ∃ ε > (0 : ℝ), ∀ ν : ℝ, |ν| < ε → (standardBaseOperator r ν).IsInvertible := by
  let J := AlmostComplexStructure.ofComplexModule (Fin r → ℂ)
  let Ω := standardBaseForm r
  have hJ (x : Fin r → ℂ) (j : Fin r) : (J x j).re = -(x j).im ∧ (J x j).im = (x j).re := by
    simp [J, AlmostComplexStructure.ofComplexModule_apply, Complex.mul_re, Complex.mul_im]
  have hinv : Ω.Invariant J := (SymplecticForm.invariant_iff Ω J).mpr fun x y ↦ by
    rw [standardBaseForm_apply, standardBaseForm_apply, standardBaseBilin_apply, standardBaseBilin_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hJ x j).1, (hJ x j).2, (hJ y j).1, (hJ y j).2]
    ring
  have hc : Ω.Compatible J := SymplecticForm.Compatible.of_tames hinv (SymplecticForm.tames_ofTames _ _)
  let Lr : (Fin r → ℝ) →L[ℝ] (Fin r → ℂ) := ContinuousLinearMap.piMap fun _ ↦ Complex.ofRealCLM
  have hinjL : Function.Injective Lr := Function.Injective.piMap fun _ ↦ Complex.ofReal_injective
  have hΛ : Ω.IsLagrangian (standardBaseReal r) := by
    have hi : Ω.IsIsotropic (standardBaseReal r) := by
      rw [SymplecticForm.isIsotropic_iff]
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      rw [standardBaseForm_apply, standardBaseBilin_apply]
      exact Finset.sum_eq_zero fun j _ ↦ by simp
    refine hi.isLagrangian_of_finrank ?_
    change 2 * Module.finrank ℝ (LinearMap.range Lr.toLinearMap) = _
    rw [LinearMap.finrank_range_of_inj hinjL]
    simp [Module.finrank_pi_fintype, Nat.mul_comm]
  have hJΛ : Ω.IsLagrangian ((standardBaseReal r).map J.toLinearMap) := by
    have hi : Ω.IsIsotropic ((standardBaseReal r).map J.toLinearMap) := by
      rw [SymplecticForm.isIsotropic_iff]
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [(SymplecticForm.invariant_iff Ω J).mp hinv x y]
      exact SymplecticForm.isIsotropic_iff.mp hΛ.isIsotropic x hx y hy
    refine hi.isLagrangian_of_finrank ?_
    rw [← (Submodule.equivMapOfInjective J.toLinearMap J.injective (standardBaseReal r)).finrank_eq]
    exact hΛ.two_mul_finrank
  have hdisj : Disjoint ((standardBaseReal r).map J.toLinearMap) (standardBaseReal r) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨y, hy, rfl⟩ hJy
    by_contra hne
    have hy0 : y ≠ 0 := fun h ↦ hne (by rw [h]; exact J.apply_zero)
    have hpos := hc.tames y hy0
    rw [SymplecticForm.isIsotropic_iff.mp hΛ.isIsotropic y hy (J y) hJy] at hpos
    exact lt_irrefl _ hpos
  exact Native.Slice.Block.exists_smallWeight_stripConstantPrincipal_isInvertible hc hJΛ hΛ hdisj

/-- **A spatial Fredholm chart at the strip `u`** of the family `pair`, at weight `δ`, whose
linearization satisfies `Q`: exactly the chart data consumed by
`V4.exists_roundGraphRelativePair_uniform_realizedStripChart_of_centerRegular` (product transport
with certified tails, the spatial jet background, a spatial strip tube centred at `u`, smooth
principal and zeroth-order coefficients, the realized full-state section, Fredholm linearization).
With `Q := fun _ L ↦ Surjective L` this is the regularity input at a nonstationary strip; with
`Q := fun _ _ ↦ True` it holds at every strip (`HeightWeightFacts`, clause (b)). -/
@[expose] def SpatialChartAt (pair : Label → Label → StripData (I := Iₛ) σ) (X Y : Label)
    {input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)}
    (u : Strip (pair X Y) input output) (δ : ℝ)
    (Q : ∀ planes : Bool → ℝ → Submodule ℝ Fibre,
      (StripW1p δ planes 4 →L[ℝ] StripLp (E := Fibre) 4) → Prop) : Prop :=
  ∃ T : StripProductTransport
      (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)),
    (∀ d, SphereStripCertifiedTails
      (stripSphereCoordinate
        (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d)
      (T.coords d).matrix) ∧
    ∃ b : Point →ᵇ Jets,
      (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z) ∧
      ∃ (S : SpatialStripTube Iₛ (M := P) δ
          (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
        (U : Set Jets) (hU : IsOpen U)
        (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
          (pair X Y).complexStructure) (U ×ˢ ball (0 : Fibre) S.radius))
        (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ
          (HeightGraphStripMap.ofStrip G X Y u) (pair X Y).complexStructure)
          (U ×ˢ ball (0 : Fibre) S.radius)),
        b ∈ boundedCompositionDomain U ∧
        S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T ∧
        S.map 0 = u.map ∧
        (S.spatialSectionChart b U hU _ _ hG hF (pair X Y) input output).SectionRealized
          (pair X Y) input output (B X) (B Y) ∧
        (S.spatialLinearization b U hU _ _ hG hF).IsFredholm ∧
        Q (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T)
          (S.spatialLinearization b U hU _ _ hG hF)

/-- **The uniform facts at the weight `δ`.**
(a) stationary regularity for every round height-Hamiltonian family;
(b) a spatial Fredholm chart at every strip of every such family;
(c) a realized native quotient chart at every nonstationary strip with an onto spatial chart;
(e) (v1.4) the same in strong form: the realized chart is the restriction of the spatial section
chart to an open neighbourhood `N` of the centre `0`;
(f) (v1.4) the parity of the round principal operator of every certified transport is the chord
degree difference;
(g) (v1.4) invertible constant end models of every height chord at `δ`, and (node `cap-degree`,
appended last so that the earlier components keep their positions) invertible on an interval
`|ν| < ε` with `δ < ε` (the interval of `exists_roundGraphHeight_uniform_normalizedEndModels`, needed
by Floer's strip index theorem `exists_index_stripEuclidean_of_movingBoundary`);
(h) (v1.4) normalized end charts with `C¹` decay, and invertible end models at `δ`, for every round
height family;
(d) end gaps, spectral realizations and chord decay of the height pairs `pair₀` at `δ`;
(j) (node `cap-degree`, appended last) the standard base pair `standardBaseOperator (card (Dart E))` is invertible on
an interval `|ν| < ε` with `δ < ε` (input of Floer's strip index theorem at the base end of Seidel's proof of
Lemma 11.11). -/
@[expose] def HeightWeightFacts (δ : ℝ) : Prop :=
  (∀ (pair : Label → Label → StripData (I := Iₛ) σ),
    (∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian) →
    RoundGraphChordGraphNeighborhoods G pair →
    ∀ (X Y : Label) (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output), ¬ u.Nonstationary →
      ∃ c : StripSectionChart (pair X Y) input output 4 δ,
        c.SectionRealized (pair X Y) input output (B X) (B Y) ∧
        ∃ b ∈ c.core, c.map b = u.map ∧ c.sectionMap b = 0 ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
          (fderiv ℝ c.sectionMap b).IsFredholm ∧
          Surjective (fderiv ℝ c.sectionMap b) ∧ (fderiv ℝ c.sectionMap b).index = 0) ∧
  (∀ (pair : Label → Label → StripData (I := Iₛ) σ),
    (∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian) →
    RoundGraphChordGraphNeighborhoods G pair →
    ∀ (X Y : Label) (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output),
      SpatialChartAt G φ pair X Y u δ (fun _ _ ↦ True)) ∧
  (∀ (pair : Label → Label → StripData (I := Iₛ) σ),
    (∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian) →
    RoundGraphChordGraphNeighborhoods G pair →
    ∀ (X Y : Label) (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (hu : u.Nonstationary),
      SpatialChartAt G φ pair X Y u δ (fun _ D₀ ↦ Surjective D₀) →
      ∃ C : StripChart (pair X Y) input output 4 δ,
        C.Realized (pair X Y) input output (B X) (B Y) ∧
        stripPoint (pair X Y) input output ⟨u, hu⟩ ∈ C.quotientChart.target) ∧
  (∀ (pair : Label → Label → StripData (I := Iₛ) σ),
    (∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian) →
    RoundGraphChordGraphNeighborhoods G pair →
    ∀ (X Y : Label) (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (hu : u.Nonstationary)
      (T : StripProductTransport
        (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))),
      (∀ d, SphereStripCertifiedTails
        (stripSphereCoordinate
          (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d)
        (T.coords d).matrix) →
      ∀ (S : SpatialStripTube Iₛ (M := P) δ
          (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T)),
        S.compactTube = roundGraphSpatialCompactTube G φ (HeightGraphStripMap.ofStrip G X Y u) T →
        S.map 0 = u.map →
        ∀ (b : Point →ᵇ Jets),
          (∀ z ∈ closedStrip,
            b z = roundGraphSpatialJetAt G φ (HeightGraphStripMap.ofStrip G X Y u) T z) →
          ∀ (U : Set Jets) (hU : IsOpen U)
            (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ (HeightGraphStripMap.ofStrip G X Y u)
              (pair X Y).complexStructure) (U ×ˢ ball (0 : Fibre) S.radius))
            (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ
              (HeightGraphStripMap.ofStrip G X Y u) (pair X Y).complexStructure)
              (U ×ˢ ball (0 : Fibre) S.radius)),
            b ∈ boundedCompositionDomain U →
            (S.spatialSectionChart b U hU _ _ hG hF (pair X Y) input output).SectionRealized
              (pair X Y) input output (B X) (B Y) →
            (S.spatialLinearization b U hU _ _ hG hF).IsFredholm →
            Surjective (S.spatialLinearization b U hU _ _ hG hF) →
            ∃ N : Set (StripW1p δ
                (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T) 4),
              IsOpen N ∧ 0 ∈ N ∧ N ⊆ S.region ∧
              ∃ C : StripChart (pair X Y) input output 4 δ,
                C.toStripSectionChart =
                  (S.spatialSectionChart b U hU _ _ hG hF (pair X Y) input output).restrict N ∧
                C.Realized (pair X Y) input output (B X) (B Y) ∧
                stripPoint (pair X Y) input output ⟨u, hu⟩ ∈ C.quotientChart.target) ∧
  (∀ (pair : Label → Label → StripData (I := Iₛ) σ)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian),
    RoundGraphChordGraphNeighborhoods G pair →
    ∀ (X Y : Label) (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output)
      (T : StripProductTransport
        (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))),
      (∀ d, SphereStripCertifiedTails
        (stripSphereCoordinate
          (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d)
        (T.coords d).matrix) →
      (stripConstantPrincipal (StripProductTransport.modelStructure
          (u := heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))) δ
        (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T) 4).IsFredholm →
      ((stripConstantPrincipal (StripProductTransport.modelStructure
          (u := heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))) δ
        (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T) 4).index : ZMod 2) =
        roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y) input -
        roundGraphRelativeChordGeometricDegree G φ X Y (pair X Y) (hH X Y) output) ∧
  (∀ (X Y : Label) (g : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)),
    ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
      (hx : g.val chordStart ∈ ψ.source) (c : StripTransverseModel Fibre),
      ψ (g.val chordStart) = 0 ∧
      partialChartFrame ψ (g.val chordStart) hx = tangentSpaceCastModel Iₛ (g.val chordStart) ∧
      ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane ∧
      ψ.toOpenPartialHomeomorph.IsImage (chordFlow (pair₀ X Y) 0 1 ⁻¹' L Y) c.upperPlane ∧
      (potentialProductStructure D).chartPushforward ψ.toOpenPartialHomeomorph 0 = c.principal 0 ∧
      (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible ∧
      ∃ ε > δ, ∀ ν : ℝ, |ν| < ε →
        (stripConstantPrincipal (c.principal 0) ν c.planes 4).IsInvertible) ∧
  (∀ (pair : Label → Label → StripData (I := Iₛ) σ),
    (∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian) →
    RoundGraphChordGraphNeighborhoods G pair →
    ∃ γ > (0 : ℝ), ∀ (X Y : Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (positive : Bool),
      ∃ (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, Fibre) P Fibre ∞)
        (_ : (if positive then input else output).val chordStart ∈ ψ.source)
        (c : StripTransverseModel Fibre),
        ψ ((if positive then input else output).val chordStart) = 0 ∧
        (∀ t, heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)
          (ite (positive = true) chordFinish chordStart, t) =
            (if positive then input else output).val chordStart) ∧
        ψ.toOpenPartialHomeomorph.IsImage (L X) c.lowerPlane ∧
        ψ.toOpenPartialHomeomorph.IsImage (chordFlow (pair₀ X Y) 0 1 ⁻¹' L Y) c.upperPlane ∧
        (potentialProductStructure D).chartPushforward ψ.toOpenPartialHomeomorph 0 =
          c.principal 0 ∧
        (stripConstantPrincipal (c.principal 0) δ c.planes 4).IsInvertible ∧
        ∀ κ : ℝ, 0 < κ → κ < γ → ∃ C > (0 : ℝ),
          ∀ᶠ s in ite (positive = true) (atTop : Filter ℝ) atBot, ∀ t ∈ Icc (0 : ℝ) 1,
            stripMap (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u))
                (s, t) ∈ ψ.source ∧
              ‖ψ (stripMap (heightGraphStripStraightenedMap G X Y φ
                (HeightGraphStripMap.ofStrip G X Y u)) (s, t))‖ +
              ‖fderivWithin ℝ (ψ ∘ stripMap (heightGraphStripStraightenedMap G X Y φ
                (HeightGraphStripMap.ofStrip G X Y u))) closedStrip (s, t)‖ ≤
                C * Real.exp (-κ * |s|)) ∧
  (∃ gap : ∀ X Y : Label, HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y) → ℝ,
    (∀ X Y (g : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)),
      NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
      EndSpectralRealization (pair₀ X Y) (B X) (B Y) (chordFlow (pair₀ X Y) 0) g (gap X Y g)) ∧
    ∀ X Y (input output : HamiltonianChord (I := Iₛ) (pair₀ X Y) (L X) (L Y)),
      ChordDecayAcceptance (pair₀ X Y) input output δ (min (gap X Y input) (gap X Y output))) ∧
  ∃ ε > δ, ∀ ν : ℝ, |ν| < ε → (standardBaseOperator (Fintype.card D) ν).IsInvertible

/-- **One threshold for all uniform facts.** -/
theorem exists_heightWeightFacts :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε → HeightWeightFacts G φ δ := by
  obtain ⟨εS, hεS, hStat⟩ := exists_roundGraphRelativePair_uniform_stationaryRegularity G φ
  obtain ⟨εF, hεF, hFred⟩ := exists_roundGraphRelativePair_uniform_fredholm_spatialSectionCharts G φ
  obtain ⟨γQ, hγQ, hQuot⟩ :=
    exists_roundGraphRelativePair_uniform_realizedStripChart_of_centerRegular G φ
  obtain ⟨δ₀, hδ₀, gap, hGap, hDecay⟩ :=
    exists_roundGraphRelativePair_chordDecayAcceptance G φ (pair := pair₀) (fun _ _ ↦ rfl)
      (roundGraphHeight_chordGraphNeighborhoods G φ)
  obtain ⟨εB, hεB, hParity⟩ := exists_roundGraphRelativePair_uniform_spatialBoundaryParity G φ
  obtain ⟨εE, hεE, hModel⟩ := exists_roundGraphHeight_uniform_normalizedEndModels G φ
  obtain ⟨εC, hεC, hEnd⟩ := exists_roundGraphRelativePair_uniform_normalizedEndC1 G φ
  obtain ⟨εD, hεD, hStd⟩ := exists_smallWeight_standardBaseOperator_isInvertible (Fintype.card D)
  refine ⟨min εS (min εF (min γQ (min δ₀ (min εB (min εE (min εC εD)))))),
    lt_min hεS (lt_min hεF (lt_min hγQ (lt_min hδ₀ (lt_min hεB (lt_min hεE (lt_min hεC hεD)))))),
    fun δ hδ hδε ↦ ?_⟩
  simp only [lt_min_iff] at hδε
  obtain ⟨hδS, hδF, hδQ, hδ₀', hδB, hδE, hδC, hδD⟩ := hδε
  have habs (ε : ℝ) (h : δ < ε) : |δ| < ε := by rwa [abs_of_pos hδ]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, εD, hδD, hStd⟩
  · exact fun pair hH hRound X Y input output u hu ↦
      hStat pair hH hRound X Y input output u hu δ hδ hδS
  · intro pair hH hRound X Y input output u
    obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, _, hReal, _, hFr⟩ :=
      hFred pair hH hRound X Y input output u δ hδ hδF
    exact ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr, trivial⟩
  · intro pair hH hRound X Y input output u hu hChart
    obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr, hSurj⟩ := hChart
    obtain ⟨_, _, _, _, C, _, hC, hTarget⟩ := hQuot pair hH hRound X Y input output u hu T hCert
      δ hδ hδQ S hTube hMap b hJet U hU hG hF hBg hReal hFr hSurj
    exact ⟨C, hC, hTarget⟩
  · intro pair hH hRound X Y input output u hu T hCert S hTube hMap b hJet U hU hG hF hBg hReal
      hFr hSurj
    exact hQuot pair hH hRound X Y input output u hu T hCert δ hδ hδQ S hTube hMap b hJet U hU
      hG hF hBg hReal hFr hSurj
  · intro pair hH hRound X Y input output u T hCert hFr
    exact hParity pair hH hRound X Y input output u T hCert δ hδ.le hδB hFr
  · intro X Y g
    obtain ⟨ψ, hx, c, h₀, hFrame, hLower, hUpper, hJ, hInv⟩ := hModel X Y g
    exact ⟨ψ, hx, c, h₀, hFrame, hLower, hUpper, hJ, hInv δ (habs εE hδE), εE, hδE, hInv⟩
  · intro pair hH hRound
    obtain ⟨γ, hγ, hRef⟩ := hEnd pair hH hRound
    refine ⟨γ, hγ, fun X Y input output u positive ↦ ?_⟩
    obtain ⟨ψ, hx, c, h₀, hw, hLower, hUpper, hJ, hInv, hDecay⟩ :=
      hRef X Y input output u positive
    exact ⟨ψ, hx, c, h₀, hw, hLower, hUpper, hJ, hInv δ (habs εC hδC), hDecay⟩
  · have hle : δ ≤ δ₀ := hδ₀'.le
    refine ⟨gap, fun X Y g ↦ ⟨⟨hδ, hle.trans_lt (hGap X Y g).1.2⟩, (hGap X Y g).2⟩,
      fun X Y i o ↦ chordDecayAcceptance_mono (hDecay X Y i o) hδ hle⟩

/-! ### (v1.5) The end-rate clause -/

/-- **(i) (v1.5) A half-strip decay rate above the weight for every height chord**: some `γ > δ`
such that every half-strip end of every height chord (input and output ends) satisfies the `C¹`
bound `C e^{-κ|s|}` for every `κ < γ` (`Recover.HeightHalfStripRate`). Kept as a separate predicate
so that the clauses of `HeightWeightFacts` keep their positions. -/
@[expose] def HeightEndRateFacts (δ : ℝ) : Prop :=
  ∃ γ : ℝ, δ < γ ∧ Recover.HeightHalfStripRate G φ γ

/-- **One threshold for the end-rate clause.** -/
theorem exists_heightEndRateFacts :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, δ < ε → HeightEndRateFacts G φ δ := by
  obtain ⟨γ, hγ, h⟩ := Recover.exists_heightHalfStripRate G φ
  exact ⟨γ, hγ, fun δ hδ ↦ ⟨γ, hδ, h⟩⟩

/-! ### Consequences used by the selected data -/

/-- **A generic relative strip has an onto spatial chart**: for the relative Hilbert family at a
parameter `a` (round near its chords), a strip regularity witness at the weight `δ` (from
`V4.exists_roundGraphRelative_genericStripData`) makes the linearization of the uniform Fredholm
chart (clause (b)) onto. -/
theorem spatialChartAt_surjective_of_stripRegular {δ : ℝ} (hδ : 0 < δ)
    (hW : HeightWeightFacts G φ δ) {collars : Label → Label → Set P}
    (family : ∀ X Y, RoundGraphRelativeHilbertPair G φ X Y (collars X Y)) (a : HilbertParameters)
    (hRound : RoundGraphChordGraphNeighborhoods G (fun X Y ↦ (family X Y).data a))
    {X Y : Label} {input output : HamiltonianChord ((family X Y).data a) (L X) (L Y)}
    {u : Strip ((family X Y).data a) input output}
    (r : RoundGraphRelativeStripRegular G φ (family X Y) a u δ) :
    SpatialChartAt G φ (fun X Y ↦ (family X Y).data a) X Y u δ (fun _ D₀ ↦ Surjective D₀) := by
  obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr, -⟩ :=
    hW.2.1 (fun X Y ↦ (family X Y).data a) (fun X Y ↦ (family X Y).sameHamiltonian a) hRound
      X Y input output u
  have hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace (sphereProductModel (Dart E))
        (stripMap (S.map 0) (s, if side then 1 else 0))),
      S.frame 0 (s, if side then 1 else 0) x ∈
          roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T side s ↔
        (B (if side then Y else X)).TangentAt
          (stripMap (S.map 0) (s, if side then 1 else 0)) x := by
    rcases hReal with ⟨_, _, _, _, _, _, _, _, _, _, hLower, hUpper, _, _, _⟩
    intro side s x
    cases side
    · exact hLower 0 S.zero_mem_core s x
    · exact hUpper 0 S.zero_mem_core s x
  have hOnto := r.centered_derivative_onto G φ T S hδ.le hTube hMap hTrace b hJet U hU hG hF hBg
  refine ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFr, ?_⟩
  rw [← (S.spatialSection_hasFDerivAt_zero b U hU _ _ hG hF hBg).fderiv]
  exact hOnto

/-- **Pair regularity of a round height family** at a weight with the uniform facts, from its
gaps and decay and an onto spatial chart at every nonstationary strip. -/
theorem pairRegularityAcceptance_of_spatialSurjective {δ : ℝ} (hδ : 0 < δ)
    (hW : HeightWeightFacts G φ δ) (pair : Label → Label → StripData (I := Iₛ) σ)
    (hH : ∀ X Y, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair)
    (gap : ∀ X Y : Label, HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y) → ℝ)
    (hGap : ∀ X Y (g : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)),
      NativeInterface.AdmissibleWeight δ (gap X Y g) ∧
      EndSpectralRealization (pair X Y) (B X) (B Y) (chordFlow (pair X Y) 0) g (gap X Y g))
    (hDecay : ∀ X Y (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)),
      ChordDecayAcceptance (pair X Y) input output δ (min (gap X Y input) (gap X Y output)))
    (hSurj : ∀ X Y (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output), u.Nonstationary →
      SpatialChartAt G φ pair X Y u δ (fun _ D₀ ↦ Surjective D₀))
    (X Y : Label) :
    PairRegularityAcceptance (pair X Y) (L₀ := L X) (L₁ := L Y)
      (sphereProductForm_isSymplectic D).isNondegenerate (B X) (B Y) 4 δ
      (chordFlow (pair X Y) 0) (gap X Y) := by
  obtain ⟨hStat, _, hQuot, -⟩ := hW
  refine ⟨?_, hδ, graphBranes_valid G φ _, graphBranes_valid G φ _,
    NativeInterface.V2.graphBranes_support G φ _, NativeInterface.V2.graphBranes_support G φ _,
    roundGraphRelativePair_nativeNondegeneracy G φ pair hH X Y, hGap X Y, hDecay X Y, ?_, ?_⟩
  · norm_num [NativeInterface.AdmissibleExponent]
  · intro input output q
    refine Quotient.inductionOn q ?_
    rintro ⟨u, hu⟩
    exact hQuot pair hH hRound X Y input output u hu (hSurj X Y input output u hu)
  · exact fun input output u hu ↦ hStat pair hH hRound X Y input output u hu

end JainFirst.Unconditional.Polygon
