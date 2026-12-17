module

public import JainFirst.HamiltonianBoundaryFlowJets
public import JainFirst.StripBubbleChartJetBounds
public import JainFirst.ChordFlowConcentrationDensity
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
import all JainFirst.StripBubble3Boundary
import TauCeti.Analysis.Calculus.TangentCone.Basic

/-!
# Actual boundary-bubble witnesses for Hamiltonian strips

The normalized extraction is performed on the actual straightened strips. The
frozen Hamiltonian time map transports its disc back to the original boundary
label and frozen structure. Every physical chart derivative converges on the
same final subsequence, and the original source density pays for the bubble.

Positive shrinking source scales, compact normalized gradient bounds and a
convergent normalization point are supplied for the actual straightened maps.
The limiting maps, their derivative convergence and their full-area footprints
are constructed. Selection of those scales from concentration is a separate step.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M F H' N W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [BoundarylessManifold I M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ F H'} [I'.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] [CompactSpace N]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {input output : HamiltonianChord P L₀ L₁}

/-- Normalized boundary scales of actual straightened Hamiltonian strips produce an
actual bubble for the original frozen equation, retaining all physical chart jets
and all embedded within jets on the same final footprint subsequence. The input
gradient bounds and normalization concern the actual straightened sequence;
neither a limiting map nor physical derivative convergence is an input. -/
theorem exists_hamiltonian_disc_witness_of_boundary_rescaling
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e) {j : N → M}
    (hL : hω.isNondegenerate.IsLagrangianEmbedding I' j) (upper : Bool)
    (hlabel : (if upper then L₁ else L₀) = range j)
    (u : ℕ → Strip P input output)
    {s ε : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (hbound : ∀ m : ℕ, ∃ C, ∀ᶠ n in atTop,
      ∀ z ∈ boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 2),
        ε n * ‖fderivWithin ℝ
          (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap) complexStrip
          (boundaryAffine upper (s n) (ε n) z)‖ ≤ C)
    {p : ℕ → ℂ} {p₀ : ℂ} (hp : ∀ n, p n ∈ boundaryHalfPlane)
    (hp₀ : p₀ ∈ boundaryHalfPlane) (hplim : Tendsto p atTop (𝓝 p₀))
    (hnorm : ∀ᶠ n in atTop,
      ε n * ‖fderivWithin ℝ
        (e ∘ (chordFlowStraightenedStrip hω (u n)).complexMap) complexStrip
        (boundaryAffine upper (s n) (ε n) (p n))‖ = 1)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) :
    ∃ (d : HolomorphicDisc I (if upper then L₁ else L₀)
        (P.complexStructure.freezeSmooth (if upper then 1 else 0)))
      (σ : ℕ → ℕ) (v v₀ : ℂ → M),
      StrictMono σ ∧ d.val.Nonconstant ∧ d.val.area form ≤ A ∧
      v = chordFlow P 0 (if upper then 1 else 0) ∘ v₀ ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v boundaryHalfPlane ∧
      ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v₀ boundaryHalfPlane ∧
      (∀ z, z.im = 0 → v z ∈ (if upper then L₁ else L₀)) ∧
      (∀ z ∈ boundaryHalfPlane, d.val ((z - Complex.I) / (z + Complex.I)) = v z) ∧
      ‖fderivWithin ℝ (e ∘ v₀) boundaryHalfPlane p₀‖ = 1 ∧
      IntegrableOn (boundaryAreaDensity form v boundaryHalfPlane) boundaryHalfPlane ∧
      d.val.area form = ∫ z in boundaryHalfPlane,
        boundaryAreaDensity form v boundaryHalfPlane z ∧
      (∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (e ∘ (u (σ n)).complexMap ∘ boundaryAffine upper (s (σ n)) (ε (σ n)))
          boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k (e ∘ v) boundaryHalfPlane) atTop boundaryHalfPlane) ∧
      (∀ q k, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k
          (extChartAt I q ∘ (u (σ n)).complexMap ∘
            boundaryAffine upper (s (σ n)) (ε (σ n))) boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) boundaryHalfPlane) atTop
        (boundaryHalfPlane ∩ v ⁻¹' (extChartAt I q).source)) ∧
      (∀ K, IsCompact K → K ⊆ boundaryHalfPlane →
        Tendsto (fun n ↦ ∫ z in boundaryAffine upper (s (σ n)) (ε (σ n)) '' K,
          (u (σ n)).complexDensity z) atTop
          (𝓝 (∫ z in K, boundaryAreaDensity form v boundaryHalfPlane z))) ∧
      Tendsto (fun m ↦ |ε (σ m)| * ((m : ℝ) + 1)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ ∫ z in boundaryAffine upper (s (σ m)) (ε (σ m)) ''
        (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1)), (u (σ m)).complexDensity z)
        atTop (𝓝 (d.val.area form)) ∧
      ∀ m, IsCompact (boundaryAffine upper (s (σ m)) (ε (σ m)) ''
        (boundaryHalfPlane ∩ closedBall 0 ((m : ℝ) + 1))) := by
  let b : ℝ := if upper then 1 else 0
  let D := chordFlowStraightenedData P hω
  let u₀ (n : ℕ) := chordFlowStraightenedStrip hω (u n)
  let j₀ := chordFlow P b 0 ∘ j
  have hL₀ := chordFlowReverse_lagrangianEmbedding P hω hL b
  have hlabel₀ : (if upper then chordFlow P 0 1 ⁻¹' L₁ else L₀) = range j₀ := by
    cases upper with
    | false =>
      change L₀ = range j at hlabel
      change L₀ = range (chordFlow P 0 0 ∘ j)
      simpa only [Function.comp_def, chordFlow_self] using hlabel
    | true =>
      change L₁ = range j at hlabel
      change chordFlow P 0 1 ⁻¹' L₁ = range (chordFlow P 1 0 ∘ j)
      rw [hlabel, chordFlowReverse_range P hω j]
  have hA₀ (n : ℕ) : (u₀ n).energy ≤ A :=
    (chordFlowStraightenedStrip_energy hω (u n)).trans_le (hA n)
  obtain ⟨d₀, σ, v₀, hσ, hd₀nc, hd₀A, hv₀, _, htrace₀, hrel₀,
      hnorm₀, hi₀, harea₀, hval₀, _, hjets₀, hmass₀, hr, hm, hcompact⟩ :=
    exists_disc_witness_of_native_boundary_rescaling hω he he' hL₀ upper hlabel₀
      (J₀ := D.complexStructure.freezeSmooth b) rfl u₀ (fun _ _ ↦ rfl)
      hε hε₀ hbound hp hp₀ hplim hnorm hA₀
  let φ := chordFlowDiffeomorph P hω 0 b
  have hφ : MapsTo φ (range j₀) (if upper then L₁ else L₀) := by
    rintro y ⟨x, rfl⟩
    change chordFlow P 0 b (chordFlow P b 0 (j x)) ∈ _
    rw [chordFlow_trans P hω.isNondegenerate, chordFlow_self, hlabel]
    exact mem_range_self x
  let d := chordFlowBubbleDisc P hω b hφ d₀
  let v : ℂ → M := chordFlow P 0 b ∘ v₀
  have hdarea : d.val.area form = d₀.val.area form :=
    chordFlowBubbleDisc_area P hω b hφ d₀
  have hdnc : d.val.Nonconstant :=
    (chordFlowBubbleDisc_nonconstant_iff P hω b hφ d₀).2 hd₀nc
  let Ftime (q : ℝ × M) : M := chordFlow P 0 q.1 q.2
  have hFtime : ContMDiff ((𝓘(ℝ)).prod I) I ∞ Ftime :=
    (chordFlow_contMDiff P hω.isNondegenerate).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)
  have hv : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ v boundaryHalfPlane :=
    (chordFlowDiffeomorph P hω 0 b).contMDiff.comp_contMDiffOn hv₀
  have hdensity (z : ℂ) (hz : z ∈ boundaryHalfPlane) :
      boundaryAreaDensity form v boundaryHalfPlane z =
        boundaryAreaDensity form v₀ boundaryHalfPlane z := by
    change boundaryAreaDensity form (φ ∘ v₀) boundaryHalfPlane z = _
    rw [boundaryAreaDensity_comp_diffeomorph φ form (S := boundaryHalfPlane)
      (uniqueDiffOn_setOfPred_le_im 0) hv₀ hz]
    rw [chordFlowDiffeomorph_mpullback]
  have hi : IntegrableOn (boundaryAreaDensity form v boundaryHalfPlane) boundaryHalfPlane :=
    hi₀.congr (by
      filter_upwards [ae_restrict_mem
        (isClosed_le continuous_const continuous_im).measurableSet] with z hz
      exact (hdensity z hz).symm)
  have harea : d.val.area form = ∫ z in boundaryHalfPlane,
      boundaryAreaDensity form v boundaryHalfPlane z := by
    rw [hdarea, harea₀]
    exact setIntegral_congr_fun (isClosed_le continuous_const continuous_im).measurableSet
      (fun z hz ↦ (hdensity z hz).symm)
  let g (n : ℕ) := boundaryAffine upper (s (σ n)) (ε (σ n))
  let w (n : ℕ) := (u₀ (σ n)).complexMap ∘ g n
  let δ (n : ℕ) := if upper then -ε (σ n) else ε (σ n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    cases upper
    · exact hε₀.comp hσ.tendsto_atTop
    · simpa only [δ, ↓reduceIte, neg_zero, Function.comp_def] using
        (hε₀.comp hσ.tendsto_atTop).neg
  have him (n : ℕ) (z : ℂ) : (g n z).im = b + δ n * z.im := by
    cases upper <;> simp [g, b, δ, boundaryAffine, mul_im, sub_eq_add_neg]
  have hg (n : ℕ) : ContDiff ℝ ∞ (g n) := by
    cases upper
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s (σ n) : ℂ) + (ε (σ n) : ℂ) * z)
      fun_prop
    · change ContDiff ℝ ∞ (fun z : ℂ ↦ (s (σ n) : ℂ) + Complex.I - (ε (σ n) : ℂ) * z)
      fun_prop
  have hwindow (x : ℂ) : ∀ᶠ n in atTop,
      MapsTo (g n) (boundaryHalfPlane ∩ ball x 1) complexStrip := by
    have ht : Tendsto (fun n ↦ ε (σ n) * (‖x‖ + 2)) atTop (𝓝 0) := by
      simpa using (hε₀.comp hσ.tendsto_atTop).mul_const (‖x‖ + 2)
    have hsmall : ∀ᶠ n in atTop, ε (σ n) * (‖x‖ + 2) ≤ 1 :=
      (ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))).mono fun _ hn ↦ hn.le
    filter_upwards [hsmall] with n hn z hz
    apply boundaryAffine_mem_strip upper (s (σ n)) (hε (σ n)).le hn
      ⟨hz.1, ?_⟩
    rw [mem_closedBall_zero_iff]
    have ht := norm_le_norm_add_norm_sub x z
    rw [← dist_eq_norm, dist_comm x z] at ht
    have hzdist := mem_ball.1 hz.2
    linarith
  have hsm (x : ℂ) (_hx : x ∈ boundaryHalfPlane) :
      ∃ r > 0, ∀ᶠ n in atTop,
        ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (w n) (boundaryHalfPlane ∩ ball x r) :=
    ⟨1, zero_lt_one, (hwindow x).mono fun n hn ↦
      (u₀ (σ n)).complexMap_smooth.comp (hg n).contMDiff.contMDiffOn hn⟩
  have hval (x : ℂ) (hx : x ∈ boundaryHalfPlane) :
      Tendsto (fun q : ℕ × ℂ ↦ w q.1 q.2)
        (atTop ×ˢ 𝓝[boundaryHalfPlane] x) (𝓝 (v₀ x)) := by
    apply he.isInducing.tendsto_nhds_iff.2
    exact HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn hx hval₀
      ((he'.contMDiff.comp_contMDiffOn hv₀).continuousOn x hx)
  have hbd (q : M) (x : ℂ) (hx : x ∈ boundaryHalfPlane)
      (hqx : v₀ x ∈ (extChartAt I q).source) :
      ∃ r > 0, ∀ k : ℕ, ∃ B, ∀ᶠ n in atTop,
        ∀ z ∈ boundaryHalfPlane ∩ closedBall x r,
          ‖iteratedFDerivWithin ℝ k (extChartAt I q ∘ w n) boundaryHalfPlane z‖ ≤ B :=
    exists_local_chart_jets_of_convergence hx hv₀ hqx (hjets₀ q)
  have hphysical {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
      [FiniteDimensional ℝ T] (η : M → T) {V : Set M} (hV : IsOpen V)
      (hη : ContMDiffOn I 𝓘(ℝ, T) ∞ η V) :
      ∀ k : ℕ, TendstoLocallyUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (η ∘ (u (σ n)).complexMap ∘ g n) boundaryHalfPlane)
        (iteratedFDerivWithin ℝ k (η ∘ v) boundaryHalfPlane) atTop
        (boundaryHalfPlane ∩ v ⁻¹' V) := by
    have hflow := tendstoLocallyUniformlyOn_within_jets_timeMap Ftime hFtime hδ b
      hv₀ hval hsm hbd hV hη
    apply tendstoLocallyUniformlyOn_within_jets_congr_local inter_subset_left ?_ hflow
    intro x _
    refine ⟨1, zero_lt_one, (hwindow x).mono fun n hn z hz ↦ ?_⟩
    change η (chordFlow P 0 (b + δ n * z.im) ((u₀ (σ n)).complexMap (g n z))) = _
    rw [← him]
    exact congrArg η (chordFlowStraightenedStrip_complexMap_recover hω (u (σ n)) (hn hz))
  refine ⟨d, σ, v, v₀, hσ, hdnc, hdarea.le.trans hd₀A, rfl, hv, hv₀, ?_, ?_,
    hnorm₀, hi, harea, ?_, ?_, ?_, hr, ?_, hcompact⟩
  · intro z hz
    exact hφ (htrace₀ z hz)
  · intro z hz
    change chordFlow P 0 b (d₀.val ((z - Complex.I) / (z + Complex.I))) = chordFlow P 0 b (v₀ z)
    exact congrArg (chordFlow P 0 b) (hrel₀ z hz)
  · intro k
    simpa only [g, inter_univ, preimage_univ] using
      hphysical e isOpen_univ he'.contMDiff.contMDiffOn k
  · intro q k
    have hχ : ContMDiffOn I 𝓘(ℝ, E) ∞ (extChartAt I q) (extChartAt I q).source := by
      simpa only [extChartAt_source] using (contMDiffOn_extChartAt (I := I) (x := q))
    simpa only [g] using hphysical (extChartAt I q) (isOpen_extChartAt_source q) hχ k
  · intro K hK hKS
    have htarget : (∫ z in K, boundaryAreaDensity form v₀ boundaryHalfPlane z) =
        ∫ z in K, boundaryAreaDensity form v boundaryHalfPlane z :=
      setIntegral_congr_fun hK.measurableSet (fun z hz ↦ (hdensity z (hKS hz)).symm)
    simpa only [u₀, chordFlowStraightenedStrip_complexDensity, htarget] using hmass₀ K hK hKS
  · simpa only [u₀, chordFlowStraightenedStrip_complexDensity, hdarea] using hm

end JainFirst.StripCompactness
