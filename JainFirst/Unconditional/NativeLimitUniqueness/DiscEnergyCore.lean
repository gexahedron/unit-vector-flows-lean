module

public import JainFirst.Unconditional.DiscCollarPreglueCloseness.CoreReadback
public import JainFirst.Unconditional.DiscCollarPreglueCloseness.ExteriorMass
public import JainFirst.NativeStripShiftMass
public import JainFirst.Unconditional.NativeLimitUniqueness.DiscCompactConvergence
import all JainFirst.StripBubble2Separation

/-!
# Energy capture on the same native disc reading

The nodes and scales below are the fields of the supplied `StripDiscReading`.
They are not reselected.  Its physical chart jets imply convergence of the
original Hamiltonian energy on every compact rescaled core.  Exhausting the
same half-plane disc and using its total-energy clause then removes all mass
outside a shrinking physical ball about the actual moving node.
-/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

open Floer Floer.V4 StripCompactness
  DiscCollarPreglueCloseness

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local notation "HP" => boundaryHalfPlane

/-- Values of the original half-plane reading converge in the joint
sequence/source filter; moving source points are allowed. -/
theorem halfPlaneJets_mixed_values
    {M : Type*} [MetricSpace M] {f : ℕ → ℂ → M} {g : ℂ → M}
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ HP → TendstoUniformlyOn f g atTop K)
    (hg : ContinuousOn g HP) (z : ℂ) (hz : z ∈ HP) :
    Tendsto (fun p : ℕ × ℂ ↦ f p.1 p.2) (atTop ×ˢ 𝓝[HP] z) (𝓝 (g z)) := by
  exact mixedValues_of_compact_closed
    (isClosed_le continuous_const Complex.continuous_im) h hg z hz

section JetReading

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {f : ℕ → ℂ → M} {g : ℂ → M}

/-- The chart derivatives in the native reading converge locally uniformly
on the precise part of the half-plane mapped into the chart. -/
theorem halfPlaneJets_chart_local
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ HP → ∀ q : M,
      (∀ z ∈ K, g z ∈ (extChartAt I q).source) → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘ f n) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I q ∘ g) HP) atTop K)
    (hg : ContinuousOn g HP) (q : M) (k : ℕ) :
    TendstoLocallyUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I q ∘ f n) HP)
      (iteratedFDerivWithin ℝ k (extChartAt I q ∘ g) HP)
      atTop (HP ∩ g ⁻¹' (extChartAt I q).source) := by
  intro U hU z hz
  have hpre : g ⁻¹' (extChartAt I q).source ∈ 𝓝[HP] z :=
    (hg z hz.1).preimage_mem_nhdsWithin ((isOpen_extChartAt_source q).mem_nhds hz.2)
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hpre
  let K := HP ∩ closedBall z (r / 2)
  have hK : IsCompact K := (isCompact_closedBall z (r / 2)).inter_left
    (isClosed_le continuous_const Complex.continuous_im)
  have hKq : ∀ w ∈ K, g w ∈ (extChartAt I q).source := by
    intro w hw
    apply hsub
    exact ⟨mem_ball.2 ((mem_closedBall.1 hw.2).trans_lt (half_lt_self hr)), hw.1⟩
  refine ⟨K, inter_mem
    (mem_of_superset self_mem_nhdsWithin inter_subset_left)
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z (half_pos hr))), ?_⟩
  exact h K hK inter_subset_left q hKq k U hU

end JetReading

/-- Translating the same strip fixes the centre without changing its
microscopic scale or boundary orientation. -/
theorem boundaryAffine_add_node (upper : Bool) (s a ε : ℝ) (z : ℂ) :
    boundaryAffine upper s ε z + (a : ℂ) = boundaryAffine upper (s + a) ε z := by
  cases upper <;> simp only [boundaryAffine, Bool.false_eq_true, ite_false, ite_true,
    Complex.ofReal_add] <;> ring

section Energy

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {L₀ L₁ : Set M}
  {x : HamiltonianChord A L₀ L₁} {upper : Bool} {v : ℂ → M} {area : ℝ}
  {w : ℕ → Strip A x x} {node scale : ℕ → ℝ}

/-- Every fixed compact core of the actual retained disc reading captures
exactly the area of that same limiting disc on that core.  The integral on
the left is the original Hamiltonian density on the moving physical image. -/
theorem physicalDisc_coreMass_tendsto
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (w : ℕ → Strip A x x) (upper : Bool) (node scale : ℕ → ℝ)
    (hscale : ∀ n, 0 < scale n) (hscale₀ : Tendsto scale atTop (𝓝 0))
    (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    (hval : ∀ K : Set ℂ, IsCompact K → K ⊆ HP →
      TendstoUniformlyOn
        (fun n z ↦ (w n).complexMap (boundaryAffine upper (node n) (scale n) z)) v atTop K)
    (hjet : ∀ K : Set ℂ, IsCompact K → K ⊆ HP → ∀ q : M,
      (∀ z ∈ K, v z ∈ (extChartAt I q).source) → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ extChartAt I q
          ((w n).complexMap (boundaryAffine upper (node n) (scale n) z))) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) HP) atTop K)
    {K : Set ℂ} (hK : IsCompact K) (hKS : K ⊆ HP) :
    Tendsto (fun n ↦ ∫ z in boundaryAffine upper (node n) (scale n) '' K,
      (w n).complexDensity z) atTop
      (𝓝 (∫ z in K, boundaryAreaDensity form v HP z)) := by
  let u (n : ℕ) := (w n).longitudinalShift (node n)
  have hread (n : ℕ) (z : ℂ) :
      (u n).complexMap (boundaryAffine upper 0 (scale n) z) =
        (w n).complexMap (boundaryAffine upper (node n) (scale n) z) := by
    rw [Strip.longitudinalShift_complexMap, boundaryAffine_add_node, zero_add]
  have hvalues := halfPlaneJets_mixed_values hval hv.continuousOn
  have hjets := halfPlaneJets_chart_local hjet hv.continuousOn
  have hmass := discCoreMassTendsto_of_originalJets hω he he' u upper 0
    hscale hscale₀ hv
    (by
      intro z hz
      simpa only [hread] using hvalues z hz)
    (by
      intro q k
      simpa only [Function.comp_def, hread] using hjets q k) hK hKS
  refine hmass.congr fun n ↦ ?_
  have hC : IsCompact (boundaryAffine upper 0 (scale n) '' K) := by
    apply hK.image
    exact continuous_iff_continuousAt.2 fun z ↦
      (hasDerivAt_boundaryAffine upper 0 (scale n) z).continuousAt
  have hset : affineFootprint (node n : ℂ) 1
        (boundaryAffine upper 0 (scale n) '' K) =
      boundaryAffine upper (node n) (scale n) '' K := by
    ext z
    constructor
    · rintro ⟨y, ⟨ζ, hζ, rfl⟩, rfl⟩
      refine ⟨ζ, hζ, ?_⟩
      simpa only [one_smul, add_comm, zero_add, add_zero] using
        (boundaryAffine_add_node upper 0 (node n) (scale n) ζ).symm
    · rintro ⟨ζ, hζ, rfl⟩
      refine ⟨boundaryAffine upper 0 (scale n) ζ, ⟨ζ, hζ, rfl⟩, ?_⟩
      simpa only [one_smul, add_comm, zero_add, add_zero] using
        boundaryAffine_add_node upper 0 (node n) (scale n) ζ
  simpa only [u, hset] using (w n).longitudinalShift_mass (node n) hC.measurableSet

/-- Every prescribed mass tolerance is attained outside a shrinking ball
at the same moving node of the original reading.  No further subsequence,
node, disc representative, scale, or Hamiltonian datum is chosen. -/
theorem physicalDisc_exteriorMass_small
    (hω : form.IsSymplectic) {e : M → W} (he : IsEmbedding e)
    (he' : IsImmersion I 𝓘(ℝ,W) ∞ e)
    (w : ℕ → Strip A x x) (upper : Bool) (node scale : ℕ → ℝ)
    (hscale : ∀ n, 0 < scale n) (hscale₀ : Tendsto scale atTop (𝓝 0))
    (hv : ContMDiffOn 𝓘(ℝ,ℂ) I ∞ v HP)
    (hval : ∀ K : Set ℂ, IsCompact K → K ⊆ HP →
      TendstoUniformlyOn
        (fun n z ↦ (w n).complexMap (boundaryAffine upper (node n) (scale n) z)) v atTop K)
    (hjet : ∀ K : Set ℂ, IsCompact K → K ⊆ HP → ∀ q : M,
      (∀ z ∈ K, v z ∈ (extChartAt I q).source) → ∀ k : ℕ,
      TendstoUniformlyOn
        (fun n ↦ iteratedFDerivWithin ℝ k (fun z ↦ extChartAt I q
          ((w n).complexMap (boundaryAffine upper (node n) (scale n) z))) HP)
        (iteratedFDerivWithin ℝ k (extChartAt I q ∘ v) HP) atTop K)
    (hI : IntegrableOn (boundaryAreaDensity form v HP) HP)
    (harea : (∫ z in HP, boundaryAreaDensity form v HP z) = area)
    (htotal : Tendsto (fun n ↦ (w n).energy) atTop (𝓝 area)) :
    ∀ η > (0 : ℝ), ∃ radius > (0 : ℝ), ∀ᶠ n in atTop, ∀ S : Set ℂ,
      S ⊆ (closedBall (boundaryAffine upper (node n) 1 0) (scale n * radius))ᶜ →
      (∫ z in S, (w n).complexDensity z) < η := by
  let K (k : ℕ) := HP ∩ closedBall (0 : ℂ) ((k : ℝ) + 1)
  let mass (k : ℕ) := ∫ z in K k, boundaryAreaDensity form v HP z
  have hClosed : IsClosed HP := isClosed_le continuous_const Complex.continuous_im
  have hEx : Tendsto mass atTop (𝓝 area) := by
    have H := tendsto_integral_closedBall_nat (hI.integrable_indicator hClosed.measurableSet)
    simpa only [mass, K, setIntegral_indicator hClosed.measurableSet,
      integral_indicator hClosed.measurableSet, inter_comm, harea] using H
  have hCore (k : ℕ) := physicalDisc_coreMass_tendsto hω he he' w upper node scale hscale hscale₀ hv hval hjet
    ((isCompact_closedBall (0 : ℂ) ((k : ℝ) + 1)).inter_left hClosed) inter_subset_left
  intro η hη
  have hDif : Tendsto (fun k ↦ area - mass k) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds.sub hEx :
      Tendsto (fun k ↦ area - mass k) atTop (𝓝 (area - area)))
  obtain ⟨k, hk⟩ := (hDif.eventually_lt_const hη).exists
  let radius : ℝ := (k : ℝ) + 1
  have hRadius : 0 < radius := by dsimp [radius]; positivity
  let C (n : ℕ) := boundaryAffine upper (node n) (scale n) '' K k
  have hc (n : ℕ) : IsCompact (C n) := by
    apply ((isCompact_closedBall (0 : ℂ) radius).inter_left hClosed).image
    exact continuous_iff_continuousAt.2 fun z ↦
      (hasDerivAt_boundaryAffine upper (node n) (scale n) z).continuousAt
  have hin (n : ℕ) : C n ⊆
      closedBall (boundaryAffine upper (node n) 1 0) (scale n * radius) := by
    rintro z ⟨ζ, hζ, rfl⟩
    rw [mem_closedBall, boundaryAffine_dist_same_node, abs_of_pos (hscale n)]
    exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hζ.2) (hscale n).le
  refine ⟨radius, hRadius, ?_⟩
  filter_upwards [(htotal.sub (hCore k)).eventually_lt_const hk] with n hn S hS
  have hCompl := integral_add_compl (hc n).measurableSet (w n).integrable_complexDensity
  rw [(w n).integral_complexDensity] at hCompl
  have hCmp := setIntegral_mono_set (w n).integrable_complexDensity.integrableOn
    (Eventually.of_forall (w n).complexDensity_nonneg)
    (Eventually.of_forall (hS.trans (compl_subset_compl.2 (hin n))))
  change (w n).energy - ∫ z in C n, (w n).complexDensity z < η at hn
  linarith only [hn, hCompl, hCmp]

end Energy

end JainFirst.Unconditional.NativeLimitUniqueness
