module

public import JainFirst.Unconditional.ContinuationEndWindowPassage.CompactLimit
import all JainFirst.StripCompactnessRescaling
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family

/-! Exact-window passage for the endpoint types used in the manuscript.
The concentration threshold comes from the original endpoint data, not
from a new endpoint choice or an assumption of smooth convergence. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationEndWindowPassage

open Floer StripCompactness EquationPassage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M W F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]
  {form : SmoothTwoForm I M} {P : StripData form}
  {hform : form.IsNondegenerate} {j₀ : N₀ → M} {j₁ : N₁ → M}

local notation "R2" => (ℝ × ℝ)
local notation "Iℂ" => 𝓘(ℝ, ℂ)
local notation "IR" => 𝓘(ℝ, R2)
local notation "L" => Complex.equivRealProdCLM

/-- The full native data of the endpoint agree exactly at this length,
including both label tracks and the coefficients at every transverse time. -/
def exactEndpointLocus (D : ContinuationData form) (P : StripData form)
    (lower upper : ChordInterval → Set M) (L₀ L₁ : Set M) : Set ℝ :=
  {s | (∀ t x, D.hamiltonian ((s, t), x) = P.hamiltonian (t, x)) ∧
       (∀ t x, D.complexStructure.tangentEndomorphism ((s, t), x) =
         P.complexStructure.tangentEndomorphism (t, x)) ∧
       lower (stripParameter s) = L₀ ∧ upper (stripParameter s) = L₁}

theorem exactEndpointLocus_coefficients (D : ContinuationData form) (P : StripData form)
    (lower upper : ChordInterval → Set M) (L₀ L₁ : Set M) :
    D.ExactOnStripData P (exactEndpointLocus D P lower upper L₀ L₁) :=
  ⟨fun _ h ↦ h.1, fun _ h ↦ h.2.1⟩

/-- The output includes the actual Floer equation in real coordinates
and all canonical chart jets on the closed source, not just the interior. -/
def NativeEscapingLimit (P : StripData form) (L₀ L₁ K : Set M)
    (w : ℕ → ℂ → M) (Z : Finset R2) (v : ℂ → M) : Prop :=
  ContMDiffOn Iℂ I ∞ v (complexUnpunctured Z) ∧
  MapsTo v (complexUnpunctured Z) K ∧
  TendstoLocallyUniformlyOn w v atTop (complexUnpunctured Z) ∧
  (∀ z ∈ complexUnpunctured Z, z.im = 0 → v z ∈ L₀) ∧
  (∀ z ∈ complexUnpunctured Z, z.im = 1 → v z ∈ L₁) ∧
  (∀ z ∈ openStrip, z ∉ (Z : Set R2) → FloerEquationAt P v z) ∧
  ∀ p k, TendstoLocallyUniformlyOn
    (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ w n) complexStrip)
    (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) complexStrip) atTop
    (complexUnpunctured Z ∩ v ⁻¹' (extChartAt I p).source)

/-- The endpoint passage on exhausting compact windows, with no changes
to the continuation strip, its selected endpoint, or the supplied set Z. -/
def EscapingEndpointPassageAt (P : StripData form) (L₀ L₁ K : Set M) (δ : ℝ) : Prop :=
  ∀ {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
    {input output : ℕ → C(ChordInterval, M)}
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ) (Z : Finset R2),
    (∀ n, MapsTo (stripMap (compactStripShift (a n) (u n).map)) closedStrip K) →
    (∀ Q, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop, ∀ z ∈ Q,
      z.1 + a n ∈ exactEndpointLocus (D n) P (lower n) (upper n) L₀ L₁) →
    (∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeBall z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ) →
    ∃ σ v, StrictMono σ ∧ NativeEscapingLimit P L₀ L₁ K
      (fun n ↦ shiftedComplexMap (u (σ n)) (a (σ n))) Z v

private theorem localized_exact_energy {L₀ L₁ : Set M} {δ : ℝ}
    {D : ℕ → ContinuationData form} {lower upper : ℕ → ChordInterval → Set M}
    {input output : ℕ → C(ChordInterval, M)}
    (u : ∀ n, ContinuationStrip (D n) (lower n) (upper n) (input n) (output n))
    (a : ℕ → ℝ) (Z : Finset R2)
    (hExact : ∀ Q, IsCompact Q → Q ⊆ closedStrip → ∀ᶠ n in atTop, ∀ z ∈ Q,
      z.1 + a n ∈ exactEndpointLocus (D n) P (lower n) (upper n) L₀ L₁)
    (hSmall : ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ q in relativeBall z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ) :
    ∀ z ∈ realUnpunctured Z, ∃ r > 0, ∀ᶠ n in atTop,
      (∀ q ∈ relativeBall z r,
        q.1 + a n ∈ exactEndpointLocus (D n) P (lower n) (upper n) L₀ L₁) ∧
      (∫ q in relativeBall z r, stripDensity P (compactStripShift (a n) (u n).map) q) < δ := by
  intro z hz
  obtain ⟨r, hr, hE⟩ := hSmall z hz
  have hS : IsClosed (closedStrip : Set R2) := isClosed_Icc.preimage continuous_snd
  have hQ : IsCompact (closedBall z r ∩ closedStrip) := (isCompact_closedBall _ _).inter_right hS
  refine ⟨r, hr, ?_⟩
  filter_upwards [hExact _ hQ inter_subset_right, hE] with n hN hEn
  exact ⟨fun q hq ↦ hN q ⟨ball_subset_closedBall hq.1, hq.2⟩, hEn⟩

theorem zeroH_window_real_equation (hH : ∀ t y, P.hamiltonian (t, y) = 0)
    {Z : Finset R2} {v : ℂ → M}
    (hv : ContMDiffOn Iℂ I ∞ v (complexUnpunctured Z))
    (hEq : ∀ z ∈ interiorUnpunctured Z, mfderiv Iℂ I v z Complex.I =
        (P.complexStructure.freezeSmooth z.im) (v z) (mfderiv Iℂ I v z (1 : ℂ))) :
    ∀ q ∈ openStrip, q ∉ (Z : Set R2) → FloerEquationAt P v q := by
  intro q hq hqZ
  let z := Complex.equivRealProdCLM.symm q
  have hZc : z ∈ L ⁻¹' (Z : Set R2)ᶜ := by simpa [z] using hqZ
  have hz : z ∈ interiorUnpunctured Z := ⟨hq, hZc⟩
  have hOpen : IsOpen (interiorUnpunctured Z) :=
    (isOpen_Ioo.preimage Complex.continuous_im).inter
      (Z.finite_toSet.isClosed.isOpen_compl.preimage Complex.equivRealProdCLM.continuous)
  have hInc : interiorUnpunctured Z ⊆ complexUnpunctured Z :=
    fun _ h ↦ ⟨Ioo_subset_Icc_self h.1, h.2⟩
  have hm := (hv.contMDiffAt (mem_of_superset (hOpen.mem_nhds hz) hInc)).mdifferentiableAt (by simp)
  have hh := hEq z hz
  change _ = (P.complexStructure.freezeSmooth q.2).toEndomorphism (v z) _ at hh
  rw [ContMDiffAlmostComplexStructureFamily.freezeSmooth_toEndomorphism,
    ContMDiffAlmostComplexStructureFamily.freeze_toEndomorphism_apply] at hh
  have hzero : (fun y ↦ P.hamiltonian (q.2, y)) = fun _ ↦ 0 := funext (hH _)
  unfold FloerEquationAt
  rw [mfderiv_realRead hm (1, 0), mfderiv_realRead hm (0, 1), hzero,
    SmoothTwoForm.hamiltonianVectorField_const, Pi.zero_apply, sub_zero]
  change mfderiv Iℂ I v z (1 : ℂ) +
    P.complexStructure.tangentEndomorphism (q.2, v z)
      (mfderiv Iℂ I v z Complex.I) = 0
  change mfderiv Iℂ I v z Complex.I =
    P.complexStructure.tangentEndomorphism (q.2, v z) (mfderiv Iℂ I v z (1 : ℂ)) at hh
  rw [hh, ContMDiffAlmostComplexStructureFamily.tangentEndomorphism_apply_apply, add_neg_cancel]

variable [FiniteDimensional ℝ E] [I.Boundaryless]

theorem zeroH_endpoint_window_passage {e : M → W} (he : Isometry e)
    (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hH : ∀ t y, P.hamiltonian (t, y) = 0) {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, EscapingEndpointPassageAt P (range j₀) (range j₁) K δ := by
  obtain ⟨δ, hδ, C, hC, hEstimate⟩ := exists_localGradientEstimate (P := P) hform
    (he'.contMDiff.of_le (by simp)) he.isEmbedding hj₀ hj₁ hclosed₀ hclosed₁ hK
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro D lower upper input output u a Z hConf hExact hSmall
  let A (n : ℕ) := exactEndpointLocus (D n) P (lower n) (upper n) (range j₀) (range j₁)
  obtain ⟨σ, v, hσ, hs, hvK, hval, hL₀, hL₁, hEq, hJets⟩ :=
    zeroH_escaping_end_limit he he' hj₀ hj₁ hclosed₀ hclosed₁ hH hK hEstimate hδ hC u a A
      (fun n ↦ exactEndpointLocus_coefficients _ _ _ _ _ _)
      (fun _ _ h ↦ h.2.2.1) (fun _ _ h ↦ h.2.2.2) hConf Z
      (localized_exact_energy u a Z hExact hSmall)
  exact ⟨σ, v, hσ, hs, hvK, hval, hL₀, hL₁, zeroH_window_real_equation hH hs hEq, hJets⟩

theorem compact_endpoint_window_passage [BoundarylessManifold I M] [CompactSpace M]
    {e : M → W} (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    (hj₀ : hform.IsLagrangianEmbedding I₀ j₀) (hj₁ : hform.IsLagrangianEmbedding I₁ j₁)
    (hclosed₀ : IsClosed (range j₀)) (hclosed₁ : IsClosed (range j₁))
    (hω : form.IsSymplectic) {K : Set M} (hK : IsCompact K) :
    ∃ δ > 0, EscapingEndpointPassageAt P (range j₀) (range j₁) K δ := by
  obtain ⟨δ, hδ, C, hC, hEstimate⟩ := exists_localGradientEstimate (P := P) hform
    (he'.contMDiff.of_le (by simp)) he.isEmbedding hj₀ hj₁ hclosed₀ hclosed₁ hK
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro D lower upper input output u a Z hConf hExact hSmall
  let A (n : ℕ) := exactEndpointLocus (D n) P (lower n) (upper n) (range j₀) (range j₁)
  exact compact_escaping_end_limit he he' hj₀ hj₁ hclosed₀ hclosed₁ hω hK hEstimate hδ hC u a A
    (fun n ↦ exactEndpointLocus_coefficients _ _ _ _ _ _)
    (fun _ _ h ↦ h.2.2.1) (fun _ _ h ↦ h.2.2.2) hConf Z
    (localized_exact_energy u a Z hExact hSmall)

end JainFirst.Unconditional.ContinuationEndWindowPassage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.zeroH_endpoint_window_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.zeroH_endpoint_window_passage

/-- info: 'JainFirst.Unconditional.ContinuationEndWindowPassage.compact_endpoint_window_passage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationEndWindowPassage.compact_endpoint_window_passage
