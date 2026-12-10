module

public import JainFirst.Unconditional.ContinuationLevelClass.OriginalMaximalAttachmentAtom
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! No positive atom on any strict subsequence gives eventual small mass
on one full neighborhood of the original sequence. The proof uses
monotonicity in the radius, not convergence on punctured compact tests.
The density version keeps nonnegativity and local integrability explicit,
and the relative closed-ball version applies to a whole half-ball as well
as a whole ball. No source geometry or regularity conclusion is assumed. -/

@[expose] public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

set_option autoImplicit false
set_option Elab.async false

/-- If every radius is frequently charged by one positive amount, a
single strict selection is eventually charged on every fixed positive
radius. The contrapositive gives a small radius on the original clock. -/
private theorem eventually_small_radius_of_no_subsequence_atom
    {mass : ℕ → ℝ → ℝ}
    (hMono : ∀ n r R, 0 < r → r ≤ R → mass n r ≤ mass n R)
    (hNoAtom : ∀ ρ : ℕ → ℕ, StrictMono ρ → ∀ η > 0,
      ¬ (∀ r > 0, ∀ᶠ n in atTop, η ≤ mass (ρ n) r)) :
    ∀ θ > 0, ∃ r > 0, ∀ᶠ n in atTop, mass n r < θ := by
  classical
  intro θ hθ
  by_contra hSmall
  have hFrequent (r : ℝ) (hr : 0 < r) : ∃ᶠ n in atTop, θ ≤ mass n r := by
    have hNot : ¬ ∀ᶠ n in atTop, mass n r < θ := fun h ↦ hSmall ⟨r,hr,h⟩
    exact (not_eventually.1 hNot).mono fun _ hn ↦ le_of_not_gt hn
  let radius (k : ℕ) : ℝ := 1 / ((k : ℝ)+1)
  have hRadius (k : ℕ) : 0 < radius k := by
    dsimp only [radius]
    positivity
  have hChoose (k b : ℕ) :
      ∃ n : ℕ, b < n ∧ θ ≤ mass n (radius k) := by
    obtain ⟨n,hn,hbn⟩ :=
      ((hFrequent (radius k) (hRadius k)).and_eventually (eventually_gt_atTop b)).exists
    exact ⟨n,hbn,hn⟩
  let step (k b : ℕ) : ℕ := Classical.choose (hChoose k b)
  have hStep (k b : ℕ) : b < step k b ∧ θ ≤ mass (step k b) (radius k) :=
    Classical.choose_spec (hChoose k b)
  let ρ : ℕ → ℕ := Nat.rec (step 0 0) (fun k last ↦ step (k+1) last)
  have hρ : StrictMono ρ :=
    strictMono_nat_of_lt_succ fun k ↦ (hStep (k+1) (ρ k)).1
  have hCharge (k : ℕ) : θ ≤ mass (ρ k) (radius k) := by
    cases k with
    | zero => exact (hStep 0 0).2
    | succ k => exact (hStep (k+1) (ρ k)).2
  have hRadiusZero : Tendsto radius atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  apply hNoAtom ρ hρ θ hθ
  intro r hr
  filter_upwards [hRadiusZero.eventually (Iio_mem_nhds hr)] with n hn
  exact (hCharge n).trans (hMono (ρ n) (radius n) r (hRadius n) hn.le)

/-- Excluding a positive atom on every strict original refinement
controls an entire open ball on the original sequence. Local
integrability makes monotonicity of the real-valued integrals valid;
nonnegativity alone would not justify that step. -/
theorem eventually_small_ball_integral_of_no_subsequence_atom
    {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {q : X}
    (hNonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hInt : ∀ n r, 0 < r → IntegrableOn (f n) (ball q r) μ)
    (hNoAtom : ∀ ρ : ℕ → ℕ, StrictMono ρ → ∀ η > 0,
      ¬ (∀ r > 0, ∀ᶠ n in atTop, η ≤ ∫ x in ball q r, f (ρ n) x ∂μ)) :
    ∀ θ > 0, ∃ r > 0, ∀ᶠ n in atTop, (∫ x in ball q r, f n x ∂μ) < θ := by
  apply eventually_small_radius_of_no_subsequence_atom
    (mass := fun n r ↦ ∫ x in ball q r, f n x ∂μ) ?_ hNoAtom
  intro n r R hr hle
  exact setIntegral_mono_set (hInt n R (hr.trans_le hle))
    (ae_restrict_of_ae (hNonneg n)) (ball_subset_ball hle).eventuallySubset

/-- The same original-clock no-atom condition controls a complete
relative closed ball, with no exception deleted. Taking the relative
set to be the closed half-plane gives the whole boundary test needed
by the original small-energy image estimate. -/
theorem eventually_small_relative_closed_ball_integral_of_no_subsequence_atom
    {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {f : ℕ → X → ℝ} {q : X} (S : Set X)
    (hNonneg : ∀ n, 0 ≤ᵐ[μ] f n)
    (hInt : ∀ n r, 0 < r → IntegrableOn (f n) (ball q r) μ)
    (hNoAtom : ∀ ρ : ℕ → ℕ, StrictMono ρ → ∀ η > 0,
      ¬ (∀ r > 0, ∀ᶠ n in atTop, η ≤ ∫ x in ball q r, f (ρ n) x ∂μ)) :
    ∀ θ > 0, ∃ r > 0,
      ∀ᶠ n in atTop, (∫ x in S ∩ closedBall q r, f n x ∂μ) < θ := by
  intro θ hθ
  obtain ⟨r,hr,hSmall⟩ :=
    eventually_small_ball_integral_of_no_subsequence_atom hNonneg hInt hNoAtom θ hθ
  refine ⟨r/2,half_pos hr,?_⟩
  have hSub : S ∩ closedBall q (r/2) ⊆ ball q r :=
    inter_subset_right.trans (closedBall_subset_ball (half_lt_self hr))
  filter_upwards [hSmall] with n hn
  exact (setIntegral_mono_set (hInt n r hr) (ae_restrict_of_ae (hNonneg n))
    hSub.eventuallySubset).trans_lt hn

end JainFirst.Unconditional.ContinuationLevelClass

namespace JainFirst.Unconditional.ContinuationBubbles

open Floer StripCompactness StableExtraction ContinuationEndWindowPassage
  ContinuationCentralEquationPassage ContinuationCentralSmallEnergy

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8500000
set_option maxRecDepth 8192

local notation "R2" => (ℝ × ℝ)
local notation "L" => Complex.equivRealProdCLM
local notation "LInv" => Complex.equivRealProdCLM.symm
local notation "Ir" => 𝓘(ℝ,R2)

/-- The literal original density remains integrable and nonnegative
under any signed real affine chart. At zero scale the weighted density
is identically zero, so no change of the original clock is needed. -/
private theorem original_signed_parent_density_control
    {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {form : SmoothTwoForm I M} {D : ContinuationData form}
    {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}
    (u : ContinuationStrip D lower upper input output) (c : ℂ) (r : ℝ) :
    Integrable (affineDensityPullback c r (continuationBubbleComplexDensity u)) ∧
      ∀ z, 0 ≤ affineDensityPullback c r (continuationBubbleComplexDensity u) z := by
  constructor
  · by_cases hr : r = 0
    · have hZero : affineDensityPullback c r (continuationBubbleComplexDensity u) =
          (fun _ : ℂ ↦ (0 : ℝ)) := by
        funext z
        change r^2 * continuationBubbleComplexDensity u (c+r • z) = 0
        simp only [hr,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul]
      rw [hZero]
      exact integrable_zero ℂ ℝ volume
    · let T : ℂ ≃ₜ ℂ := Homeomorph.addLeft c
      have hT : MeasurePreserving T volume volume := measurePreserving_add_left volume c
      have hInt : Integrable (continuationBubbleComplexDensity u ∘ T) :=
        (hT.integrable_comp_emb T.measurableEmbedding).2
          (continuationBubbleComplexDensity_integrable u)
      change Integrable (fun z : ℂ ↦ r^2 * continuationBubbleComplexDensity u (c+r • z))
      exact (hInt.comp_smul hr).const_mul (r^2)
  · intro z
    exact mul_nonneg (sq_nonneg r) (continuationBubbleComplexDensity_nonneg u _)

variable {E H M V W : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : ContinuationData form}
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval,M)}

local notation "Ig" => ModelWithCorners.prod Ir I

variable {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁]

/-- At a stored attachment with no represented smaller descendant,
the actual original signed parent density is eventually small on a
whole relative closed ball. The original graph data and terminal
closure exclude atoms on every strict refinement, and the monotone
diagonal returns the estimate on the unchanged original packing clock.
No whole-mark regularity or final class conservation is assumed. -/
theorem frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant
    (hf : form.IsSymplectic)
    {ι : Type} {D' : ι → ContinuationData form} {p : ι → R2} {lo hi K' : ι → Set M}
    {u : ℕ → ContinuationStrip D lower upper input output}
    {δ₀ : ℝ} {NSeed N L₀ : ℕ} {P₀ : PhysicalAffinePacking u δ₀ NSeed}
    {Q₀ : FrozenPayloadPackingTrimmed D' p lo hi K' P₀}
    (gap : FrozenPayloadRootGap D' p lo hi K')
    {P : PhysicalAffinePacking u gap.η N} (Q : FrozenPayloadPackingTrimmed D' p lo hi K' P)
    (R : FrozenPayloadTrimmedPackingRetains Q₀ Q)
    {level : ι → Fin L₀} {a : Fin L₀ → ℕ → ℝ}
    (hMax : FrozenPayloadActualMapPackingCardMaximal Q₀ gap level a N)
    (hActual : FrozenPayloadPackingActualMaps level a R)
    (parent : Fin N) {site : ℂ} (hSite : site ∈ P.attachment parent)
    (G : (R2 × M) ≃ₘ^∞⟮Ig,Ig⟯ (R2 × M))
    {e₀ : M → V} (he₀ : IsEmbedding e₀) (he₀' : IsImmersion I 𝓘(ℝ,V) ∞ e₀)
    {e : R2 × M → W} (he : Isometry e) (he' : IsImmersion Ig 𝓘(ℝ,W) ∞ e)
    {read : W → V} (hReadS : ContDiff ℝ 1 read)
    {j₀ : N₀ → M} {j₁ : N₁ → M} (hLag₀ : hf.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hLag₁ : hf.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hClosed₀ : IsClosed (range j₀)) (hClosed₁ : IsClosed (range j₁))
    (hq : p (Q.root parent) ∈ closedStrip) (hK : IsCompact (K' (Q.root parent)))
    (hConf : ∀ n, MapsTo (selectedBubbleWindowMap u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n) closedStrip (K' (Q.root parent)))
    (hInput : SelectedBubbleGraphInput hf.isNondegenerate (D' (Q.root parent)) G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) (closedBall (p (Q.root parent)) 1) (K' (Q.root parent)))
    (hClamp : ∀ z : R2, (fun x ↦ D.hamiltonian (z,x)) =
      fun x ↦ D.hamiltonian ((min 1 (max 0 z.1),z.2),x))
    (hFirst : ∀ n z, (selectedWindowGaugedComplexGraph G u P.subsequence
      (a (level (Q.root parent)) ∘ R.select) n z).1 = L z)
    (hRead : ∀ᶠ n in atTop, EqOn
      (read ∘ (e ∘ selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n))
      ((e₀ ∘ selectedBubbleWindowMap u P.subsequence (a (level (Q.root parent)) ∘ R.select) n) ∘ L)
      (complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1))
    (hTrace : ∀ᶠ n in atTop, ∀ z ∈ complexStrip ∩ L ⁻¹' ball (p (Q.root parent)) 1,
      let w := selectedWindowGaugedComplexGraph G u P.subsequence (a (level (Q.root parent)) ∘ R.select) n
      (z.im = 0 → (w z).2 ∈ range j₀) ∧ (z.im = 1 → (w z).2 ∈ range j₁))
    (hFinish : ∀ top, SelectedDiscClosure hf.isNondegenerate (D' (Q.root parent)) G (L (LInv (p (Q.root parent))))
      (K' (Q.root parent)) top (if top then range j₁ else range j₀) (if top then hi (Q.root parent) else lo (Q.root parent)))
    {B : ℝ} (hB : ∀ᶠ n in atTop, (u (P.subsequence n)).energy ≤ B)
    (hNoDescendant : ¬ ∃ child : Fin N, child ≠ parent ∧
      Tendsto (fun n ↦ (P.center child n-P.center parent n)/(P.scale parent n : ℂ))
        atTop (𝓝 site) ∧
      Tendsto (fun n ↦ P.scale child n/P.scale parent n) atTop (𝓝 0))
    (S : Set ℂ) :
    ∀ θ > 0, ∃ r > 0, ∀ᶠ n in atTop,
      (∫ z in S ∩ closedBall site r,
        affineDensityPullback (P.center parent n) (P.scale parent n)
          (continuationBubbleComplexDensity (u (P.subsequence n))) z) < θ := by
  let f (n : ℕ) :=
    affineDensityPullback (P.center parent n) (P.scale parent n)
      (continuationBubbleComplexDensity (u (P.subsequence n)))
  have hDensity (n : ℕ) : Integrable (f n) ∧ ∀ z, 0 ≤ f n z :=
    original_signed_parent_density_control (u (P.subsequence n)) (P.center parent n) (P.scale parent n)
  apply ContinuationLevelClass.eventually_small_relative_closed_ball_integral_of_no_subsequence_atom
    (f := f) (q := site) (μ := volume) S
    (fun n ↦ Eventually.of_forall (hDensity n).2)
    (fun n _ _ ↦ (hDensity n).1.integrableOn)
  intro ρ hρ η hη hAtom
  exact hNoDescendant (frozen_actual_old_descendant_of_original_parent_atom
    hf gap Q R hMax hActual parent hSite ρ hρ G he₀ he₀' he he' hReadS hLag₀ hLag₁
    hClosed₀ hClosed₁ hq hK hConf hInput hClamp hFirst hRead hTrace hFinish hB hη hAtom)

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.eventually_small_ball_integral_of_no_subsequence_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.eventually_small_ball_integral_of_no_subsequence_atom

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.eventually_small_relative_closed_ball_integral_of_no_subsequence_atom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.eventually_small_relative_closed_ball_integral_of_no_subsequence_atom

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.frozen_actual_small_relative_closed_ball_mass_of_no_old_descendant
