module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.CoefficientCompact
public import JainFirst.Unconditional.ContinuationEnergyConvergence.DensityComparison
public import JainFirst.Unconditional.ContinuationChordEnds.Domination
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Existence

/-!
# Uniform longitudinal square-integral bounds for the original preglues

The original tame form controls the included tangent norm on a compact
physical carrier.  Exact collars compress only the coefficient clock, so
the bound is uniform on the infinite source strip.  The common carrier
comes from the original fixed readout; it does not require the entire
target to be compact.  Convergence of the already proved preglue tame
integral then gives the uniform reference bound used by energy comparison.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.Floer.V4
  JainFirst.Unconditional.ContinuationChordEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable {E H M A : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {form : SmoothTwoForm I M} (D : ContinuationData form)
  (i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A)
  {Pminus Pplus : StripData form}
  (hNeg : D.ExactOnStripData Pminus (Iic 0))
  (hPos : D.ExactOnStripData Pplus (Ici 1))

omit [FiniteDimensional ℝ E] in
include hNeg hPos in
/-- The native almost-complex structure is unchanged by the bounded
coefficient clock. The physical tangent vector is unchanged as well. -/
theorem continuationStructure_eq_boundedLength (z : Point) (x : M) :
    D.complexStructure.tangentEndomorphism ((continuationBoundedLength 1 z.1, z.2), x) =
      D.complexStructure.tangentEndomorphism (z, x) := by
  let w : Point := (continuationBoundedLength 1 z.1, z.2)
  change D.complexStructure.tangentEndomorphism (w, x) =
    D.complexStructure.tangentEndomorphism (z, x)
  rcases lt_or_ge z.1 (-1) with hL | hL
  · have hWL := continuationBoundedLength_le_left (R := 1) zero_le_one hL.le
    have hW0 : w.1 ∈ Iic (0 : ℝ) := hWL.trans (by norm_num)
    have hz0 : z.1 ∈ Iic (0 : ℝ) := by change z.1 ≤ 0; linarith
    exact (hNeg.complexStructure w.1 hW0 z.2 x).trans
      ((hNeg.complexStructure z.1 hz0 z.2 x).symm)
  · rcases le_or_gt z.1 1 with hR | hR
    · have hw : w = z := Prod.ext (continuationBoundedLength_eq_of_mem ⟨hL, hR⟩) rfl
      rw [hw]
    · have hWR := le_continuationBoundedLength_right (R := 1) zero_le_one hR.le
      exact (hPos.complexStructure w.1 hWR z.2 x).trans
        ((hPos.complexStructure z.1 hR.le z.2 x).symm)

omit [FiniteDimensional ℝ A] in
include hNeg hPos in
/-- Compact tangent domination is uniform on the original entire strip,
because only the original coefficient clock is compressed. -/
theorem exists_uniform_tame_tangent_domination {C : Set M} (hC : IsCompact C) :
    ∃ B > (0 : ℝ), ∀ z : Point, z.2 ∈ Icc (0 : ℝ) 1 →
      ∀ x ∈ C, ∀ v : TangentSpace I x,
        ‖(show A from mfderiv I 𝓘(ℝ, A) i x v)‖ ^ 2 ≤
          B * form.eval₂ x v (D.complexStructure.tangentEndomorphism (z, x) v) := by
  obtain ⟨clock, hClock, _, _⟩ :=
    exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  let S : Set (Point × M) := (range clock ×ˢ Icc (0 : ℝ) 1) ×ˢ C
  have hS : IsCompact S :=
    ((isCompact_range clock.continuous).prod isCompact_Icc).prod hC
  obtain ⟨B, hB, hbound⟩ := exists_continuation_tangent_domination D
    (i.contMDiff.of_le (by simp)) hS
  refine ⟨B, hB, fun z hz x hx v ↦ ?_⟩
  have hp : ((continuationBoundedLength 1 z.1, z.2), x) ∈ S :=
    ⟨⟨⟨stripParameter z.1, hClock z.1⟩, hz⟩, hx⟩
  have h := hbound _ hp v
  rw [continuationStructure_eq_boundedLength D hNeg hPos] at h
  exact h

include hNeg hPos in
/-- A smooth compactified map has integrable off-shell tame density as
soon as its actual longitudinal derivative is square integrable.  The
normalizer and coefficient bound are derived from the original embedding. -/
theorem integrable_tameDensity_of_longitudinal_memLp [I.Boundaryless]
    (q : C(Square, M))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) closedStrip)
    (hLp : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z (1, 0)) 2 ν) :
    IntegrableOn (tameDensity D q) openStrip := by
  let _ : Nonempty M := ⟨q (chordStart, chordStart)⟩
  obtain ⟨O, hO, hImage, _, normalize, hNormalize, hLeft⟩ :=
    i.exists_contMDiffOn_retraction isOpen_univ (subset_univ _)
  obtain ⟨L, _, hBound, _⟩ := exists_ambientTameBilinear_controls D i normalize
    hNeg hPos hO i.contMDiff hNormalize hImage (isCompact_range q.continuous)
  let B (z : Point) := ambientTameBilinear D i normalize (z, i (stripMap q z))
  let v (z : Point) := fderiv ℝ (i ∘ stripMap q) z (1, 0)
  have hBm : AEStronglyMeasurable B ν :=
    aestronglyMeasurable_ambientTameBilinear D i normalize hO i.contMDiff
      hNormalize hImage q
  have hBb : ∀ᵐ z ∂ν, ‖B z‖ ≤ L := by
    filter_upwards [openStrip_ae] with z hz
    exact hBound z (Ioo_subset_Icc_self hz) _ (mem_range_self _)
  apply (integrable_quadratic_of_bound B v hBm hLp hBb).congr
  filter_upwards [openStrip_ae] with z hz
  symm
  apply tameDensity_eq_ambient D i normalize hO i.contMDiff hNormalize hImage hLeft q z
  exact ((hq.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contMDiffAt
    ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)

include hNeg hPos in
/-- The physical longitudinal square integral is controlled by the
off-shell tame integral, with one constant for an entire compact carrier. -/
theorem exists_uniform_longitudinal_integral_domination [I.Boundaryless]
    {C : Set M} (hC : IsCompact C) :
    ∃ B > (0 : ℝ), ∀ q : C(Square, M), range q ⊆ C →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) closedStrip →
      MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z (1, 0)) 2 ν →
      (∫ z in openStrip, ‖fderiv ℝ (i ∘ stripMap q) z (1, 0)‖ ^ 2) ≤
        B * (∫ z in openStrip, tameDensity D q z) := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_tame_tangent_domination D i hNeg hPos hC
  refine ⟨B, hB, fun q hqC hq hLp ↦ ?_⟩
  have hTame := integrable_tameDensity_of_longitudinal_memLp D i hNeg hPos q hq hLp
  rw [← integral_const_mul]
  apply integral_mono_ae (hLp.integrable_norm_pow (by decide)) (hTame.const_mul B)
  filter_upwards [openStrip_ae] with z hz
  have hqd : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap q) z :=
    ((hq.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have hchain := mfderiv_comp z (i.contMDiff.mdifferentiableAt (by simp)) hqd
  rw [mfderiv_eq_fderiv] at hchain
  have hvelocity : fderiv ℝ (i ∘ stripMap q) z (1, 0) =
      mfderiv I 𝓘(ℝ, A) i (stripMap q z)
        (mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0)) :=
    DFunLike.congr_fun hchain (1, 0)
  rw [hvelocity]
  exact hbound z (Ioo_subset_Icc_self hz) _ (hqC (mem_range_self _)) _

include hNeg hPos in
/-- An established tame-energy limit and a single compact carrier imply
the uniform reference longitudinal square-integral bound.  This is the
bound required by the correction energy comparison; no ambient derivative
bound is inserted as an additional geometric input. -/
theorem exists_eventually_longitudinal_square_integral_bound [I.Boundaryless]
    {ι : Type*} {p : Filter ι} (q : ι → C(Square, M))
    (hSmooth : ∀ᶠ n in p, ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap (q n)) closedStrip)
    (hLp : ∀ᶠ n in p,
      MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap (q n)) z (1, 0)) 2 ν)
    (hCompact : ∃ C : Set M, IsCompact C ∧ ∀ᶠ n in p, range (q n) ⊆ C)
    {energy : ℝ}
    (hEnergy : Tendsto (fun n ↦ ∫ z in openStrip, tameDensity D (q n) z) p (𝓝 energy)) :
    ∃ S ≥ (0 : ℝ), ∀ᶠ n in p,
      (∫ z in openStrip, ‖fderiv ℝ (i ∘ stripMap (q n)) z (1, 0)‖ ^ 2) ≤ S := by
  obtain ⟨C, hC, hqC⟩ := hCompact
  obtain ⟨B, hB, hbound⟩ := exists_uniform_longitudinal_integral_domination D i hNeg hPos hC
  refine ⟨B * max (energy + 1) 0, mul_nonneg hB.le (le_max_right _ _), ?_⟩
  filter_upwards [hSmooth, hLp, hqC,
    hEnergy.eventually (gt_mem_nhds (lt_add_one energy))] with n hn hLpn hCn hEn
  exact (hbound (q n) hCn hn hLpn).trans
    (mul_le_mul_of_nonneg_left (hEn.le.trans (le_max_left _ _)) hB.le)

end JainFirst.Unconditional.ContinuationEnergyConvergence
