module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsEnergy
public import JainFirst.Pairwise.NativeRelativeContinuationMovingRelative

/-!
# Finite energy from the actual longitudinal derivative and a bounded J clock

Only the almost-complex endomorphism is evaluated at a bounded longitudinal
clock.  The equation, physical map, Hamiltonian, density and derivative all
remain the original ones.  The original translated moving family satisfies
the clock identity globally, independently of its moving Hamiltonian tails.

Research draft for the remaining native atlas; not in the active manifest.
Fresh compiler acceptance and exhaustive audit remain pending.
-/

@[expose] public noncomputable section

open Bundle Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.ConfinedContinuationEnergy

open JainFirst.Floer.V4

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} (A : ContinuationData form)
  (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
  (normalize : W → M) {O : Set W} (hO : IsOpen O)
  (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize O)
  (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)
  (hJcap : ∀ (z : ℝ × ℝ) (x : M),
    A.complexStructure.tangentEndomorphism
      ((continuationBoundedLength 1 z.1, z.2), x) =
    A.complexStructure.tangentEndomorphism (z, x))

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

include normalize hO hNormalize hImage hLeft hJcap in
/-- Bound the original density on a specified compact image using only
the exact bounded-clock identity for J.  No Hamiltonian tail is assumed. -/
theorem exists_continuationDensity_bound_on_compact_of_structure_cap
    {K : Set M} (hK : IsCompact K) :
    ∃ B > (0 : ℝ), ∀ (q : C(Square, M)), range q ⊆ K →
      ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) Floer.closedStrip →
      (∀ z ∈ Floer.openStrip,
        mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
          A.complexStructure.tangentEndomorphism (z, stripMap q z)
            (continuationTimeDerivative A q z) = 0) →
      ∀ z ∈ Floer.openStrip, |continuationDensity A q z| ≤
        B * ‖fderiv ℝ (i ∘ stripMap q) z (1, 0)‖ ^ 2 := by
  obtain ⟨C, hC, hForm⟩ :=
    JainFirst.Unconditional.CrossBlock.Confined.exists_abs_eval₂_le_ambient_tangent_product_confined
      form i.isSmoothEmbedding.isEmbedding i.isSmoothEmbedding.isImmersion hK
  let J := continuationSpatialAmbientStructure i normalize A.complexStructure
  obtain ⟨clock, hClock, _, _⟩ :=
    exists_continuationBoundedLength_compactification (R := 1) zero_le_one
  let KJ : Set (Point × W) := (range clock ×ˢ Icc (0 : ℝ) 1) ×ˢ (i '' K)
  have hKJ : IsCompact KJ :=
    ((isCompact_range clock.continuous).prod isCompact_Icc).prod
      (hK.image i.contMDiff.continuous)
  have hKJO : KJ ⊆ univ ×ˢ O := by
    rintro ⟨t, y⟩ ⟨_, x, _, rfl⟩
    exact ⟨mem_univ _, hImage (mem_range_self x)⟩
  obtain ⟨D, hD⟩ := hKJ.exists_bound_of_continuousOn
    ((contDiffOn_continuationSpatialAmbientStructure i normalize A.complexStructure hO
      i.contMDiff hNormalize).continuousOn.mono hKJO)
  let D' : ℝ := max 1 D
  have hD' : 0 < D' := one_pos.trans_le (le_max_left _ _)
  refine ⟨C * D', mul_pos hC hD', fun q hqK hq hEq z hz ↦ ?_⟩
  let x := stripMap q z
  let v : TangentSpace I x := mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0)
  let s := fderiv ℝ (i ∘ stripMap q) z (1, 0)
  have hx : x ∈ K := hqK (mem_range_self (stripParameter z.1, chordParameter z.2))
  have hd : MDifferentiableAt 𝓘(ℝ, Point) I (stripMap q) z :=
    ((hq.mono (fun _ hw ↦ Ioo_subset_Icc_self hw)).contMDiffAt
      ((isOpen_Ioo.preimage continuous_snd).mem_nhds hz)).mdifferentiableAt (by simp)
  have hi := i.contMDiff.mdifferentiableAt (x := x) (by simp)
  have hchain := mfderiv_comp z hi hd
  rw [mfderiv_eq_fderiv] at hchain
  have hs : s = mfderiv I 𝓘(ℝ, W) i x v :=
    DFunLike.congr_fun hchain (1, 0)
  let w : Point := (continuationBoundedLength 1 z.1, z.2)
  have hSame : A.complexStructure.tangentEndomorphism (w, x) =
      A.complexStructure.tangentEndomorphism (z, x) := hJcap z x
  have hJ : J (w, i x) (mfderiv I 𝓘(ℝ, W) i x v) =
      mfderiv I 𝓘(ℝ, W) i x (A.complexStructure.tangentEndomorphism (z, x) v) := by
    rw [← hSame]
    exact continuationSpatialAmbientStructure_apply_inclusion i normalize A.complexStructure hO
      i.contMDiff hNormalize (fun p _ ↦ hImage (mem_range_self p)) hLeft w x v
  have hwK : (w, i x) ∈ KJ := by
    refine ⟨⟨⟨stripParameter z.1, hClock z.1⟩, Ioo_subset_Icc_self hz⟩,
      mem_image_of_mem i hx⟩
  have hJBound : ‖J (w, i x)‖ ≤ D' :=
    (hD (w, i x) hwK).trans (le_max_right _ _)
  have hJs : ‖J (w, i x) s‖ ≤ D' * ‖s‖ :=
    ((J (w, i x)).le_opNorm s).trans
      (mul_le_mul_of_nonneg_right hJBound (norm_nonneg _))
  have hBound := hForm x hx v (A.complexStructure.tangentEndomorphism (z, x) v)
  simp only [mvfderiv_apply_eq_mfderiv_apply] at hBound
  rw [← hJ, ← hs] at hBound
  rw [continuationDensity_eq_tame_square_of_equation A q z (hEq z hz)]
  calc
    _ ≤ C * (‖s‖ * ‖J (w, i x) s‖) := hBound
    _ ≤ C * (‖s‖ * (D' * ‖s‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJs (norm_nonneg _)) hC.le
    _ = (C * D') * ‖s‖ ^ 2 := by ring

include normalize hO hNormalize hImage hLeft hJcap in
/-- The same compactified solution has finite original geometric energy
when its actual ambient longitudinal derivative is square-integrable and
J alone obeys the bounded-clock identity. -/
theorem continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap
    (q : C(Square, M))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z, stripMap q z)
          (continuationTimeDerivative A q z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z (1, 0)) 2
      (volume.restrict Floer.openStrip)) :
    IntegrableOn (continuationDensity A q) Floer.openStrip := by
  obtain ⟨B, _, hB⟩ := exists_continuationDensity_bound_on_compact_of_structure_cap
    A i normalize hO hNormalize hImage hLeft hJcap (isCompact_range q.continuous)
  have hm := (continuationDensity_continuousOn_of_equation A q hq hEq).aestronglyMeasurable
    (μ := volume) (isOpen_Ioo.preimage continuous_snd).measurableSet
  apply ((hds.integrable_norm_pow (by decide)).const_mul B).mono' hm
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  simpa only [Real.norm_eq_abs] using hB q Subset.rfl hq hEq z hz

end JainFirst.Floer.ConfinedContinuationEnergy

namespace JainFirst.Pairwise.NativeRelativeContinuationMoving

open JainFirst.Analysis JainFirst.Floer
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Λ" => HilbertParameters

section Structure

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)

/-- The original translated datum has the same J at every longitude,
including the bounded coefficient clock.  This is independent of the
Hamiltonian, both relative directions, the neck sign and the cutoff. -/
theorem translatedData_structure_at_boundedLength
    (T : ℝ) (c : Λ × Λ) (R : ℝ) (z : Point) (x : M) :
    (translatedData Kplus Kminus bplus bminus T c).complexStructure.tangentEndomorphism
        ((continuationBoundedLength R z.1, z.2), x) =
      (translatedData Kplus Kminus bplus bminus T c).complexStructure.tangentEndomorphism
        (z, x) := by
  rcases z with ⟨s, t⟩
  simp only [translatedData, data_structure]

end Structure

section Energy

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {A : StripData form} {O K : Set M}
  (Kplus Kminus : AdmissibleContinuationFamily
    (ContinuationData.ofStripData A) A A O K)
  (bplus bminus : Λ)
  (i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W)
  (normalize : W → M) {U : Set W} (hU : IsOpen U)
  (hNormalize : ContMDiffOn 𝓘(ℝ, W) I ∞ normalize U)
  (hImage : range i ⊆ U) (hLeft : LeftInverse normalize i)

include normalize hU hNormalize hImage hLeft in
/-- Finite energy for the literal translated moving family and the same
physical map.  The only analytic premise beyond smoothness and its actual
equation is L² control of that map's own ambient longitudinal derivative. -/
theorem translatedData_finiteEnergy_of_longitudinal_memLp
    (T : ℝ) (c : Λ × Λ) (q : C(Square, M))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
        (translatedData Kplus Kminus bplus bminus T c).complexStructure.tangentEndomorphism
          (z, stripMap q z)
          (continuationTimeDerivative (translatedData Kplus Kminus bplus bminus T c) q z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z (1, 0)) 2
      (volume.restrict Floer.openStrip)) :
    IntegrableOn (continuationDensity
      (translatedData Kplus Kminus bplus bminus T c) q) Floer.openStrip :=
  ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap
    (translatedData Kplus Kminus bplus bminus T c) i normalize hU hNormalize hImage hLeft
    (translatedData_structure_at_boundedLength Kplus Kminus bplus bminus T c 1)
    q hq hEq hds

end Energy

end JainFirst.Pairwise.NativeRelativeContinuationMoving
