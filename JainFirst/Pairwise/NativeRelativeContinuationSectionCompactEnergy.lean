module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsEnergy
public import JainFirst.Pairwise.NativeRelativeContinuationSectionTails

/-!
# Finite energy for the actual compact relative continuation

The existing density bound is extended only from cutoff 1 to a specified
nonnegative cutoff. The selected compact family supplies that J-clock
identity at cutoff |T| + 2 through its original exact common tails.

The physical map, full parameter, Hamiltonian, native equation and
geometric density remain the original ones. No uniform parameter energy
constant or extra Hamiltonian tail hypothesis is asserted.

This research source is uncompiled and outside the active manifest.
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
  (R : ℝ) (hR : 0 ≤ R)
  (hJcap : ∀ (z : ℝ × ℝ) (x : M),
    A.complexStructure.tangentEndomorphism
      ((continuationBoundedLength R z.1, z.2), x) =
    A.complexStructure.tangentEndomorphism (z, x))

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

include normalize hO hNormalize hImage hLeft hR hJcap in
/-- Bound the original density on a specified compact image using only
the exact bounded-clock identity for J.  No Hamiltonian tail is assumed. -/
theorem exists_continuationDensity_bound_on_compact_of_structure_cap_at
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
    exists_continuationBoundedLength_compactification (R := R) hR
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
  let w : Point := (continuationBoundedLength R z.1, z.2)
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

include normalize hO hNormalize hImage hLeft hR hJcap in
/-- The same compactified solution has finite original geometric energy
when its actual ambient longitudinal derivative is square-integrable and
J alone obeys the bounded-clock identity. -/
theorem continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at
    (q : C(Square, M))
    (hq : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap q) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) I (stripMap q) z (1, 0) +
        A.complexStructure.tangentEndomorphism (z, stripMap q z)
          (continuationTimeDerivative A q z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap q) z (1, 0)) 2
      (volume.restrict Floer.openStrip)) :
    IntegrableOn (continuationDensity A q) Floer.openStrip := by
  obtain ⟨B, _, hB⟩ := exists_continuationDensity_bound_on_compact_of_structure_cap_at
    A i normalize hO hNormalize hImage hLeft R hR hJcap (isCompact_range q.continuous)
  have hm := (continuationDensity_continuousOn_of_equation A q hq hEq).aestronglyMeasurable
    (μ := volume) (isOpen_Ioo.preimage continuous_snd).measurableSet
  apply ((hds.integrable_norm_pow (by decide)).const_mul B).mono' hm
  filter_upwards [ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz
  simpa only [Real.norm_eq_abs] using hB q Subset.rfl hq hEq z hz

end JainFirst.Floer.ConfinedContinuationEnergy

namespace JainFirst.Pairwise.NativeRelativeContinuationSection

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4
  JainFirst.Unconditional.ContinuationData

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval
local notation "Λ" => HilbertParameters

variable {Edge : Type} [Fintype Edge]
local notation "Target" => Dart Edge → UnitSphere
local notation "Model" => sphereProductModel (Dart Edge)

variable {A B : StripData (sphereProductForm (Dart Edge))}
  (Qf : CompactContinuationFamily (E := Edge) A B)
  (Qr : CompactContinuationFamily (E := Edge) B A)
  (bf br : Λ)

/-- The actual compact J is unchanged at the bounded source clock.
Its cutoff is obtained from the original exact common tails, for every
finite real neck and every full relative Hilbert parameter. -/
theorem compactRelative_structure_at_boundedLength
    (T : ℝ) (c : Λ) (z : Point) (x : Target) :
    (selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
      ((continuationBoundedLength (|T| + 2) z.1, z.2), x) =
    (selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
      (z, x) := by
  have hTail := compact_exact_common_tails Qf Qr bf br
    (R := |T| + 2) (T := T) (by linarith [le_abs_self T]) c
  rcases lt_or_ge z.1 (-(|T| + 2)) with hL | hL
  · have hWL := continuationBoundedLength_le_left (R := |T| + 2)
      (by positivity) hL.le
    exact (hTail.complexStructure _ (Or.inl hWL) z.2 x).trans
      ((hTail.complexStructure z.1 (Or.inl hL.le) z.2 x).symm)
  · rcases le_or_gt z.1 (|T| + 2) with hMiddle | hRight
    · have hw : (continuationBoundedLength (|T| + 2) z.1, z.2) = z :=
        Prod.ext (continuationBoundedLength_eq_of_mem ⟨hL, hMiddle⟩) rfl
      rw [hw]
    · have hWR := le_continuationBoundedLength_right (R := |T| + 2)
        (by positivity) hRight.le
      exact (hTail.complexStructure _ (Or.inr hWR) z.2 x).trans
        ((hTail.complexStructure z.1 (Or.inr hRight.le) z.2 x).symm)

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  (i : SmoothEmbedding (sphereProductModel (Dart Edge)) 𝓘(ℝ, W) ∞ (Dart Edge → UnitSphere) W)
  (normalize : W → (Dart Edge → UnitSphere)) {O : Set W} (hO : IsOpen O)
  (hNormalize : ContMDiffOn 𝓘(ℝ, W) (sphereProductModel (Dart Edge)) ∞ normalize O)
  (hImage : range i ⊆ O) (hLeft : LeftInverse normalize i)

include normalize hO hNormalize hImage hLeft in
/-- Finite energy of the original compact datum from the same map's actual
longitudinal L² derivative. No energy or decay of a new centre is assumed. -/
theorem compactRelative_finiteEnergy_of_longitudinal_memLp
    (T : ℝ) (c : Λ) (v : C(Square, Target))
    (hSmooth : ContMDiffOn 𝓘(ℝ, Point) Model ∞ (stripMap v) Floer.closedStrip)
    (hEq : ∀ z ∈ Floer.openStrip,
      mfderiv 𝓘(ℝ, Point) Model (stripMap v) z (1, 0) +
        (selectedCompactRelativeData Qf Qr bf br T c).complexStructure.tangentEndomorphism
          (z, stripMap v z)
          (continuationTimeDerivative (selectedCompactRelativeData Qf Qr bf br T c) v z) = 0)
    (hds : MemLp (fun z ↦ fderiv ℝ (i ∘ stripMap v) z (1, 0)) 2
      (volume.restrict Floer.openStrip)) :
    IntegrableOn (continuationDensity (selectedCompactRelativeData Qf Qr bf br T c) v)
      Floer.openStrip :=
  ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at
    (selectedCompactRelativeData Qf Qr bf br T c) i normalize hO hNormalize hImage hLeft
    (|T| + 2) (by positivity)
    (compactRelative_structure_at_boundedLength Qf Qr bf br T c)
    v hSmooth hEq hds

end JainFirst.Pairwise.NativeRelativeContinuationSection
